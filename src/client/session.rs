//! `file-system session`: the life of a sandbox's mount as commands that know its state instead of
//! guessing it. The contract and the table of states are in docs/session.md.
//!
//! A mount is alive while the lock on `alive` is held: the mount process gets that lock as its
//! stdin, so no pid is kept and a restart ends it. Nothing here kills a mount. The mount ends
//! itself, on `quit` or once it is unmounted, and `quit` is refused while it holds a change the
//! server lacks. So a mount that could still save is never lost here, only waited for.

use crate::client::Unreachable;
use crate::client::control;
use crate::client::helper::octal;
use crate::client::record::{
    acknowledge, add_loss, beside, clear_mark, losses, private_dir, private_file, set_aside, unsent,
};
use crate::proto::read_claims;
use anyhow::{Context, bail};
use serde::Serialize;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::ffi::{CString, OsStr};
use std::fs::File;
use std::io::{ErrorKind, Write};
use std::os::fd::AsRawFd;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::MetadataExt;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::time::{Duration, Instant};

const ALIVE: &str = "alive";
/// There from the start of a mount until an `up` has moved aside what it covers and calls it fresh.
const BEGUN: &str = "begun";
const CACHE: &str = "cache";
const LOCK: &str = "lock";
const LOG: &str = "log";
const MADE_FOR: &str = "made-for";
const TOKEN: &str = "token";
const DEFAULT_TIMEOUT: Duration = Duration::from_secs(30);
const FIRST_NAP: Duration = Duration::from_millis(1);
const LONGEST_NAP: Duration = Duration::from_millis(50);
const BY_HAND: &str = "a file-system mount is here that file-system session did not start or whose folder it cannot reach";
const CUT_OFF: &str = "the server does not answer the mount";
const SENDING: &str = "the mount is unmounted and still sending";
const SILENT: &str = "the mount does not answer";
/// The state of a mount this command does not know enough of to end or to vouch for.
const FOREIGN: &str = "foreign";
/// How far below its root `--all` looks for mount points that are not mounted now.
const DEEPEST: usize = 8;
const LOG_LINES: usize = 5;
/// `exec` did not run the command.
const NOT_RUN: u8 = 125;
const USAGE: &str = "usage: FILE_SYSTEM_TOKEN=<token> file-system session up --server <host:port> [--tls] <mountpoint>\n\
                     or: file-system session flush|status <mountpoint> | --all <root>\n\
                     or: file-system session down [--stop-users <seconds>] [--discard] [--clear] <mountpoint> | --all <root>\n\
                     or: file-system session exec <mountpoint> -- <command>...\n\
                     options: --ack <notice id>, --timeout <seconds>, --json, --token-file <path> instead of FILE_SYSTEM_TOKEN";

/// How a command ended, by its exit code. The highest is what a caller of `--all` has to hear
/// first: a loss is only the answer once nothing is left that may still be saved.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Outcome {
    Done = 0,
    Lost = 3,
    InUse = 4,
    Retry = 5,
    NeedsRoot = 6,
    Failed = 7,
}

struct Options {
    ack: Option<u64>,
    all: bool,
    clear: bool,
    discard: bool,
    json: bool,
    path: PathBuf,
    server: Option<String>,
    stop_users: Option<Duration>,
    timeout: Duration,
    tls: bool,
    token_file: Option<PathBuf>,
}

/// One mount in the output.
#[derive(Serialize)]
struct Answer {
    mount: PathBuf,
    state: &'static str,
    /// This `up` made the mount.
    fresh: bool,
    /// Nothing is unsent now and no loss is unread.
    saved: bool,
    lost: bool,
    notice: Option<Notice>,
    in_use: Vec<User>,
    /// Folders the caller has to make and hand to this user, with root's rights.
    needs_root: Vec<PathBuf>,
    /// Why the command did not do what it was asked.
    error: Option<String>,
    #[serde(skip)]
    outcome: Outcome,
}

#[derive(Serialize)]
struct Notice {
    id: u64,
    text: String,
}

#[derive(Serialize)]
struct User {
    pid: i32,
    command: String,
}

/// A file-system mount in mountinfo. `device` is the same wherever it is bind mounted.
struct Mount {
    device: String,
    /// This user's. All are root's.
    ours: bool,
}

/// Why a command stopped short.
struct Stop(Outcome, &'static str, String);

/// One mount point under its lock: no other session command works on it.
struct Session {
    point: PathBuf,
    folder: PathBuf,
    fresh: bool,
    deadline: Instant,
    nap: Duration,
    /// The state of the mount when it last said that it cannot save, and why.
    heard: Option<(&'static str, String)>,
    _lock: File,
}

impl From<anyhow::Error> for Stop {
    fn from(error: anyhow::Error) -> Stop {
        Stop(Outcome::Failed, "unknown", format!("{error:#}"))
    }
}

impl From<std::io::Error> for Stop {
    fn from(error: std::io::Error) -> Stop {
        anyhow::Error::from(error).into()
    }
}

/// `args` are the command line arguments after `session`.
pub fn main(args: &[String]) -> ExitCode {
    if let Some(args) = args.strip_prefix(&["exec".to_string()]) {
        let Err(Stop(_, _, why)) = exec(args);
        eprintln!("file-system: not run: {why}");
        return ExitCode::from(NOT_RUN);
    }
    let answers = parse(args).and_then(|(command, options)| {
        let answers = run(&command, &options)?;
        if options.json {
            let printed = match options.all {
                true => serde_json::json!({ "mounts": answers }),
                false => serde_json::json!(answers.first()),
            };
            println!("{printed}");
        }

        Ok(answers)
    });
    let answers = match answers {
        Ok(answers) => answers,
        Err(error) => {
            eprintln!("file-system: {error:#}");
            return ExitCode::from(Outcome::Failed as u8);
        }
    };
    for answer in &answers {
        let notice = answer.notice.as_ref().map(|notice| &notice.text);
        for line in answer.error.iter().chain(notice) {
            eprintln!("file-system: {}: {line}", answer.mount.display());
        }
    }
    let worst = answers.iter().map(|answer| answer.outcome).max();

    ExitCode::from(worst.unwrap_or(Outcome::Done) as u8)
}

/// Unmounts what is on `point`: at once, and `lazy` also while it is used. Tries the system call
/// first and `fusermount3` for a user who may not make it.
pub fn unmount(point: &Path, lazy: bool) -> anyhow::Result<()> {
    let path = CString::new(point.as_os_str().as_bytes())?;
    let flags = libc::UMOUNT_NOFOLLOW | if lazy { libc::MNT_DETACH } else { 0 };
    if unsafe { libc::umount2(path.as_ptr(), flags) } == 0 {
        return Ok(());
    }
    let error = std::io::Error::last_os_error();
    if error.raw_os_error() != Some(libc::EPERM) {
        return Err(error).context("unmounting");
    }
    let helper = Command::new("fusermount3")
        .arg(if lazy { "-uz" } else { "-u" })
        .arg("--")
        .arg(point)
        .stdin(Stdio::null())
        .output()
        .context("unmounting without root needs fusermount3")?;
    if !helper.status.success() {
        bail!("{}", String::from_utf8_lossy(&helper.stderr).trim());
    }

    Ok(())
}

fn run(command: &str, options: &Options) -> anyhow::Result<Vec<Answer>> {
    let points = match options.all {
        true => find(&options.path)?,
        false => BTreeMap::from([(options.path.clone(), true)]),
    };
    let mut done: Vec<(Option<Session>, Answer)> = points
        .iter()
        .map(|(point, counts)| {
            let (session, mut answer) = on_mount(command, options, point);
            if !counts && answer.state == FOREIGN {
                answer.outcome = Outcome::Done;
            }

            (session, answer)
        })
        .collect();
    // Only once every mount is down, so a caller that has to try again finds every notice again.
    if options.clear
        && done
            .iter()
            .all(|(_, answer)| answer.outcome <= Outcome::Lost)
    {
        for (session, answer) in &mut done {
            if let Some(Err(error)) = session.take().map(Session::clear) {
                answer.outcome = Outcome::Failed;
                answer.error = Some(format!("{error:#}"));
            }
        }
    }

    Ok(done.into_iter().map(|(_, answer)| answer).collect())
}

/// Runs one command on one mount point. The session comes back with its lock held.
fn on_mount(command: &str, options: &Options, given: &Path) -> (Option<Session>, Answer) {
    let mut session = match Session::find(command == "up", options, given) {
        Ok(Some(session)) => session,
        Ok(None) if command == "flush" && !options.all => {
            let why = "no workspace was ever mounted here, so nothing was saved";
            let stop = Stop(Outcome::Failed, "down", why.to_string());
            return (None, answer(given, None, Err(stop)));
        }
        Ok(None) => return (None, answer(given, None, Ok("down"))),
        Err(stop) => return (None, answer(given, None, Err(stop))),
    };
    let acknowledged = options
        .ack
        .map_or(Ok(()), |id| acknowledge(&session.folder, id));
    let done = acknowledged
        .map_err(Stop::from)
        .and_then(|()| match command {
            "up" => session.up(options),
            "flush" => session.flush(),
            "down" if options.discard => session.discard(options),
            "down" => session.down(options.stop_users, false),
            _ => session.status(),
        });
    let done = done.and_then(|state| {
        if let Some(bare) = File::open(&session.point)
            .ok()
            .filter(|_| command == "down")
        {
            set_aside(&bare, &session.point, &session.folder)?;
        }

        Ok(state)
    });
    let mut answer = answer(&session.point, Some(&session.folder), done);
    answer.fresh = session.fresh;
    if command != "up" && answer.outcome == Outcome::Done && answer.lost {
        answer.outcome = Outcome::Lost;
    }

    (Some(session), answer)
}

impl Session {
    /// The session of a mount point; None when none was ever started there. `up` and `--clear`
    /// make one, so nobody else works there meanwhile.
    fn find(up: bool, options: &Options, given: &Path) -> Result<Option<Session>, Stop> {
        if let Some(parent) = given.parent().filter(|_| up) {
            std::fs::create_dir_all(parent).map_err(|_| needs_root(given))?;
        }
        let (point, folder) = match beside(given) {
            Ok(found) => found,
            Err(_) if mounted(given)? => return Err(foreign()),
            Err(_) => return Ok(None),
        };
        if !folder.exists() && mounted(&point)? {
            return Err(foreign());
        }
        if options.clear {
            gone(std::fs::remove_dir_all(cleared(&folder)))?;
        }
        // A folder with files in it where nothing was ever mounted is no business of `--clear`.
        let empty = || std::fs::read_dir(&point).is_ok_and(|mut files| files.next().is_none());
        let makes = up || (options.clear && !folder.exists() && empty());

        Session::open(&point, &folder, makes, Instant::now() + options.timeout)
    }

    /// Takes the lock of a mount point. A `down --clear` deletes the lock's file with the
    /// folder, so the lock counts only while that file is still the one in the folder.
    /// Makes the folder only with `makes`; None when there is none.
    fn open(
        point: &Path,
        folder: &Path,
        makes: bool,
        deadline: Instant,
    ) -> Result<Option<Session>, Stop> {
        let mut nap = FIRST_NAP;
        loop {
            if !makes && !folder.exists() {
                return Ok(None);
            }
            if let Err(error) = private_dir(folder, makes) {
                let kind = error.downcast_ref().map(std::io::Error::kind);
                match kind {
                    // A `--clear` took it away between two looks.
                    Some(ErrorKind::NotFound) => continue,
                    Some(ErrorKind::PermissionDenied) => return Err(needs_root(point)),
                    _ => return Err(error.into()),
                }
            }
            let lock = match private_file(&folder.join(LOCK)) {
                Err(error) if error.kind() == ErrorKind::NotFound => continue,
                opened => opened?,
            };
            let taken = try_lock(&lock)?;
            let there = std::fs::metadata(folder.join(LOCK)).map(|meta| meta.ino());
            if taken && there.ok() == Some(lock.metadata()?.ino()) {
                return Ok(Some(Session {
                    point: point.to_path_buf(),
                    folder: folder.to_path_buf(),
                    fresh: false,
                    deadline: deadline,
                    nap: FIRST_NAP,
                    heard: None,
                    _lock: lock,
                }));
            }
            if !taken && !rest(deadline, &mut nap) {
                let why = "another file-system session command still works on this mount point";
                return Err(Stop(Outcome::Retry, "unknown", why.to_string()));
            }
        }
    }

    fn up(&mut self, options: &Options) -> Result<&'static str, Stop> {
        let token = match (std::env::var("FILE_SYSTEM_TOKEN"), &options.token_file) {
            (Ok(token), None) => token,
            (Err(_), Some(path)) => std::fs::read_to_string(path)
                .with_context(|| format!("reading {}", path.display()))?,
            _ => {
                return Err(
                    anyhow::anyhow!("set FILE_SYSTEM_TOKEN or --token-file, one of them").into(),
                );
            }
        };
        let claims = read_claims(token.trim()).context("that is no file-system token")?;
        // Another server, disk or sandbox needs another mount.
        let server = options.server.as_ref().context(USAGE)?;
        let made_for = serde_json::json!([
            server,
            options.tls,
            claims.disk,
            claims.sub,
            claims.root,
            claims.write
        ]);
        let made_for = made_for.to_string();
        let before = std::fs::read(self.folder.join(MADE_FOR)).unwrap_or_default();
        let same = before == made_for.as_bytes();
        // One of another sandbox never sees this token: it would not take it.
        let renewed = match same {
            true => self.write(TOKEN, token.trim().as_bytes()),
            false => Ok(()),
        };
        let mut shipped = None;
        let vacant = loop {
            if let Some(vacant) = self.vacant()? {
                break vacant;
            }
            if !mounted(&self.point)? {
                self.detached("an earlier mount is still starting or sending")?;
                continue;
            }
            let Some(status) = self.ask("status") else {
                match shipped {
                    Some(_) => self.wait("cut off", CUT_OFF)?,
                    None => self.wait("silent", SILENT)?,
                }
                continue;
            };
            let sent = status["bytes_shipped"].as_u64();
            // A server that took a commit since the last look counts this mount as a writer.
            let answered = status["checked"] == true || shipped.is_some_and(|last| sent > last);
            shipped = Some(sent);
            // One the server never takes back holds nothing any more, or loses it on the next pull.
            if status["lost"] == true || !same || !status["ended"].is_null() {
                self.quit()?;
            } else if answered {
                let why = |error| format!("the new token could not be written: {error}");
                renewed.map_err(|error| Stop(Outcome::Retry, "up", why(error)))?;
                // An `up` before this one gave up on the mount while it was starting.
                if self.folder.join(BEGUN).exists() {
                    self.begun()?;
                }
                return Ok("up");
            } else {
                self.wait("cut off", &cut_off(&status))?;
            }
        };
        self.bury()?;
        self.write(MADE_FOR, made_for.as_bytes())?;
        self.write(TOKEN, token.trim().as_bytes())?;
        self.write(BEGUN, b"")?;
        self.start(vacant, server, options.tls)?;

        Ok("up")
    }

    fn flush(&mut self) -> Result<&'static str, Stop> {
        loop {
            if self.vacant()?.is_some() {
                return self.ended();
            }
            if !mounted(&self.point)? {
                self.detached(SENDING)?;
            } else if self.saved()? {
                return Ok("up");
            }
        }
    }

    /// With `force` it ends a mount in use as well.
    fn down(&mut self, stop_users: Option<Duration>, force: bool) -> Result<&'static str, Stop> {
        let force = force || stop_users.is_some();
        if let Some(patience) = stop_users {
            end_users(&self.point, Instant::now() + patience);
        }
        loop {
            if self.vacant()?.is_some() {
                self.bury()?;
                return Ok("down");
            }
            if !mounted(&self.point)? {
                self.detached(SENDING)?;
                continue;
            }
            if !force && let Some(user) = users(&self.point).first() {
                let why = format!("in use by {} (pid {})", user.command, user.pid);
                return Err(Stop(Outcome::InUse, "up", why));
            }
            if !self.saved()? {
                continue;
            }
            // The kernel refuses while anyone uses the mount, also whom this user cannot see.
            match (unmount(&self.point, false), force) {
                (Ok(()), _) => {}
                (Err(_), true) => self.quit()?,
                // It may be the mount itself, in a sync that is not over yet.
                (Err(_), false)
                    if users(&self.point).is_empty() && rest(self.deadline, &mut self.nap) => {}
                (Err(error), false) => {
                    let why = format!("in use: {error:#}");
                    return Err(Stop(Outcome::InUse, "up", why));
                }
            }
        }
    }

    /// `down` for half the time, then without asking the mount: it is killed, and what it held is
    /// given up and written down. Nothing but `--discard` comes here.
    fn discard(&mut self, options: &Options) -> Result<&'static str, Stop> {
        self.deadline = Instant::now() + options.timeout / 2;
        match self.down(options.stop_users, true) {
            Err(Stop(Outcome::Retry, ..)) => {}
            ended => return ended,
        }
        self.deadline += options.timeout / 2;
        while self.vacant()?.is_none() {
            for pid in self.processes() {
                unsafe { libc::kill(pid, libc::SIGKILL) };
            }
            self.wait("silent", "the mount was killed and is not gone yet")?;
        }
        add_loss(
            &self.folder,
            "the mount could not save and was given up as asked: what was written since it last saved may be lost",
        )?;
        clear_mark(&self.folder)?;
        self.bury()?;

        Ok("down")
    }

    /// The mount's process: this user's, started with this folder.
    fn processes(&self) -> Vec<i32> {
        let mut started_with = b"\0--state-dir\0".to_vec();
        started_with.extend(self.folder.as_os_str().as_bytes());
        started_with.push(0);

        processes()
            .filter(|pid| {
                let args = std::fs::read(format!("/proc/{pid}/cmdline")).unwrap_or_default();
                args.windows(started_with.len())
                    .any(|part| part == started_with)
            })
            .collect()
    }

    /// Says how the mount stands and changes nothing but the note of a loss it finds.
    fn status(&mut self) -> Result<&'static str, Stop> {
        let up = mounted(&self.point)?;
        if self.vacant()?.is_some() {
            return self.ended();
        }
        let retry = |state, why: &str| Err(Stop(Outcome::Retry, state, why.to_string()));
        match self.ask("status").filter(|_| up) {
            Some(status) if status["lost"] == true => {
                let why = "the mount lost its place and takes no more writes";
                Err(Stop(Outcome::Lost, "lost", why.to_string()))
            }
            Some(status) if status["checked"] == true => Ok("up"),
            Some(status) => retry("cut off", &cut_off(&status)),
            None if up => retry("silent", SILENT),
            None => retry("sending", SENDING),
        }
    }

    /// The lock only a mount that lives holds, when none does.
    fn vacant(&self) -> std::io::Result<Option<File>> {
        let alive = private_file(&self.folder.join(ALIVE))?;

        Ok(try_lock(&alive)?.then_some(alive))
    }

    /// The live mount's answer; None when it gives none in time.
    fn ask(&self, command: &str) -> Option<serde_json::Value> {
        let left = self.deadline.saturating_duration_since(Instant::now());

        control::ask(&self.folder, command, left.max(FIRST_NAP)).ok()
    }

    /// Has the mount send everything. False when there was nothing left it could save.
    fn saved(&mut self) -> Result<bool, Stop> {
        match self.ask("flush") {
            Some(answer) if answer["saved"] == true => return Ok(true),
            Some(answer) if answer["lost"] == true => self.quit()?,
            Some(answer) => {
                let why = answer["error"].as_str().unwrap_or("no reason given");
                let state = match answer["refused"].is_null() {
                    true => "up",
                    false => "cut off",
                };
                let why = format!("could not be saved yet: {why}");
                self.heard = Some((state, why.clone()));
                self.wait(state, &why)?;
            }
            // Asked again with no time left it says nothing new.
            None => {
                let silent = ("silent", "the mount did not save in time".to_string());
                let (state, why) = self.heard.clone().unwrap_or(silent);
                self.wait(state, &why)?;
            }
        }

        Ok(false)
    }

    /// A live mount that is not on its mount point ends once it has sent what it holds, unless a
    /// copy of the mount namespace or an open file keeps it. So it is asked to end.
    fn detached(&mut self, why: &str) -> Result<(), Stop> {
        match self.ask("quit") {
            Some(answer) if answer["error"].is_null() => Ok(()),
            _ => self.wait("sending", why),
        }
    }

    /// Has the mount end itself, which it does only with nothing left to save.
    fn quit(&mut self) -> Result<(), Stop> {
        match self.ask("quit") {
            Some(answer) if answer["error"].is_null() => Ok(()),
            Some(answer) => {
                let why = answer["error"].as_str().unwrap_or_default().to_string();
                self.wait("up", &format!("the mount still holds changes: {why}"))
            }
            None => self.wait("silent", "the mount still holds changes or does not answer"),
        }
    }

    /// Sleeps a little; at the deadline the command ends as one to try again.
    fn wait(&mut self, state: &'static str, why: &str) -> Result<(), Stop> {
        match rest(self.deadline, &mut self.nap) {
            true => Ok(()),
            false => Err(Stop(Outcome::Retry, state, why.to_string())),
        }
    }

    /// The answer about a mount that no longer lives, its loss written down.
    fn ended(&self) -> Result<&'static str, Stop> {
        self.settle()?;

        Ok(if self.left_mounted()? { "dead" } else { "down" })
    }

    /// Whether the dead mount is still on its mount point. One on it that is not from here is an
    /// error.
    fn left_mounted(&self) -> Result<bool, Stop> {
        let there = mounted(&self.point)?;
        if there && !self.folder.join(MADE_FOR).exists() {
            return Err(foreign());
        }

        Ok(there)
    }

    /// Turns the mark a dead mount left into a loss someone has to read.
    fn settle(&self) -> anyhow::Result<()> {
        if unsent(&self.folder) {
            add_loss(
                &self.folder,
                "the mount ended while it held changes that were not saved: what was written just before that may be lost",
            )?;
            clear_mark(&self.folder)?;
        }

        Ok(())
    }

    /// Clears away what a dead mount left, but for its log and its losses.
    fn bury(&self) -> Result<(), Stop> {
        self.settle()?;
        while self.left_mounted()? {
            unmount(&self.point, true)?;
        }
        for name in [TOKEN, control::SOCKET, MADE_FOR, BEGUN] {
            gone(std::fs::remove_file(self.folder.join(name)))?;
        }

        Ok(gone(std::fs::remove_dir_all(self.folder.join(CACHE)))?)
    }

    fn start(&mut self, vacant: File, server: &str, tls: bool) -> Result<(), Stop> {
        let made = std::fs::create_dir_all(&self.point);
        if made.is_err() || !may(&self.point, libc::W_OK) {
            return Err(needs_root(&self.point));
        }
        let log = File::create(self.folder.join(LOG))?;
        let mut command = Command::new(std::env::current_exe()?);
        command
            .args(["mount", "--no-writeback-cache", "--server", server])
            .args(tls.then_some("--tls"))
            .arg("--token-file")
            .arg(self.folder.join(TOKEN))
            .arg("--cache-dir")
            .arg(self.folder.join(CACHE))
            .arg("--state-dir")
            .arg(&self.folder)
            .arg(&self.point)
            .env_remove("FILE_SYSTEM_TOKEN")
            .current_dir("/")
            // The lock that says it lives, held until the process is gone.
            .stdin(vacant)
            .stdout(log.try_clone()?)
            .stderr(log);
        // Its own session, so no signal for the caller reaches it, and none of the caller's
        // pipes, which would stay open for as long as the mount lives.
        unsafe {
            command.pre_exec(|| {
                libc::setsid();
                libc::syscall(
                    libc::SYS_close_range,
                    3,
                    libc::c_uint::MAX,
                    libc::CLOSE_RANGE_CLOEXEC,
                );
                Ok(())
            })
        };
        let mut child = command.spawn().context("starting file-system mount")?;
        drop(command);
        loop {
            if let Some(status) = child.try_wait()? {
                let log = std::fs::read(self.folder.join(LOG)).unwrap_or_default();
                let log = String::from_utf8_lossy(&log).into_owned();
                let lines: Vec<&str> = log.lines().collect();
                let last = lines[lines.len().saturating_sub(LOG_LINES)..].join("\n");
                let outcome = match status.code() == Some(Unreachable::EXIT_CODE.into()) {
                    true => Outcome::Retry,
                    false => Outcome::Failed,
                };
                let why = format!("file-system mount ended ({status}): {last}");
                return Err(Stop(outcome, "down", why));
            }
            let there = self.folder.join(control::SOCKET).exists();
            if there
                && self
                    .ask("status")
                    .is_some_and(|status| status["checked"] == true)
            {
                return self.begun();
            }
            self.wait("starting", "the mount did not come up in time")?;
        }
    }

    /// Ends the work on a new mount: what it covers goes aside, and this `up` made it.
    fn begun(&mut self) -> Result<(), Stop> {
        let silent = || Stop(Outcome::Retry, "silent", SILENT.to_string());
        let answer = self.ask("uncover").ok_or_else(silent)?;
        if let Some(why) = answer["error"].as_str() {
            return Err(Stop(Outcome::Failed, "up", why.to_string()));
        }
        gone(std::fs::remove_file(self.folder.join(BEGUN)))?;
        self.fresh = true;

        Ok(())
    }

    /// Replaces a file of the folder whole.
    fn write(&self, name: &str, bytes: &[u8]) -> std::io::Result<()> {
        let part = self.folder.join(format!("{name}.new"));
        gone(std::fs::remove_file(&part))?;
        private_file(&part)?.write_all(bytes)?;

        std::fs::rename(&part, self.folder.join(name))
    }

    /// Removes the mount point and the folder of a mount that is down, the lock's file last: who
    /// waits for it finds the folder gone and starts over.
    fn clear(self) -> anyhow::Result<()> {
        gone(std::fs::remove_dir(&self.point)).with_context(|| {
            format!(
                "{} cannot be removed, nothing was cleared",
                self.point.display()
            )
        })?;
        for entry in std::fs::read_dir(&self.folder)? {
            let entry = entry?;
            match entry.file_type()?.is_dir() {
                true => std::fs::remove_dir_all(entry.path())?,
                false if entry.file_name() != LOCK => std::fs::remove_file(entry.path())?,
                false => {}
            }
        }
        // Out of the way first: whoever opens the lock meanwhile would keep the folder there.
        let cleared = cleared(&self.folder);
        let _ = std::fs::remove_dir_all(&cleared);
        std::fs::rename(&self.folder, &cleared)?;

        Ok(gone(std::fs::remove_dir_all(&cleared))?)
    }
}

/// `file-system session exec <mountpoint> -- <command>`: becomes the command, inside the workspace.
/// The command holds the mount open wherever it goes, so `down` sees it as a user until it ends.
fn exec(args: &[String]) -> Result<std::convert::Infallible, Stop> {
    let [given, dashes, program, rest @ ..] = args else {
        return Err(anyhow::anyhow!(USAGE).into());
    };
    if dashes != "--" {
        return Err(anyhow::anyhow!(USAGE).into());
    }
    let (point, folder) = beside(Path::new(given))?;
    let not_mounted = || Stop::from(anyhow::anyhow!("the workspace is not mounted"));
    let session = Session::open(&point, &folder, false, Instant::now() + DEFAULT_TIMEOUT)?;
    let session = session.ok_or_else(not_mounted)?;
    if session.vacant()?.is_some() || !mounted(&point)? {
        return Err(not_mounted());
    }
    if session.ask("status").is_none() {
        return Err(anyhow::anyhow!(SILENT).into());
    }
    std::env::set_current_dir(&point)?;
    let held = unsafe { libc::open(c".".as_ptr(), libc::O_PATH | libc::O_DIRECTORY) };
    if held < 0 {
        return Err(std::io::Error::last_os_error().into());
    }

    Err(Command::new(program)
        .args(rest)
        .env_remove("FILE_SYSTEM_TOKEN")
        .exec()
        .into())
}

fn answer(point: &Path, folder: Option<&Path>, done: Result<&'static str, Stop>) -> Answer {
    let read = folder.map_or(Ok(Vec::new()), losses);
    // A folder that cannot be read says nothing, least of all that nothing was lost.
    let (unread, done) = match read {
        Ok(unread) => (unread, done),
        Err(error) => (Vec::new(), Err(error.into())),
    };
    let (outcome, state, error) = match done {
        Ok(state) => (Outcome::Done, state, None),
        Err(Stop(outcome, state, why)) => (outcome, state, Some(why)),
    };
    let clean = folder.map_or(error.is_none(), |folder| !unsent(folder));
    let texts: Vec<&str> = unread.iter().map(|(_, text)| text.as_str()).collect();
    let lost = !unread.is_empty() || state == "lost";

    Answer {
        mount: point.to_path_buf(),
        state: state,
        fresh: false,
        saved: clean && !lost && outcome != Outcome::Failed,
        lost: lost,
        notice: unread.last().map(|(id, _)| Notice {
            id: *id,
            text: texts.join("\n"),
        }),
        in_use: match outcome {
            Outcome::InUse => users(point),
            _ => Vec::new(),
        },
        needs_root: match outcome {
            Outcome::NeedsRoot => point.ancestors().take(2).map(Path::to_path_buf).collect(),
            _ => Vec::new(),
        },
        error: error,
        outcome: outcome,
    }
}

/// Why a live mount cannot save now, from its `status`.
fn cut_off(status: &serde_json::Value) -> String {
    let refused = status["refused"].as_str();

    refused.map_or(CUT_OFF.to_string(), |why| {
        format!("the server refuses the mount: {why}")
    })
}

/// Where `--clear` moves a state folder before it removes it.
fn cleared(folder: &Path) -> PathBuf {
    folder.with_extension("file-system-gone")
}

fn foreign() -> Stop {
    Stop(Outcome::Failed, FOREIGN, BY_HAND.to_string())
}

fn needs_root(point: &Path) -> Stop {
    let parent = point.parent().unwrap_or(point).display();
    let why = format!(
        "root has to make {parent} and {} and give both to this user",
        point.display()
    );

    Stop(Outcome::NeedsRoot, "down", why)
}

/// Every file-system mount of this user, wherever it is, and every mount point down to `DEEPEST`
/// below `root` with a folder of ours. Mounts are not entered: one may hang. A directory that
/// cannot be listed is passed over when this user may not enter it either: then no mount of this
/// user is in it. Otherwise it is an error. With each comes whether it counts when it proves
/// `FOREIGN`: not outside `root`, nor when it is another place of a mount from here, which answers
/// for both.
fn find(root: &Path) -> anyhow::Result<BTreeMap<PathBuf, bool>> {
    let mounts = mounts()?;
    let root = match std::fs::canonicalize(root) {
        Err(error) if error.kind() == ErrorKind::NotFound => None,
        root => Some(root?),
    };
    let ours = mounts.iter().filter_map(|(path, mount)| {
        let mount = mount.as_ref().filter(|mount| mount.ours)?;

        Some((unescape(path), &mount.device))
    });
    let ours: Vec<(PathBuf, &String)> = ours.collect();
    let known: HashSet<&String> = ours
        .iter()
        .filter(|(path, _)| beside(path).is_ok_and(|(_, folder)| folder.join(MADE_FOR).exists()))
        .map(|(_, device)| *device)
        .collect();
    let within = |path: &Path| root.as_ref().is_some_and(|root| path.starts_with(root));
    let mut found: BTreeMap<PathBuf, bool> = ours
        .iter()
        .map(|(path, device)| (path.clone(), within(path) && !known.contains(device)))
        .collect();
    let mut left: Vec<(PathBuf, usize)> = root.iter().map(|root| (root.clone(), 0)).collect();
    while let Some((dir, depth)) = left.pop() {
        let entries = match std::fs::read_dir(&dir) {
            Err(error) if error.kind() == ErrorKind::NotFound => continue,
            Err(_) if !may(&dir, libc::X_OK) => continue,
            entries => entries.with_context(|| format!("looking in {}", dir.display()))?,
        };
        for entry in entries {
            let entry = entry?;
            let path = entry.path();
            let mounted = mounts.contains_key(&octal(&path.to_string_lossy()));
            if mounted || !entry.file_type().is_ok_and(|kind| kind.is_dir()) {
                continue;
            }
            let name = entry.file_name();
            let ours = name.as_bytes().strip_prefix(b".");
            // Also what a `--clear` left that stopped half-way.
            let ours = ours.map(|name| name.strip_suffix(b"-gone").unwrap_or(name));
            match ours.and_then(|name| name.strip_suffix(b".file-system")) {
                Some(name) if !name.is_empty() => {
                    let point = dir.join(OsStr::from_bytes(name));
                    found.entry(point).or_insert(true);
                }
                _ if depth < DEEPEST => left.push((path, depth + 1)),
                _ => {}
            }
        }
    }

    Ok(found)
}

/// True when a file-system mount, dead or alive, is on `point`. Does not touch it.
fn mounted(point: &Path) -> anyhow::Result<bool> {
    let mounts = mounts()?;

    Ok(mounts
        .get(&octal(&point.to_string_lossy()))
        .is_some_and(Option::is_some))
}

/// Every mount point as mountinfo writes it, and the file-system mount on top of it.
fn mounts() -> anyhow::Result<HashMap<String, Option<Mount>>> {
    let uid = unsafe { libc::geteuid() };
    let owner = format!("user_id={uid}");
    let info = std::fs::read("/proc/self/mountinfo").context("reading the mounts")?;

    Ok(String::from_utf8_lossy(&info)
        .lines()
        .filter_map(|line| {
            let (before, after) = line.split_once(" - ")?;
            // Plain `fuse` when root mounted it without fusermount3.
            let file_system =
                after.starts_with("fuse.file-system ") || after.starts_with("fuse file-system ");

            let mut before = before.split(' ').skip(2);
            let mount = Mount {
                device: before.next()?.to_string(),
                ours: uid == 0 || after.split([' ', ',']).any(|option| option == owner),
            };

            Some((before.nth(1)?.to_string(), file_system.then_some(mount)))
        })
        .collect())
}

/// Whether this user may do `how` with `path`.
fn may(path: &Path, how: libc::c_int) -> bool {
    CString::new(path.as_os_str().as_bytes())
        .is_ok_and(|path| unsafe { libc::access(path.as_ptr(), how) } == 0)
}

/// The path that `octal` wrote.
fn unescape(path: &str) -> PathBuf {
    let codes = [
        ("\\040", " "),
        ("\\011", "\t"),
        ("\\012", "\n"),
        ("\\134", "\\"),
    ];
    let plain = |path: String, (code, byte): (&str, &str)| path.replace(code, byte);

    codes.into_iter().fold(path.to_string(), plain).into()
}

/// The processes with their working directory, root, program, an open file or a mapping in the
/// mount, as far as this user may look. Without this process.
fn users(point: &Path) -> Vec<User> {
    let me = std::process::id() as i32;
    let same = |file: std::io::Result<std::fs::Metadata>| {
        Some((file.as_ref().ok()?.dev(), file.ok()?.ino()))
    };
    let alive = beside(point).ok().map(|(_, folder)| folder.join(ALIVE));
    let alive = alive.and_then(|alive| same(alive.metadata()));
    // The mount has its lock as its stdin, and opens its own mount point to have the kernel sync.
    let mount =
        |pid: i32| alive.is_some() && same(std::fs::metadata(format!("/proc/{pid}/fd/0"))) == alive;

    processes()
        .filter(|pid| *pid != me && uses(*pid, point) && !mount(*pid))
        .map(|pid| User {
            pid: pid,
            command: std::fs::read_to_string(format!("/proc/{pid}/comm"))
                .unwrap_or_default()
                .trim()
                .to_string(),
        })
        .collect()
}

fn processes() -> impl Iterator<Item = i32> {
    let entries = std::fs::read_dir("/proc").into_iter().flatten().flatten();

    entries.filter_map(|entry| entry.file_name().to_str()?.parse().ok())
}

fn uses(pid: i32, point: &Path) -> bool {
    let of = PathBuf::from(format!("/proc/{pid}"));
    let inside = |link: PathBuf| std::fs::read_link(link).is_ok_and(|to| to.starts_with(point));
    let mut open = std::fs::read_dir(of.join("fd"))
        .into_iter()
        .flatten()
        .flatten();

    ["cwd", "root", "exe"]
        .iter()
        .any(|link| inside(of.join(link)))
        || open.any(|file| inside(file.path()))
        || std::fs::read(of.join("maps")).is_ok_and(|maps| {
            maps.split(|byte| *byte == b'\n').any(|line| {
                let path = line.iter().position(|byte| *byte == b'/');
                path.is_some_and(|at| Path::new(OsStr::from_bytes(&line[at..])).starts_with(point))
            })
        })
}

/// Stops who uses the mount: SIGTERM, and SIGKILL half-way to `deadline`. Never the processes
/// this one runs under, nor the mount, which `users` leaves out.
fn end_users(point: &Path, deadline: Instant) {
    let kill_at = Instant::now() + deadline.saturating_duration_since(Instant::now()) / 2;
    let spared = ancestors();
    let mut asked = HashSet::new();
    let mut nap = FIRST_NAP;
    loop {
        let mut left = users(point);
        left.retain(|user| !spared.contains(&user.pid));
        for user in &left {
            let kill = Instant::now() >= kill_at;
            if kill || asked.insert(user.pid) {
                let signal = if kill { libc::SIGKILL } else { libc::SIGTERM };
                unsafe { libc::kill(user.pid, signal) };
            }
        }
        if left.is_empty() || !rest(deadline, &mut nap) {
            return;
        }
    }
}

fn ancestors() -> HashSet<i32> {
    let mut found = HashSet::new();
    let mut pid = std::process::id() as i32;
    while pid > 0 && found.insert(pid) {
        let stat = std::fs::read_to_string(format!("/proc/{pid}/stat")).unwrap_or_default();
        // The name in parentheses may hold anything; the state and the parent follow it.
        let after = stat.rsplit_once(") ").map_or("", |(_, after)| after);
        pid = after
            .split(' ')
            .nth(1)
            .and_then(|parent| parent.parse().ok())
            .unwrap_or(0);
    }

    found
}

/// Sleeps `nap`, which grows, unless `deadline` has passed.
fn rest(deadline: Instant, nap: &mut Duration) -> bool {
    if Instant::now() >= deadline {
        return false;
    }
    std::thread::sleep(*nap);
    *nap = (*nap * 2).min(LONGEST_NAP);

    true
}

fn try_lock(file: &File) -> std::io::Result<bool> {
    if unsafe { libc::flock(file.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) } == 0 {
        return Ok(true);
    }
    match std::io::Error::last_os_error() {
        error if error.kind() == ErrorKind::WouldBlock => Ok(false),
        error => Err(error),
    }
}

/// A removal that counts as done when there was nothing to remove.
fn gone(removed: std::io::Result<()>) -> std::io::Result<()> {
    match removed {
        Err(error) if error.kind() != ErrorKind::NotFound => Err(error),
        _ => Ok(()),
    }
}

fn parse(args: &[String]) -> anyhow::Result<(String, Options)> {
    let mut options = Options {
        ack: None,
        all: false,
        clear: false,
        discard: false,
        json: false,
        path: PathBuf::new(),
        server: None,
        stop_users: None,
        timeout: DEFAULT_TIMEOUT,
        tls: false,
        token_file: None,
    };
    let mut paths = Vec::new();
    let mut args = args.iter();
    let command = args.next().context(USAGE)?;
    while let Some(arg) = args.next() {
        let mut value = || {
            args.next()
                .with_context(|| format!("{arg} needs a value\n{USAGE}"))
        };
        let seconds = |text: &String| {
            let seconds = text.parse::<f64>().ok();
            seconds
                .and_then(|seconds| Duration::try_from_secs_f64(seconds).ok())
                .with_context(|| format!("bad {arg}"))
        };
        match (command.as_str(), arg.as_str()) {
            (_, "--ack") => options.ack = Some(value()?.parse().context("bad --ack")?),
            (_, "--json") => options.json = true,
            (_, "--timeout") => options.timeout = seconds(value()?)?,
            ("up", "--server") => options.server = Some(value()?.clone()),
            ("up", "--tls") => options.tls = true,
            ("up", "--token-file") => options.token_file = Some(PathBuf::from(value()?)),
            ("down" | "flush" | "status", "--all") => options.all = true,
            ("down", "--clear") => options.clear = true,
            ("down", "--discard") => options.discard = true,
            ("down", "--stop-users") => options.stop_users = Some(seconds(value()?)?),
            (_, flag) if flag.starts_with('-') => bail!("unknown option {flag}\n{USAGE}"),
            _ => paths.push(PathBuf::from(arg)),
        }
    }
    let known = ["up", "flush", "down", "status"].contains(&command.as_str());
    if !known || paths.len() != 1 {
        bail!("{USAGE}");
    }
    options.path = paths.remove(0);
    // An empty root would take every mount of this user.
    let named = match options.all {
        true => !options.path.as_os_str().is_empty(),
        false => options.path.file_name().is_some(),
    };
    if !named {
        bail!("{:?} is no mount point", options.path);
    }

    Ok((command.clone(), options))
}
