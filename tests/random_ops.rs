//! Random programs on real mounts, against a model of what the programs were told, with a server that
//! goes away, is killed or loses power, also while others make files that the mounts hear nothing of, or
//! another machine has the disk, a disk that fills up or is restored, mounts that are killed, and one that
//! comes and goes and changes nothing. Whatever was answered ok is on the
//! server or named as lost after it was made, no other file is harmed for it, and a killed mount leaves
//! the server where the mount stood at some moment. A call fails only where there is a reason for it.
//!
//! A run of the suite takes `SEQUENCES` fixed seeds. For a long one, about 100 a minute on 4 cores:
//! `FILE_SYSTEM_FIRST=1000 FILE_SYSTEM_SEQUENCES=2000 FILE_SYSTEM_WORKERS=20 cargo test --release
//! --features faults --test random_ops -- --nocapture`. `FILE_SYSTEM_SEED=<seed>` runs one again,
//! and with `FILE_SYSTEM_HOLD` set a sequence whose mount hangs stays as it is, to be looked at.
//! Needs /dev/fuse, curl, and fusermount3 when not run as root.

mod support;

use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Write};
use std::net::{Shutdown, TcpListener, TcpStream};
use std::os::fd::IntoRawFd;
use std::os::unix::fs::{FileExt, MetadataExt};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};
use support::Server;

/// Seeds that failed once.
const KNOWN: [u64; 28] = [
    80921, 90000, 90014, 90049, 90056, 90075, 90107, 90131, 110022, 120064, 120113, 130074, 140046,
    300553, 500011, 500020, 500035, 500058, 500137, 500151, 600069, 700181, 710176, 710374, 710408,
    710567, 710769, 800678,
];
/// And since the server answers some of them with `few-entries`, which the ones above never get.
const KNOWN_SINCE: [u64; 5] = [720269, 720363, 720808, 720892, 730480];
const SEQUENCES: u64 = 24;
const WORKERS: u64 = 8;
const ROUNDS: usize = 3;
/// How long a call may take while the server is away before the server comes back for it, and how long
/// it may take then.
const AWAY: Duration = Duration::from_millis(500);
const HANGS: Duration = Duration::from_secs(180);
/// Longer than the mount waits for the answer to a replace.
const LONG_AWAY: Duration = Duration::from_secs(33);
/// Kinds of steps.
const WRITES: u64 = 0;
const OPENS: u64 = 16;
const WRITES_HANDLE: u64 = 17;
/// What is in the files that no mount here wrote.
const OTHER: &[u8] = b"of someone else";
/// What a mount says besides when the disk is restored while it sorts out its queue.
const MENDING: &str = "while refused changes were sorted out";
/// Of a hundred calls at least this many go through, so a mount that refuses everything passes no run:
/// where the disk was not full, restored or behind what the mount knew, and in all rounds.
const FLOORS: [u64; 2] = [95, 70];
/// Below `both` are files in a folder that every mount writes, each its own. `t` and `u` come and go.
const NAMES: [&str; 12] = [
    "a", "b", "c", "tmp", "s/a", "s/b", "a", "b", "both/a", "both/b", "t/a", "t/b",
];

/// A small generator, the same everywhere.
struct Random(u64);

impl Random {
    fn below(&mut self, limit: u64) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut mixed = self.0;
        mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);

        (mixed ^ (mixed >> 31)) % limit
    }

    fn one_in(&mut self, chances: u64) -> bool {
        self.below(chances) == 0
    }

    fn pick<'a, T>(&mut self, from: &'a [T]) -> &'a T {
        &from[self.below(from.len() as u64) as usize]
    }
}

/// Forwards TCP to the server until it is cut, and again once it is joined.
#[derive(Clone)]
struct Proxy {
    address: String,
    cut: Arc<AtomicBool>,
    streams: Arc<Mutex<Vec<TcpStream>>>,
}

impl Proxy {
    fn start(upstream: String) -> Proxy {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let proxy = Proxy {
            address: listener.local_addr().unwrap().to_string(),
            cut: Arc::default(),
            streams: Arc::default(),
        };
        let (cut, streams) = (Arc::clone(&proxy.cut), Arc::clone(&proxy.streams));
        std::thread::spawn(move || {
            for client in listener.incoming().flatten() {
                let mut open = streams.lock().unwrap();
                if cut.load(Ordering::SeqCst) {
                    continue;
                }
                let Ok(server) = TcpStream::connect(&upstream) else {
                    continue;
                };
                for (from, to) in [(&client, &server), (&server, &client)] {
                    from.set_nodelay(true).unwrap();
                    let (mut from, mut to) = (from.try_clone().unwrap(), to.try_clone().unwrap());
                    std::thread::spawn(move || {
                        let _ = std::io::copy(&mut from, &mut to);
                        let _ = (from.shutdown(Shutdown::Both), to.shutdown(Shutdown::Both));
                    });
                }
                open.extend([client, server]);
            }
        });

        proxy
    }

    fn cut(&self) {
        let mut open = self.streams.lock().unwrap();
        self.cut.store(true, Ordering::SeqCst);
        for stream in open.drain(..) {
            let _ = stream.shutdown(Shutdown::Both);
        }
    }

    fn join(&self) {
        self.cut.store(false, Ordering::SeqCst);
    }
}

type Id = u64;

/// A file as its programs know it.
#[derive(Clone, Debug, Default)]
struct Inode {
    bytes: Arc<Vec<u8>>,
    /// Every content it had this round, the first one from before it.
    versions: Vec<Arc<Vec<u8>>>,
    /// `loose` at some time this round.
    failed: bool,
    /// A call failed half-way: its bytes may be anything.
    loose: bool,
    /// It was there when the round began.
    old: bool,
    /// Its bytes changed since.
    changed: bool,
    /// When a program last wrote it from the start.
    whole: u64,
    /// Its permissions, once a program set them this round.
    mode: Option<u32>,
}

impl Inode {
    fn fail(&mut self) {
        self.loose = true;
        self.failed = true;
    }
}

/// What the programs of one mount were told, below its directory.
#[derive(Clone, Debug, Default)]
struct Model {
    /// Which of `t` and `u` there are.
    dirs: BTreeSet<String>,
    files: BTreeMap<String, Id>,
    inodes: HashMap<Id, Inode>,
    /// For a file replaced by a rename, the file that took its place.
    replaced: HashMap<Id, Id>,
    next: Id,
}

impl Model {
    fn change(&mut self, id: Id, change: impl FnOnce(&mut Vec<u8>)) {
        let inode = self.inodes.get_mut(&id).unwrap();
        change(Arc::make_mut(&mut inode.bytes));
        inode.changed = true;
        inode.versions.push(inode.bytes.clone());
    }

    fn make(&mut self, name: &str) -> Id {
        self.next += 1;
        let made = Inode {
            versions: vec![Arc::default()],
            ..Inode::default()
        };
        self.inodes.insert(self.next, made);
        self.files.insert(name.to_string(), self.next);

        self.next
    }

    fn of(&self, name: &str) -> Option<&Inode> {
        self.files.get(name).map(|id| &self.inodes[id])
    }

    fn has_name(&self, id: Id) -> bool {
        self.files.values().any(|named| *named == id)
    }
}

/// One mount with the model of its directory.
struct Bay<'a> {
    base: String,
    child: Option<Child>,
    dir: tempfile::TempDir,
    /// Open files, each with the inode it was opened on.
    handles: Vec<(Arc<File>, Id)>,
    /// It lost something since it was mounted.
    lossy: bool,
    model: Model,
    proxy: Proxy,
    server: &'a Server,
    /// Paths whose files were synced, with the bytes they had and when.
    synced: BTreeMap<String, (Arc<Vec<u8>>, u64)>,
    /// What each call left, for a mount that is killed.
    steps: Vec<Model>,
    /// Names used after a loss of their file was told, when the program could not know what they lead
    /// to, until it made the file anew.
    unsure: BTreeSet<String>,
    /// All that were, this round.
    blurred: BTreeSet<String>,
    /// When the latest change of each name began, in microseconds: a loss told before that is another.
    touched: BTreeMap<String, u64>,
    /// How long a call waits for a server that is away before that comes back.
    patience: Duration,
    /// The server is or was away this round, or the disk nearly full: why a call may fail, and how.
    away: bool,
    limited: bool,
    /// The disk was put back to where this round began, and when the mount had heard of that.
    restored: bool,
    heard: Option<u64>,
    /// The server lost what the mount knew, this round.
    behind: bool,
    /// A call may fail or lose something this round.
    trouble: bool,
    wrong: Vec<String>,
    /// How many there were and how many went through: where nothing speaks against one, and in all rounds.
    calls: [(u64, u64); 2],
    /// A call of this step did something, or may have: one that a read-only mount refused did not.
    acted: bool,
    writeback: bool,
    /// What the next step does.
    forced: Option<u64>,
    /// It takes its time to sort out what was refused, so something can come in between.
    slow: bool,
    /// The server answers with so few entries that every change unlists a folder.
    few: bool,
    /// How many replaces came after another writer.
    late: u64,
    /// The connections of every mount of the sequence.
    proxies: Vec<Proxy>,
    log: Vec<String>,
    /// Where this round begins in `log`, and in what the mount said.
    since: usize,
    said: usize,
}

/// The bytes of one write: which write it was can be told from any of them.
fn bytes(tag: u64, len: usize) -> Vec<u8> {
    let tag = tag.to_le_bytes();

    (0..len).map(|at| tag[at % 3] ^ (at / 4096) as u8).collect()
}

impl<'a> Bay<'a> {
    fn new(server: &'a Server, number: usize, writeback: bool) -> Bay<'a> {
        let dir = tempfile::tempdir().unwrap();
        fs::create_dir(dir.path().join("mnt")).unwrap();
        let state = dir.path().join(".mnt.file-system");
        fs::create_dir(&state).unwrap();
        fs::set_permissions(&state, std::os::unix::fs::PermissionsExt::from_mode(0o700)).unwrap();

        Bay {
            base: format!("m{number}"),
            child: None,
            dir: dir,
            handles: Vec::new(),
            lossy: false,
            model: Model::default(),
            proxy: Proxy::start(server.mounts.clone()),
            server: server,
            synced: BTreeMap::new(),
            steps: Vec::new(),
            unsure: BTreeSet::new(),
            blurred: BTreeSet::new(),
            touched: BTreeMap::new(),
            patience: AWAY,
            away: false,
            limited: false,
            restored: false,
            heard: None,
            behind: false,
            trouble: false,
            wrong: Vec::new(),
            calls: [(0, 0); 2],
            acted: false,
            writeback: writeback,
            forced: None,
            slow: false,
            few: false,
            late: 0,
            proxies: Vec::new(),
            log: Vec::new(),
            since: 0,
            said: 0,
        }
    }

    fn at(&self, name: &str) -> PathBuf {
        self.dir.path().join("mnt").join(&self.path(name)[1..])
    }

    /// The path on the disk of what this mount calls `name`.
    fn path(&self, name: &str) -> String {
        match name.strip_prefix("both/") {
            Some(name) => format!("/both/{}-{name}", self.base),
            None => format!("/{}/{name}", self.base),
        }
    }

    /// True when a loss that was told at `since` or later is one of `name`, or of a folder it is in.
    fn told_since(&self, told: &[(u64, String)], name: &str, since: u64) -> bool {
        let path = self.path(name);
        let is_of = |word: &str| {
            let rest = path.strip_prefix(word.trim_end_matches([':', ',']));

            word.len() > 1 && rest.is_some_and(|rest| rest.is_empty() || rest.starts_with('/'))
        };
        let mut told = told.iter().filter(|(id, _)| *id >= since);

        told.any(|(_, text)| text.split_whitespace().any(is_of))
    }

    fn start(&mut self) {
        let log = OpenOptions::new()
            .create(true)
            .append(true)
            .open(self.dir.path().join("log"))
            .unwrap();
        let mut command = Command::new(env!("CARGO_BIN_EXE_file-system"));
        command.args(["mount", "--server", &self.proxy.address, "--cache-dir"]);
        command.arg(self.dir.path().join("cache"));
        command
            .arg("--state-dir")
            .arg(self.dir.path().join(".mnt.file-system"));
        if !self.writeback {
            command.arg("--no-writeback-cache");
        }
        let far = file_system::proto::unix_now() + 3600;
        command.arg(self.dir.path().join("mnt"));
        command.env("FILE_SYSTEM_TOKEN", self.server.token_for(&self.base, far));
        if self.slow {
            command.env("FILE_SYSTEM_FAULT", "slow-mend");
        }
        self.child = Some(command.stderr(log).spawn().unwrap());
        let mounted = self.dir.path().join("mnt");
        let up = || {
            let mounts = fs::read_to_string("/proc/self/mounts").unwrap();
            mounts.contains(&format!(" {} ", mounted.display()))
        };
        let deadline = Instant::now() + HANGS;
        while !up() {
            assert!(
                Instant::now() < deadline,
                "it does not mount\n{}",
                self.story()
            );
            std::thread::sleep(Duration::from_millis(3));
        }
        let _ = fs::create_dir_all(self.at("s"));
        for dir in [self.at(""), self.at("s"), self.dir.path().join("mnt/both")] {
            assert!(fs::read_dir(dir).unwrap().count() < 1000);
        }
    }

    /// Ends the process at once.
    fn kill(&mut self) {
        if let Some(mut child) = self.child.take() {
            let _ = (child.kill(), child.wait());
        }
        self.handles.clear();
        for [program, flag] in [["fusermount3", "-uz"], ["umount", "-l"]] {
            let mut unmount = Command::new(program);
            let unmount = unmount.arg(flag).arg(self.dir.path().join("mnt"));
            let done = unmount.stderr(Stdio::null()).status();
            if done.is_ok_and(|status| status.success()) {
                break;
            }
        }
    }

    /// The losses told so far that nobody read, with when each was told.
    fn notices(&self) -> Vec<(u64, String)> {
        let folder = self.dir.path().join(".mnt.file-system");
        let mut told: Vec<(u64, String)> = fs::read_dir(folder)
            .unwrap()
            .flatten()
            .filter_map(|entry| {
                let name = entry.file_name().to_string_lossy().into_owned();
                let id = name.strip_prefix("lost-")?.parse().ok()?;

                Some((id, fs::read_to_string(entry.path()).ok()?))
            })
            .collect();
        told.sort();

        told
    }

    /// Makes a call of a program. While the server is away one that waits for it has it come back.
    fn call<T: Send + 'static>(
        &mut self,
        what: String,
        call: impl FnOnce() -> std::io::Result<T> + Send + 'static,
    ) -> std::io::Result<T> {
        let (done, answer) = std::sync::mpsc::channel();
        std::thread::spawn(move || done.send(call()));
        let mut answered = answer.recv_timeout(self.patience);
        let give_up = Instant::now() + HANGS;
        while answered.is_err() && Instant::now() < give_up {
            // More than once: the call may have the connection cut itself, however late it runs. And all
            // of them: a program that it starts inherits the open files of every mount, and closes them.
            self.proxies.iter().for_each(Proxy::join);
            answered = answer.recv_timeout(AWAY);
        }
        let answered = answered.unwrap_or_else(|_| {
            if std::env::var_os("FILE_SYSTEM_HOLD").is_some() {
                println!(
                    "HELD {}: {what} hangs\n{}",
                    std::process::id(),
                    self.story()
                );
                std::thread::sleep(Duration::from_secs(86_400));
            }
            let leases = ask(self.server, "/leases", "").unwrap_or_default();
            let leases = String::from_utf8_lossy(&leases).into_owned();
            panic!("{what} hangs, {leases}\n{}", self.story())
        });
        let error = answered.as_ref().err().map(|error| error.to_string());
        let code = answered.as_ref().err().map(std::io::Error::raw_os_error);
        self.acted |= code != Some(Some(libc::EROFS));
        let free = !(self.limited || self.restored || self.behind || self.lossy);
        for calls in &mut self.calls[usize::from(!free)..] {
            calls.0 += 1;
            calls.1 += u64::from(error.is_none());
        }
        // The notice that explains it may be on its way to the disk.
        let explained = |code| {
            let give_up = Instant::now() + AWAY;
            while self.trouble && Instant::now() < give_up {
                if self.explains(&what, code) {
                    return true;
                }
                std::thread::sleep(Duration::from_millis(10));
            }

            false
        };
        if let (Some(error), Some(code)) = (&error, code)
            && !explained(code)
        {
            self.wrong
                .push(format!("{what} failed for no reason: {error}"));
        }
        self.log
            .push(format!("{what}: {}", error.as_deref().unwrap_or("ok")));

        answered
    }

    /// True when what happened to this mount so far is a reason for this errno, None of a
    /// `file-system` command.
    fn explains(&self, what: &str, code: Option<i32>) -> bool {
        let told = self.notices();
        match code {
            // What a name led to, or a file that is open, is another or gone.
            Some(
                libc::ESTALE
                | libc::ENOENT
                | libc::EEXIST
                | libc::ENOTEMPTY
                | libc::EIO
                | libc::EDQUOT,
            ) if self.restored => true,
            Some(libc::ECANCELED) if self.restored => told
                .iter()
                .any(|(_, text)| text.contains("changed the same names")),
            Some(libc::EDQUOT) => self.limited || self.lossy,
            Some(libc::EIO) => self.away || self.lossy || !told.is_empty(),
            // `check` looks for the notice.
            Some(libc::EROFS) => true,
            // A name does not lead where the program thinks once a loss of it was told or an answer lost.
            Some(libc::ENOENT | libc::EEXIST | libc::ENOTEMPTY) => {
                // An atomic save writes there first.
                let saves = what.starts_with("save ").then_some("tmp");
                let mut names = what.split_whitespace().chain(saves);
                let unnamed = told.iter().any(|(_, text)| text.contains("\nand "));

                self.lossy || unnamed || names.any(|name| self.doubtful(name, &told))
            }
            // The file was removed and is back, as that was refused: what was open on it is not.
            Some(libc::ESTALE) => {
                let which = what.strip_prefix("write handle ");
                let which = which.and_then(|rest| rest.split(' ').next()?.parse::<usize>().ok());
                let id = which.map(|which| self.handles[which].1);

                id.is_some_and(|id| {
                    // A server that lost power no longer has the removed files that are open.
                    let gone = self.behind && !self.model.has_name(id);
                    let had = self.names_had(id);

                    gone || had.iter().any(|name| self.doubtful(name, &told))
                })
            }
            Some(_) => false,
            None => true,
        }
    }

    /// True when `name`, a file or a folder, may not lead to what the program last had there.
    fn doubtful(&self, name: &str, told: &[(u64, String)]) -> bool {
        let inside = format!("{name}/");
        let within = |dir: &str| {
            name.strip_prefix(dir)
                .is_some_and(|rest| rest.starts_with('/'))
        };
        let is_it = |other: &String| other == name || other.starts_with(&inside) || within(other);
        let had = self.steps.iter().chain([&self.model]);
        let ids: BTreeSet<Id> = had
            .flat_map(|step| &step.files)
            .filter_map(|(other, id)| is_it(other).then_some(*id))
            .collect();
        let of_it = |id: &Id| {
            let failed = self.model.inodes.get(id).is_some_and(|inode| inode.failed);

            failed || (self.names_had(*id).iter()).any(|name| self.told_since(told, name, 0))
        };

        self.blurred.iter().any(is_it) || self.told_since(told, name, 0) || ids.iter().any(of_it)
    }

    /// Every name that a file had this round.
    fn names_had(&self, id: Id) -> BTreeSet<String> {
        let had = self.steps.iter().chain([&self.model]);
        let had = had.flat_map(|step| &step.files);

        had.filter(|(_, named)| **named == id)
            .map(|(name, _)| name.clone())
            .collect()
    }

    fn story(&self) -> String {
        let log = fs::read_to_string(self.dir.path().join("log")).unwrap_or_default();

        format!("{}:\n  {}\n{log}", self.base, self.log.join("\n  "))
    }

    /// How many files the mount said this round that a restore replaced. None before it heard of one.
    fn replaced_by_restore(&self) -> Option<usize> {
        let log = fs::read_to_string(self.dir.path().join("log")).unwrap_or_default();
        let told = log.get(self.said..).unwrap_or_default().lines();
        let told = told.filter(|line| line.contains("the disk was restored at seq"));

        told.map(|line| {
            let count = line
                .rsplit(": ")
                .next()
                .and_then(|end| end.split(' ').next());

            count.and_then(|count| count.parse().ok()).unwrap_or(0)
        })
        .reduce(|a: usize, b| a + b)
    }

    /// One random call of a program, and what it means when it is answered ok.
    fn step(&mut self, random: &mut Random, tag: u64) {
        self.acted = false;
        if self.restored && self.heard.is_none() && self.replaced_by_restore().is_some() {
            self.heard = Some(now());
            // It took back the permissions set before it.
            for inode in self.model.inodes.values_mut() {
                inode.mode = None;
            }
        }
        let (name, other) = (self.pick(random), self.pick(random));
        for name in [&name, &other] {
            if let Some((dir @ ("t" | "u"), _)) = name.split_once('/')
                && !self.model.dirs.contains(dir)
            {
                let at = self.at(dir);
                let made = self.call(format!("make {dir}"), move || fs::create_dir(at));
                self.model.dirs.insert(dir.to_string());
                self.steps.push(self.model.clone());
                if made.is_err() {
                    self.blur([dir.to_string()]);
                    return;
                }
            }
        }
        let sizes = [0, 5, 700, 3_000, 60_000, 200_000];
        let len = match random.one_in(60) {
            true => 17 << 20,
            false => *random.pick(&sizes),
        };
        let (at, to) = (self.at(&name), self.at(&other));
        let mut there = self.model.files.get(&name).copied();
        let mut names = vec![name.clone()];
        let began = now();
        // What the program made anew here, so it knows again what the names lead to.
        let mut anew = Vec::new();
        let doubted = |bay: &Bay, name: &str| {
            let since = bay.touched.get(name).copied().unwrap_or(0);

            bay.unsure.contains(name) || bay.told_since(&bay.notices(), name, since)
        };
        let drawn = random.below(28);
        let drawn = self.forced.take().unwrap_or(drawn);
        let what = match (drawn, there, self.model.files.get(&other)) {
            (5..=16 | 20..=24, None, _) | (13 | 20 | 21 | 24, _, Some(_)) | (12, _, None) => 0,
            (17 | 18, ..) if self.handles.is_empty() => 16,
            (what, ..) => what,
        };
        match what {
            0..=2 => {
                let data = bytes(tag, len);
                let new = data.clone();
                let doubt = doubted(self, &name);
                if doubt {
                    there = None;
                    self.blur(self.alike(&name));
                    self.model.files.remove(&name);
                }
                let done = self.call(format!("write {name} {len}"), move || {
                    if doubt {
                        clear(&at)?;
                    }
                    write(&at, &data)
                });
                if done.is_ok() {
                    anew.push(name.clone());
                }
                let id = there.unwrap_or_else(|| match done {
                    Ok(()) => self.model.make(&name),
                    // Made or not: the file may be there, empty or cut short.
                    Err(_) => self.model.make(&name),
                });
                match done {
                    Ok(()) => {
                        self.model.change(id, |bytes| bytes.clear());
                        self.model.change(id, |bytes| *bytes = new);
                        let inode = self.model.inodes.get_mut(&id).unwrap();
                        (inode.loose, inode.whole) = (false, began);
                    }
                    Err(_) => self.fail(&[&name]),
                }
            }
            3 | 4 => {
                // An atomic save.
                let data = bytes(tag, len);
                let new = data.clone();
                let tmp = self.at("tmp");
                names = vec!["tmp".to_string(), name.clone()];
                if name == "tmp" {
                    return;
                }
                let doubt = doubted(self, "tmp");
                if doubt {
                    self.blur(self.alike("tmp"));
                    self.model.files.remove("tmp");
                }
                let saved = self.call(format!("save {name} {len}"), move || {
                    if doubt {
                        clear(&tmp)?;
                    }
                    write(&tmp, &data)?;
                    fs::rename(&tmp, &at)
                });
                match saved {
                    Ok(()) => {
                        let id = match self.model.files.get("tmp") {
                            Some(id) => *id,
                            None => self.model.make("tmp"),
                        };
                        self.model.change(id, |bytes| bytes.clear());
                        self.model.change(id, |bytes| *bytes = new);
                        let inode = self.model.inodes.get_mut(&id).unwrap();
                        (inode.loose, inode.whole) = (false, began);
                        self.steps.push(self.model.clone());
                        self.rename("tmp", &name);
                        anew = names.clone();
                    }
                    Err(_) => {
                        if !self.model.files.contains_key("tmp") {
                            self.model.make("tmp");
                        }
                        self.fail(&["tmp"]);
                    }
                }
            }
            5 | 6 if there.is_some() => {
                let data = bytes(tag, len.min(200_000));
                let new = data.clone();
                let done = self.call(format!("append {name} {}", new.len()), move || {
                    let mut file = OpenOptions::new().append(true).open(at)?;
                    file.write_all(&data)?;
                    close(file)
                });
                match done {
                    Ok(()) => self.model.change(there.unwrap(), |bytes| bytes.extend(new)),
                    Err(_) => self.fail(&[&name]),
                }
            }
            7 if there.is_some() => {
                let held = self.model.of(&name).unwrap().bytes.len() as u64;
                let offset = random.below(held + 1);
                let data = bytes(tag, len.min(60_000));
                let new = data.clone();
                let done = self.call(
                    format!("write {name} at {offset} {}", new.len()),
                    move || {
                        let file = OpenOptions::new().write(true).open(at)?;
                        file.write_all_at(&data, offset)?;
                        close(file)
                    },
                );
                match done {
                    Ok(()) => self.model.change(there.unwrap(), |bytes| {
                        let (from, to) = (offset as usize, offset as usize + new.len());
                        bytes.resize(bytes.len().max(to), 0);
                        bytes[from..to].copy_from_slice(&new);
                    }),
                    Err(_) => self.fail(&[&name]),
                }
            }
            8 | 9 if there.is_some() => {
                let held = self.model.of(&name).unwrap().bytes.len() as u64;
                let size = match random.one_in(4) {
                    true => held + random.below(50_000),
                    false => random.below(held + 1),
                };
                let done = self.call(format!("cut {name} to {size}"), move || {
                    let file = OpenOptions::new().write(true).open(at)?;
                    file.set_len(size)?;
                    close(file)
                });
                match done {
                    Ok(()) => self
                        .model
                        .change(there.unwrap(), |bytes| bytes.resize(size as usize, 0)),
                    Err(_) => self.fail(&[&name]),
                }
            }
            10 | 11 if there.is_some() && name != other => {
                names.push(other.clone());
                let done = self.call(format!("rename {name} {other}"), move || fs::rename(at, to));
                if done.is_ok() {
                    self.rename(&name, &other);
                }
            }
            12 if there.is_some() && self.model.of(&other).is_some() && name != other => {
                names.push(other.clone());
                let done = self.call(format!("exchange {name} {other}"), move || {
                    let path =
                        |path: &Path| std::ffi::CString::new(path.to_str().unwrap()).unwrap();
                    let (at, to) = (path(&at), path(&to));
                    let cwd = libc::AT_FDCWD;
                    match unsafe { libc::renameat2(cwd, at.as_ptr(), cwd, to.as_ptr(), 2) } {
                        0 => Ok(()),
                        _ => Err(std::io::Error::last_os_error()),
                    }
                });
                if done.is_ok() {
                    let files = &mut self.model.files;
                    let (first, second) = (files[&name], files[&other]);
                    files.insert(name.clone(), second);
                    files.insert(other.clone(), first);
                }
            }
            13 if there.is_some() && self.model.of(&other).is_none() => {
                names.push(other.clone());
                let done = self.call(format!("link {name} {other}"), move || {
                    fs::hard_link(at, to)
                });
                if done.is_ok() {
                    self.model.files.insert(other.clone(), there.unwrap());
                }
            }
            14 | 15 if there.is_some() => {
                let done = self.call(format!("remove {name}"), move || fs::remove_file(at));
                if done.is_ok() {
                    self.model.files.remove(&name);
                }
            }
            16 if there.is_some() => {
                let opened = self.call(
                    format!("open {name} as {}", self.handles.len()),
                    move || OpenOptions::new().read(true).write(true).open(at),
                );
                if let Ok(file) = opened {
                    self.handles.push((Arc::new(file), there.unwrap()));
                }
            }
            17 | 18 if !self.handles.is_empty() => {
                let which = random.below(self.handles.len() as u64) as usize;
                let (file, id) = self.handles[which].clone();
                names = self.names_of(id);
                let data = bytes(tag, len.min(3_000));
                let new = data.clone();
                let done = self.call(format!("write handle {which} {}", new.len()), move || {
                    file.write_all_at(&data, 0)
                });
                match done {
                    Ok(()) => self.model.change(id, |bytes| {
                        bytes.resize(bytes.len().max(new.len()), 0);
                        bytes[..new.len()].copy_from_slice(&new);
                    }),
                    Err(_) => self.model.inodes.get_mut(&id).unwrap().fail(),
                }
            }
            20 | 21 => {
                // As git keeps an object: a link in its place, then the first name goes.
                names.push(other.clone());
                let done = self.call(format!("link {name} {other}"), {
                    let at = at.clone();
                    move || fs::hard_link(at, to)
                });
                if done.is_ok() {
                    self.model.files.insert(other.clone(), there.unwrap());
                    self.steps.push(self.model.clone());
                    let gone = self.call(format!("remove {name}"), move || fs::remove_file(at));
                    if gone.is_ok() {
                        self.model.files.remove(&name);
                    }
                }
            }
            24 => {
                // A save that moves the old version aside first.
                names.push(other.clone());
                let data = bytes(tag, len);
                let new = data.clone();
                let aside = to.clone();
                let from = at.clone();
                let moved = self.call(format!("rename {name} {other}"), move || {
                    fs::rename(from, aside)
                });
                if moved.is_ok() {
                    self.rename(&name, &other);
                    self.steps.push(self.model.clone());
                    let done = self.call(format!("write {name} {len}"), move || write(&at, &data));
                    let id = self.model.make(&name);
                    match done {
                        Ok(()) => self.model.change(id, |bytes| *bytes = new),
                        Err(_) => self.fail(&[&name]),
                    }
                    self.steps.push(self.model.clone());
                    if done.is_ok() {
                        let gone =
                            self.call(format!("remove {other}"), move || fs::remove_file(to));
                        if gone.is_ok() {
                            self.model.files.remove(&other);
                        }
                    }
                }
            }
            22 | 23 => {
                // `file-system replace`, whose answer may never come.
                if name == "tmp" {
                    return;
                }
                names = vec!["tmp".to_string(), name.clone()];
                if names.iter().any(|name| doubted(self, name)) {
                    return self.blur(names);
                }
                let data = bytes(tag, len);
                let new = data.clone();
                let tmp = self.at("tmp");
                let made = self.call(format!("write tmp {len}"), {
                    let tmp = tmp.clone();
                    move || write(&tmp, &data)
                });
                let id = match self.model.files.get("tmp") {
                    Some(id) => *id,
                    None => self.model.make("tmp"),
                };
                match made {
                    Ok(()) => self.model.change(id, |bytes| *bytes = new),
                    Err(_) => self.fail(&["tmp"]),
                }
                self.steps.push(self.model.clone());
                let alone = self.away || self.restored || self.behind;
                if made.is_ok() && self.few && !alone && random.one_in(2) {
                    return self.replace_late(&name);
                }
                if made.is_ok() {
                    let cut = random.one_in(3).then(|| random.below(30));
                    if cut.is_some() && random.one_in(8) {
                        self.patience = LONG_AWAY;
                    }
                    self.trouble |= cut.is_some();
                    self.away |= cut.is_some();
                    let proxy = self.proxy.clone();
                    let what = format!("replace {name} {len}, cut after {cut:?}");
                    let done = self.call(what, move || {
                        let version = file_system(&["file-version"], &[&at])?;
                        let cutter = std::thread::spawn(move || {
                            if let Some(after) = cut {
                                std::thread::sleep(Duration::from_millis(after));
                                proxy.cut();
                            }
                        });
                        let version = ["replace", "--if-version", version.trim()];
                        let done = file_system(&version, &[&tmp, &at]);
                        cutter.join().unwrap();

                        done
                    });
                    self.patience = AWAY;
                    match done {
                        Ok(_) => self.rename("tmp", &name),
                        // It went through or it did not.
                        Err(_) => self.blur(names.clone()),
                    }
                }
            }
            25 => {
                names.clear();
                let (from, to) = match self.model.dirs.iter().next().cloned() {
                    Some(from) if self.model.dirs.len() == 1 => {
                        let to = if from == "t" { "u" } else { "t" };
                        (from, to.to_string())
                    }
                    _ => return,
                };
                let inside = format!("{from}/");
                let files = self.model.files.clone();
                let files = files.iter().filter(|(name, _)| name.starts_with(&inside));
                names.extend([from.clone(), to.clone()]);
                let (at, there) = (self.at(&from), self.at(&to));
                let done = self.call(format!("rename {from} {to}"), move || fs::rename(at, there));
                for (name, id) in files {
                    let moved = name.replacen(&inside, &format!("{to}/"), 1);
                    names.extend([name.clone(), moved.clone()]);
                    if done.is_ok() {
                        self.model.files.remove(name);
                        self.model.files.insert(moved, *id);
                    }
                }
                if done.is_ok() {
                    self.model.dirs.remove(&from);
                    self.model.dirs.insert(to);
                }
            }
            26 => {
                names.clear();
                let full = |dir: &String| {
                    let inside = format!("{dir}/");
                    self.model
                        .files
                        .keys()
                        .any(|name| name.starts_with(&inside))
                };
                let Some(dir) = self.model.dirs.iter().find(|dir| !full(dir)).cloned() else {
                    return;
                };
                let at = self.at(&dir);
                // What the program lost there may be in the way.
                let doubt = self.blurred.iter().any(|name| name.starts_with(&dir));
                let before = self.trouble;
                self.trouble |= doubt;
                let done = self.call(format!("remove folder {dir}"), move || fs::remove_dir(at));
                self.trouble = before;
                match done {
                    Ok(()) => drop(self.model.dirs.remove(&dir)),
                    Err(_) => self.blur([dir]),
                }
            }
            27 if there.is_some() && random.one_in(2) => {
                // Sent up to a second later, unlike what a close leaves.
                let _ = self.call(format!("touch {name}"), move || {
                    support::set_mtime(&at, 1_000_000 + tag as i64)
                });
            }
            27 if there.is_some() => {
                let mode = *random.pick(&[0o600, 0o640, 0o755]);
                let done = self.call(format!("chmod {name} {mode:o}"), move || {
                    fs::set_permissions(at, std::os::unix::fs::PermissionsExt::from_mode(mode))
                });
                let inode = self.model.inodes.get_mut(&there.unwrap()).unwrap();
                inode.mode = done.is_ok().then_some(mode);
            }
            _ => {
                let folder = random.one_in(3);
                let which = match folder || there.is_none() {
                    true => self.at(""),
                    false => at,
                };
                let what = match folder || there.is_none() {
                    true => "the folder".to_string(),
                    false => name.clone(),
                };
                let done = self.call(format!("sync {what}"), move || {
                    File::open(which)?.sync_all()
                });
                match (done, self.model.of(&name)) {
                    (Ok(()), Some(inode)) if what == name => {
                        let synced = (inode.bytes.clone(), began);
                        self.synced.insert(name.clone(), synced);
                    }
                    // It heard that the file lost something, and not what.
                    (Err(_), Some(_)) if what == name => self.fail(&[&name]),
                    _ => {}
                }
                names.clear();
            }
        }
        // A file of which a loss was told is not what the program thinks, nor is what it makes of it.
        let told = self.notices();
        let alike: BTreeSet<String> = names.iter().flat_map(|name| self.alike(name)).collect();
        let lost = |name: &String| {
            let since = self.touched.get(name).copied().unwrap_or(0);

            self.unsure.contains(name) || self.told_since(&told, name, since)
        };
        let (sure, lost) = (!alike.iter().any(lost), alike.iter().any(lost));
        if self.acted {
            let alike = alike.iter().map(|name| (name.clone(), began));
            self.touched.extend(alike);
        }
        if lost {
            self.blur(alike);
        }
        let since = |name: &String| self.told_since(&told, name, began);
        if !sure && !anew.iter().any(since) {
            for name in anew {
                self.unsure.remove(&name);
            }
        }
        let model = &self.model;
        self.synced.retain(|name, (bytes, _)| {
            model
                .of(name)
                .is_some_and(|inode| !inode.loose && inode.bytes == *bytes)
        });
        self.steps.push(self.model.clone());
    }

    /// A name for a call: folders that are not there are made only now and then.
    fn pick(&self, random: &mut Random) -> String {
        let name = random.pick(&NAMES).to_string();
        match name.strip_prefix("t/") {
            Some(file) if self.model.dirs.contains("u") => format!("u/{file}"),
            Some(file) if self.model.dirs.is_empty() && random.one_in(2) => file.to_string(),
            _ => name,
        }
    }

    /// `name` and every other name of its file.
    fn alike(&self, name: &str) -> Vec<String> {
        let id = self.model.files.get(name);
        let others = id.map_or(Vec::new(), |id| self.names_of(*id));

        others.into_iter().chain([name.to_string()]).collect()
    }

    /// Closes what is open. A write that only the kernel had is refused then, and the program hears it.
    fn close_handles(&mut self) {
        for (which, (file, id)) in std::mem::take(&mut self.handles).into_iter().enumerate() {
            let Ok(file) = Arc::try_unwrap(file) else {
                continue;
            };
            if let Err(error) = close(file) {
                self.log.push(format!("close handle {which}: {error}"));
                self.model.inodes.get_mut(&id).unwrap().fail();
            }
        }
    }

    /// Replaces `name` by `tmp` once another writer changed it: the replace says so and changes nothing.
    fn replace_late(&mut self, name: &str) {
        let (tmp, at) = (self.at("tmp"), self.at(name));
        let seen = self.call(format!("version of {name}"), {
            let at = at.clone();
            move || file_system(&["file-version"], &[&at])
        });
        let path = self.path(name);
        if let Ok(seen) = seen
            && self.server.put(&path, OTHER)
        {
            self.trouble = true;
            let late = self.call(format!("replace {name} too late"), move || {
                file_system(&["replace", "--if-version", seen.trim()], &[&tmp, &at])
            });
            if late.is_ok() || ask(self.server, "/file", &path).as_deref() != Some(OTHER) {
                self.wrong
                    .push(format!("replace {name} went over a newer version"));
            }
            self.late += 1;
        }
        let names = [self.alike("tmp"), self.alike(name)].concat();
        self.blur(names);
    }

    /// The program does not know what `names` lead to any more.
    fn blur(&mut self, names: impl IntoIterator<Item = String>) {
        for name in names {
            self.synced.remove(&name);
            self.blurred.insert(name.clone());
            self.unsure.insert(name);
        }
    }

    fn names_of(&self, id: Id) -> Vec<String> {
        let files = self.model.files.iter();

        files
            .filter(|(_, named)| **named == id)
            .map(|(name, _)| name.clone())
            .collect()
    }

    fn fail(&mut self, names: &[&str]) {
        for name in names {
            if let Some(id) = self.model.files.get(*name) {
                self.model.inodes.get_mut(id).unwrap().fail();
            }
        }
    }

    fn rename(&mut self, from: &str, to: &str) {
        let Some(id) = self.model.files.get(from).copied() else {
            return;
        };
        if self.model.files.get(to) == Some(&id) {
            return;
        }
        self.model.files.remove(from);
        if let Some(gone) = self.model.files.insert(to.to_string(), id)
            && !self.model.has_name(gone)
        {
            self.model.replaced.insert(gone, id);
        }
    }

    /// After a restore: what is written now is saved.
    fn goes_on(&mut self) -> Result<(), String> {
        self.hears_of_the_limit();
        let at = self.at("s/after");
        // The server may have lost the folder, and said so.
        let folder = self.at("s");
        let done = self.call("write after the restore".to_string(), move || {
            fs::create_dir_all(folder)?;
            write(&at, b"after")?;
            File::open(&at)?.sync_all()
        });
        let held = ask(self.server, "/file", &self.path("s/after"));
        let gone = self.at("s/after");
        let removed = self.call("and remove it".to_string(), || fs::remove_file(gone));
        match (done, held.as_deref(), removed) {
            (Ok(()), Some(b"after"), Ok(())) => Ok(()),
            ends => Err(format!("it does not go on: {ends:?}\n{}", self.story())),
        }
    }

    /// The files the server has of this mount, each with its inode number, its permissions and its time.
    fn inodes_on_server(&self) -> BTreeMap<String, (u64, u32, i64, Vec<u8>)> {
        let mut found = BTreeMap::new();
        let own = format!("{}-", self.base);
        for dir in ["", "s/", "t/", "u/", "both/"] {
            let path = match dir {
                "both/" => "/both".to_string(),
                dir => self.path(dir.trim_end_matches('/')),
            };
            for file in listed(self.server, &path, "file") {
                let name = file["name"].as_str().unwrap();
                let name = match (dir, name.strip_prefix(&own)) {
                    ("both/", None) => continue,
                    ("both/", Some(name)) => name,
                    _ => name,
                };
                let name = format!("{dir}{name}");
                let Some(bytes) = ask(self.server, "/file", &self.path(&name)) else {
                    // The mount may have sent since that it is gone.
                    let now = listed(self.server, &path, "file");
                    let still = now.iter().any(|other| other["ino"] == file["ino"]);
                    assert!(
                        !still,
                        "{name}: listed and not to be read\n{}",
                        self.story()
                    );
                    continue;
                };
                let mode = file["mode"].as_u64().unwrap() as u32;
                let (ino, time) = (file["ino"].as_u64(), file["mtime_ns"].as_i64());
                found.insert(name, (ino.unwrap(), mode, time.unwrap(), bytes));
            }
        }

        found
    }

    /// Starts a round from what the server has.
    fn begin(&mut self) {
        let held = self.inodes_on_server();
        self.model = Model::default();
        let mut ids = HashMap::new();
        for dir in listed(self.server, &self.path(""), "dir") {
            let name = dir["name"].as_str().unwrap();
            if name != "s" {
                self.model.dirs.insert(name.to_string());
            }
        }
        for (name, (ino, .., bytes)) in held {
            if let Some(id) = ids.get(&ino) {
                self.model.files.insert(name, *id);
                continue;
            }
            let id = self.model.make(&name);
            ids.insert(ino, id);
            let inode = self.model.inodes.get_mut(&id).unwrap();
            inode.bytes = Arc::new(bytes);
            inode.versions = vec![Arc::clone(&inode.bytes)];
            inode.old = true;
        }
        self.synced.clear();
        self.unsure.clear();
        self.blurred.clear();
        self.touched.clear();
        self.steps = vec![self.model.clone()];
        self.since = self.log.len();
        self.heard = None;
        let log = fs::metadata(self.dir.path().join("log"));
        self.said = log.map_or(0, |log| log.len() as usize);
        let folder = self.dir.path().join(".mnt.file-system");
        for (id, _) in self.notices() {
            fs::remove_file(folder.join(format!("lost-{id}"))).unwrap();
        }
    }

    /// Waits until the mount has asked the server how things stand: before that it goes by the limit
    /// it last heard of.
    fn hears_of_the_limit(&self) {
        let deadline = Instant::now() + HANGS;
        loop {
            let output = Command::new(env!("CARGO_BIN_EXE_file-system"))
                .arg("status")
                .arg(self.dir.path().join("mnt"))
                .output()
                .unwrap();
            let status: Value = serde_json::from_slice(&output.stdout).unwrap_or_default();
            if status["checked"] == true {
                return;
            }
            assert!(Instant::now() < deadline, "{status}\n{}", self.story());
        }
    }

    /// Compares what the server has with what the programs were told.
    fn check(&self, killed: bool, limited: bool) -> Result<(), String> {
        let on_server = self.inodes_on_server();
        let modes: BTreeMap<&String, u32> = on_server
            .iter()
            .map(|(name, (_, mode, ..))| (name, *mode))
            .collect();
        let held: BTreeMap<String, Vec<u8>> = on_server
            .iter()
            .map(|(name, (.., bytes))| (name.clone(), bytes.clone()))
            .collect();
        let told = self.notices();
        let mark = fs::read(self.dir.path().join(".mnt.file-system/mark")).unwrap_or_default();
        let anything = killed && mark == b"1";
        // Losses that were counted and not named.
        let mut more: usize = (told.iter().flat_map(|(_, text)| text.lines()))
            .filter_map(|line| {
                line.strip_prefix("and ")?
                    .split(' ')
                    .next()?
                    .parse::<usize>()
                    .ok()
            })
            .sum();
        let model = &self.model;
        // A file is told under a name it had then.
        let told_after = |name: &str, since: u64| {
            let id = model.files.get(name);
            let had = self.steps.iter().flat_map(|step| &step.files);
            let had = had.filter(|(_, other)| id.is_some() && Some(*other) == id);
            let names: BTreeSet<&str> = had.map(|(name, _)| name.as_str()).chain([name]).collect();

            names.iter().any(|name| self.told_since(&told, name, since))
        };
        let told_of = |name: &str| told_after(name, 0);
        let named = |name: &str| {
            let since = self.touched.get(name).copied().unwrap_or(0);

            anything || told_after(name, since)
        };
        let saved = |name: &str| match (model.of(name), held.get(name)) {
            (Some(inode), Some(bytes)) => {
                let mode = inode
                    .mode
                    .is_none_or(|mode| modes[&name.to_string()] == mode);

                inode.loose || (*inode.bytes == *bytes && mode)
            }
            (None, None) => true,
            // A create that failed may have made the file.
            (Some(inode), None) => inode.loose,
            (None, Some(_)) => false,
        };
        // The server lost the new name of the folder it is in, which was told: it is under the old one.
        let went_along = |name: &str| {
            let there = ["t/", "u/"].iter().any(|dir| {
                let file = name.strip_prefix("t/").or(name.strip_prefix("u/"));
                let other = file.map(|file| format!("{dir}{file}"));
                let bytes = other.and_then(|other| held.get(&other));

                bytes
                    .is_some_and(|bytes| model.of(name).is_some_and(|inode| *inode.bytes == *bytes))
            });

            there && self.told_since(&told, "t", 0) && self.told_since(&told, "u", 0)
        };
        let mut wrong = self.wrong.clone();
        let refused = |line: &String| line.contains("(os error 30)");
        if self.log[self.since..].iter().any(refused)
            && !told.iter().any(|(_, text)| text.contains("was cut off"))
        {
            wrong.push("read-only for no reason".to_string());
        }
        if self.restored {
            wrong.extend(self.wrong_since_restore(&held, |name| {
                saved(name) || named(name) || more > 0 || self.unsure.contains(name)
            }));
        }
        if self.restored && wrong.is_empty() {
            return Ok(());
        }
        let names: BTreeSet<&String> = model.files.keys().chain(held.keys()).collect();
        for name in names {
            if !saved(name)
                && !named(name)
                && !went_along(name)
                && !self.unsure.contains(name.as_str())
            {
                if more > 0 {
                    more -= 1;
                    continue;
                }
                let sizes = (
                    model.of(name).map(|inode| inode.bytes.len()),
                    held.get(name).map(Vec::len),
                );
                wrong.push(format!("{name}: neither saved nor named, {sizes:?}"));
            }
        }
        for (name, (bytes, at)) in &self.synced {
            // Told as lost before that sync: it was of the older file that the name leads to again.
            let since = self.touched.get(name).copied().unwrap_or(0);
            let before: Vec<_> = told.iter().filter(|(id, _)| id < at).cloned().collect();
            let older = self.told_since(&before, name, since);
            if held.get(name) != Some(&**bytes) && !self.unsure.contains(name) && !older {
                wrong.push(format!("{name}: synced and not there"));
            }
        }
        for (name, id) in &self.steps[0].files {
            let old = &self.steps[0].inodes[id];
            let touched = model.inodes[id].changed || model.inodes[id].loose;
            let there = held.values().any(|bytes| *bytes == *old.bytes);
            // A name it had may lead elsewhere since a change was refused, as the program was told.
            let had = self.steps.iter().flat_map(|step| &step.files);
            let mut had = had.filter(|(_, other)| *other == id);
            if touched || there || had.any(|(name, _)| self.blurred.contains(name)) {
                continue;
            }
            // It is gone: a program removed it, or put a file in its place that is whole.
            match self.steps.iter().position(|step| !step.has_name(*id)) {
                None => wrong.push(format!("{name}: the file from before is gone")),
                Some(removed) if !self.stood(removed, &held, *id) => wrong.push(format!(
                    "{name}: the file from before is gone for one that is not whole"
                )),
                Some(_) => {}
            }
        }
        for (name, bytes) in &held {
            // Bytes in line for the server are read when they go: of a file that was cut or removed
            // since there may be zeros, until that change arrives too. A file told as lost misses some.
            let told = self.blurred.contains(name) || told_of(name);
            if !told && !self.wrote(name, bytes, killed) {
                wrong.push(format!("{name}: holds bytes that nobody wrote to it"));
            }
        }
        if killed && !limited && !self.is_a_moment(&held) {
            wrong.push("the server stands where the mount never stood".to_string());
        }
        match wrong.is_empty() {
            true => Ok(()),
            false => Err(format!(
                "{}\nnotices: {told:?}\nmark: {}\nsaved: {:?}\n{}",
                wrong.join("\n"),
                String::from_utf8_lossy(&mark),
                held.iter()
                    .map(|(name, bytes)| (name, bytes.len()))
                    .collect::<Vec<_>>(),
                self.story()
            )),
        }
    }

    /// What a restore does not explain: a file that no program touched this round is not as it was when the
    /// round began, or one that a program wrote whole once the mount had heard of it is not `safe`.
    fn wrong_since_restore(
        &self,
        held: &BTreeMap<String, Vec<u8>>,
        safe: impl Fn(&str) -> bool,
    ) -> Vec<String> {
        let mut wrong = Vec::new();
        for (name, id) in &self.steps[0].files {
            let inode = &self.model.inodes[id];
            // The restore brings all its names back, and a program may write to it through any of them.
            let names = self.steps[0].files.iter().filter(|(_, other)| *other == id);
            let mut names = names.map(|(name, _)| name);
            let stayed = names.all(|name| {
                let mut steps = self.steps.iter();

                steps.all(|step| step.files.get(name) == Some(id))
            });
            let as_it_was = held.get(name) == Some(&*self.steps[0].inodes[id].bytes);
            if stayed && !inode.changed && !inode.failed && !as_it_was {
                wrong.push(format!("{name}: not touched and not as it was"));
            }
        }
        for (name, id) in &self.model.files {
            let whole = self.model.inodes[id].whole;
            let later = self.heard.is_some_and(|heard| whole > heard);
            if later && self.names_had(*id).len() == 1 && !safe(name) {
                wrong.push(format!(
                    "{name}: written after the restore, neither saved nor named"
                ));
            }
        }

        wrong
    }

    /// True when the name that file `old` had last before call `removed` leads on the server to what a
    /// program had there since: a whole file, or none.
    fn stood(&self, removed: usize, held: &BTreeMap<String, Vec<u8>>, old: Id) -> bool {
        let before = &self.steps[removed - 1].files;
        let names = before.iter().filter(|(_, id)| **id == old);

        names.map(|(name, _)| name).all(|name| {
            let mut since = self.steps[removed..].iter();
            // Removed, not replaced: what came to the name later may still be on its way.
            let free = !self.steps[removed].files.contains_key(name);
            self.blurred.contains(name)
                || (free && self.follows(removed, held, old))
                || !free
                    && since.any(|step| match (step.files.get(name), held.get(name)) {
                        (None, None) => true,
                        (Some(id), Some(bytes)) => {
                            let known = &self.model.inodes[id];
                            let whole = known.versions.iter().any(|version| **version == *bytes);

                            whole
                                || known.failed
                                || known.versions.len() > step.inodes[id].versions.len()
                        }
                        _ => false,
                    })
        })
    }

    /// True when a file that a program made where file `old` stood before, and that was there when `old`
    /// was removed by call `removed`, is whole on the server or gone since.
    fn follows(&self, removed: usize, held: &BTreeMap<String, Vec<u8>>, old: Id) -> bool {
        let now = &self.steps[removed - 1].files;
        let had = self.steps[..removed].iter().rev().map(|step| {
            let names = step.files.iter().filter(|(_, id)| **id == old);
            let names = names.map(|(name, _)| name);

            names.filter(|name| now.get(*name).is_some_and(|made| *made != old))
        });
        // The latest place of it where something stands counts.
        let had: Vec<&String> = had
            .map(Iterator::collect::<Vec<_>>)
            .find(|names| !names.is_empty())
            .unwrap_or_default();

        had.into_iter().all(|name| {
            let made = self.steps[removed - 1]
                .files
                .get(name)
                .filter(|id| **id != old);
            let Some(made) = made else {
                return true;
            };
            let known = &self.model.inodes[made];
            let still = self.steps[removed..]
                .iter()
                .all(|step| step.files.get(name) == Some(made));
            // The first version is what the file held before the round, or nothing.
            let before = self.steps[0].inodes.contains_key(made) && known.versions.len() == 1;
            let whole = || {
                held.get(name).is_some_and(|bytes| {
                    known.versions[usize::from(!before)..]
                        .iter()
                        .any(|version| **version == *bytes)
                })
            };

            !still || known.failed || self.blurred.contains(name) || whole()
        })
    }

    /// True when each of `bytes` was written there to a file that had this name, or may have been by a
    /// call that failed, or with `zeros` was not written yet.
    fn wrote(&self, name: &str, bytes: &[u8], zeros: bool) -> bool {
        let ids: BTreeSet<Id> = self
            .steps
            .iter()
            .filter_map(|step| step.files.get(name).copied())
            .collect();
        let known: Vec<&Inode> = ids.iter().map(|id| &self.model.inodes[id]).collect();
        if known.iter().any(|inode| inode.failed) {
            return true;
        }

        known.iter().any(|inode| {
            let versions = || inode.versions.iter().rev();
            versions().any(|version| **version == *bytes)
                || (bytes.iter().enumerate()).all(|(at, byte)| {
                    zeros && *byte == 0 || versions().any(|version| version.get(at) == Some(byte))
                })
        })
    }

    /// True when `held` is what the programs saw after one of their calls. A file may be at a later
    /// version already, and one may be on its way.
    fn is_a_moment(&self, held: &BTreeMap<String, Vec<u8>>) -> bool {
        self.steps.iter().any(|step| {
            // A create that failed may have made the file, and one that was removed again before it was
            // sent is never seen.
            let sure = |name: &&String| {
                let id = step.files.get(*name);
                // Nobody knows whether a replace without an answer went through.
                let known = !self.blurred.contains(*name);

                known
                    && !id.is_some_and(|id| {
                        let known = &self.model.inodes[id];
                        let unseen = !known.old && !held.contains_key(*name);

                        known.failed || (unseen && !self.model.has_name(*id))
                    })
            };
            let same = (step.files.keys().filter(sure)).eq(held.keys().filter(sure));
            let differs = step.files.iter().filter(|(name, id)| {
                let known = &self.model.inodes[id];
                let since = step.inodes[id].versions.len().max(1) - 1;

                !known.failed
                    && !self.blurred.contains(*name)
                    && held.contains_key(*name)
                    && !known.versions[since..]
                        .iter()
                        .any(|version| **version == held[*name])
            });

            same && differs.map(|(_, id)| id).collect::<BTreeSet<_>>().len() <= 1
        })
    }
}

impl Drop for Bay<'_> {
    fn drop(&mut self) {
        self.proxy.join();
        self.kill();
        self.proxy.cut();
    }
}

/// The answer of a GET on the disk, about the file at `path` when there is one.
fn ask(server: &Server, what: &str, path: &str) -> Option<Vec<u8>> {
    let url = format!("http://{}/v1/disks/main{what}", server.admin);
    let mut request = ureq::get(&url).timeout(HANGS).set(
        "Authorization",
        &format!("Bearer {}", support::ADMIN_SECRET),
    );
    if !path.is_empty() {
        request = request.query("path", path);
    }
    let mut body = Vec::new();
    let answer = match request.call() {
        Ok(answer) => answer,
        Err(ureq::Error::Status(404, _)) => return None,
        Err(ureq::Error::Status(code, answer)) => {
            println!("{what} {path}: {code} {}", answer.into_string().unwrap());
            return None;
        }
        Err(error) => {
            println!("{what} {path}: {error}");
            return None;
        }
    };
    answer.into_reader().read_to_end(&mut body).unwrap();

    Some(body)
}

/// The entries of a folder on the server that are a `kind`.
fn listed(server: &Server, path: &str, kind: &str) -> Vec<Value> {
    let path = path.trim_end_matches('/');
    let Some(listing) = ask(server, "/files", path) else {
        return Vec::new();
    };
    let mut listing: Value = serde_json::from_slice(&listing).unwrap();
    let mut entries = listing["files"].as_array_mut().unwrap().split_off(0);
    entries.retain(|entry| entry["kind"] == kind);

    entries
}

/// Runs `file-system` as a program does and returns what it printed.
fn file_system(args: &[&str], files: &[&Path]) -> std::io::Result<String> {
    let mut command = Command::new(env!("CARGO_BIN_EXE_file-system"));
    let output = command.args(args).args(files).output()?;
    match output.status.success() {
        true => Ok(String::from_utf8_lossy(&output.stdout).into_owned()),
        false => Err(std::io::Error::other(
            String::from_utf8_lossy(&output.stderr).trim().to_string(),
        )),
    }
}

/// Closes `file` and hears what the mount says to that, which `drop` keeps to itself.
fn close(file: File) -> std::io::Result<()> {
    match unsafe { libc::close(file.into_raw_fd()) } {
        0 => Ok(()),
        _ => Err(std::io::Error::last_os_error()),
    }
}

/// `fs::write` by a program that looks at what the close says.
fn write(path: &Path, bytes: &[u8]) -> std::io::Result<()> {
    let mut file = File::create(path)?;
    file.write_all(bytes)?;

    close(file)
}

/// Makes `path` free for a new file.
fn clear(path: &Path) -> std::io::Result<()> {
    match fs::remove_file(path) {
        Err(error) if error.kind() != std::io::ErrorKind::NotFound => Err(error),
        _ => Ok(()),
    }
}

/// Microseconds as the ids of notices count them.
fn now() -> u64 {
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH);

    now.unwrap().as_micros() as u64
}

fn limit(server: &Server, limits: Value) {
    let url = format!("http://{}/v1/disks/main", server.admin);
    let body = json!({ "limits": limits }).to_string();
    let request = ureq::put(&url)
        .set(
            "Authorization",
            &format!("Bearer {}", support::ADMIN_SECRET),
        )
        .set("Content-Type", "application/json");
    request.send_string(&body).unwrap();
}

/// Some limit near what the disk holds now, or none.
fn tighten(server: &Server, random: &mut Random) -> Value {
    let status: Value = serde_json::from_slice(&ask(server, "", "").unwrap()).unwrap();
    let (bytes, inodes) = (status["bytes"].as_u64(), status["inodes"].as_u64());
    let room = *random.pick(&[0, 10, 3_000, 60_000, 250_000, 1_000_000]);
    let limits = match random.below(5) {
        0 => json!({ "inodes": inodes.unwrap() + random.below(3) }),
        1 => json!({ "bytes": bytes.unwrap() / 2 }),
        _ => json!({ "bytes": bytes.unwrap() + room }),
    };
    limit(server, limits.clone());

    limits
}

/// Something for the admin API of the disk. False when it was refused.
fn admin(server: &Server, what: &str, body: Value) -> bool {
    let url = format!("http://{}/v1/disks/main{what}", server.admin);
    let request = ureq::post(&url)
        .set(
            "Authorization",
            &format!("Bearer {}", support::ADMIN_SECRET),
        )
        .set("Content-Type", "application/json");

    request.send_string(&body.to_string()).is_ok()
}

/// A mount that comes, reads a file and leaves. Its process is there before the others are cut off: a new
/// one first closes the files that this one has open on them, which waits for them.
struct Visitor {
    child: Child,
    dir: tempfile::TempDir,
}

impl Visitor {
    fn new(server: &Server) -> Visitor {
        let dir = tempfile::tempdir().unwrap();
        let at = dir.path().join("mnt");
        fs::create_dir(&at).unwrap();
        let far = file_system::proto::unix_now() + 3600;
        let child = Command::new("sh")
            .args(["-c", "read -r go && exec \"$0\" \"$@\""])
            .arg(env!("CARGO_BIN_EXE_file-system"))
            .args(["mount", "--server", &server.mounts, "--cache-dir"])
            .arg(dir.path().join("cache"))
            .arg(&at)
            .env("FILE_SYSTEM_TOKEN", server.token_for("visitor", far))
            .stdin(Stdio::piped())
            .stderr(File::create(dir.path().join("log")).unwrap())
            .spawn()
            .unwrap();

        Visitor {
            child: child,
            dir: dir,
        }
    }

    fn visit(mut self) {
        let said = || fs::read_to_string(self.dir.path().join("log")).unwrap();
        self.child.stdin.take().unwrap().write_all(b"go\n").unwrap();
        let deadline = Instant::now() + HANGS;
        while !said().contains("file-system: mounted") {
            assert!(Instant::now() < deadline, "no visit\n{}", said());
            std::thread::sleep(Duration::from_millis(3));
        }
        assert_eq!(
            fs::read(self.dir.path().join("mnt/foreign")).unwrap(),
            OTHER
        );
        unsafe { libc::kill(self.child.id() as i32, libc::SIGINT) };
        assert!(self.child.wait().unwrap().success(), "{}", said());
    }
}

/// True once the store has everything that the server took. False when that takes too long.
fn uploaded(server: &Server) -> bool {
    let deadline = Instant::now() + Duration::from_secs(5);
    while Instant::now() < deadline {
        let status: Value = serde_json::from_slice(&ask(server, "", "").unwrap()).unwrap();
        if status["in_store"] == true {
            return true;
        }
        std::thread::sleep(Duration::from_millis(20));
    }

    false
}

/// Has every mount make these steps.
fn steps(bays: &mut [Bay], kinds: &[u64], random: &mut Random, tag: &mut u64) {
    for bay in bays {
        for kind in kinds {
            *tag += 1;
            bay.forced = Some(*kind);
            bay.step(random, *tag);
        }
    }
}

/// What the sequences came through. After the calls, in how many rounds.
#[derive(Clone, Copy, Debug, Default)]
struct Count {
    /// As `Bay::calls`.
    calls: [(u64, u64); 2],
    /// The server lost power.
    dark: u64,
    /// And started once more, with files of others in between, before a mount heard of it.
    missed: u64,
    /// Meanwhile a server with another data dir had the disk, and the first came back.
    machines: u64,
    restored: u64,
    /// The disk was restored after the server had lost power, or before the mounts were killed.
    restored_and: u64,
    /// While the mounts were cut off another one came, read and left.
    visited: u64,
    /// The disk was restored while a mount sorted out what had been refused.
    mending: u64,
    /// As `Bay::late`.
    late: u64,
}

/// Runs one sequence.
fn sequence(seed: u64) -> Result<Count, String> {
    // `fate` and `later` came later: with them apart the seeds from before go on meaning the same calls.
    let (mut random, mut fate) = (Random(seed), Random(!seed));
    let mut later = Random(seed.rotate_left(32));
    let mut latest = Random(seed.rotate_left(16));
    let mut count = Count::default();
    let few = !KNOWN.contains(&seed) && Random(!seed.rotate_left(16)).one_in(2);
    let server = Server::start_with(false, few.then_some("few-entries"));
    server.may_crash(4 * ROUNDS);
    let mounts = 1 + random.below(2) as usize;
    let mut bays: Vec<Bay> = (0..mounts)
        .map(|number| Bay::new(&server, number, random.one_in(4)))
        .collect();
    for bay in &mut bays {
        bay.slow = later.below(3) > 0;
        bay.few = few;
    }
    let proxies: Vec<Proxy> = bays.iter().map(|bay| bay.proxy.clone()).collect();
    for bay in &mut bays {
        bay.proxies = proxies.clone();
    }
    assert!(server.put("/both/of-nobody", b""));
    bays.iter_mut().for_each(Bay::start);
    let mut tag = seed << 8;
    // Files of nobody here, for a handle that forgot whose it is.
    let mut others = vec!["/foreign".to_string()];
    // And some that a server made which then lost the disk: there or not.
    let mut theirs: Vec<String> = Vec::new();
    assert!(server.put(&others[0], OTHER));
    for round in 0..ROUNDS {
        limit(&server, json!({}));
        for bay in &mut bays {
            bay.hears_of_the_limit();
            bay.begin();
        }
        std::thread::sleep(Duration::from_millis(1_100 * random.below(2)));
        let (away, limited) = (random.below(3) > 0, random.below(3) > 0);
        let calls = 4 + random.below(22);
        let filled = random.below(calls);
        let crash = random.one_in(3).then(|| random.below(calls + 1));
        // Some calls after `crash` the server's machine loses what came since, unless a program asked
        // to have something on its disk meanwhile.
        let mut power =
            (crash.is_some_and(|at| at < calls) && fate.one_in(2)).then(|| fate.below(5));
        let mut restore =
            (limited && crash.is_none() && later.one_in(3)).then(|| later.below(calls));
        // After the power is lost, which would take back a restore that was confirmed.
        if let (Some(at), Some(after)) = (crash, power)
            && at + after + 1 < calls
            && latest.one_in(2)
        {
            restore = Some(at + after + 1 + latest.below(calls - at - after - 1));
        }
        let visited = away && crash.is_none() && restore.is_none() && latest.one_in(4);
        let mut visitor = visited.then(|| Visitor::new(&server));
        let mut machine = latest.one_in(2);
        let began = format!("round-{round}");
        if restore.is_some() {
            assert!(admin(&server, "/snapshots", json!({ "name": began })));
        }
        let known = others.len();
        let mut before: Vec<usize> = Vec::new();
        let mut went_back = false;
        for bay in &mut bays {
            bay.limited = limited;
            bay.away = away || crash.is_some();
            bay.trouble |= away || limited || crash.is_some();
            bay.restored = false;
            bay.behind = false;
        }
        for call in 0..calls {
            if away && call == 1 {
                for bay in &mut bays {
                    bay.log.push("the server goes away".to_string());
                    bay.proxy.cut();
                }
            }
            if call == calls / 2
                && let Some(visitor) = visitor.take()
            {
                for bay in &mut bays {
                    bay.log.push("another mount comes and goes".to_string());
                }
                visitor.visit();
                count.visited += 1;
            }
            if limited && call == filled {
                let limits = tighten(&server, &mut random);
                for bay in &mut bays {
                    bay.log.push(format!("limits {limits}"));
                }
            }
            if crash == Some(call) {
                let gone = Duration::from_millis(random.below(200));
                match power {
                    Some(_) => {
                        machine &= uploaded(&server);
                        server.copy_folders();
                        before = bays.iter().map(|bay| bay.log.len()).collect();
                    }
                    None => {
                        for bay in &mut bays {
                            bay.log.push("the server is killed".to_string());
                        }
                        server.crash(gone);
                    }
                }
            }
            if let Some(at) = crash
                && power.is_some_and(|after| call == (at + after).min(calls - 1))
            {
                power = None;
                let durable =
                    |line: &String| line.starts_with("sync") || line.starts_with("replace");
                let asked = bays.iter().zip(&before);
                let asked = asked
                    .into_iter()
                    .any(|(bay, at)| bay.log[*at..].iter().any(durable));
                went_back = !asked;
                count.dark += u64::from(went_back);
                for bay in &mut bays {
                    bay.behind = went_back;
                    let what = if asked { "is killed" } else { "loses power" };
                    bay.log.push(format!("the server {what}"));
                }
                let misses = went_back && later.one_in(2);
                let machine = machine && misses;
                // Some mounts are there for the other machine, and hear what that one confirms.
                let hears = machine && latest.one_in(2);
                if misses {
                    steps(
                        &mut bays,
                        &[WRITES, OPENS, WRITES, OPENS],
                        &mut later,
                        &mut tag,
                    );
                    std::thread::sleep(Duration::from_millis(1_200 * later.below(2)));
                    if !hears {
                        bays.iter().for_each(|bay| bay.proxy.cut());
                    }
                }
                match asked {
                    true => server.crash(Duration::ZERO),
                    false if machine => server.change_machine(),
                    false => server.lose_power(),
                }
                if misses {
                    // More than the mounts had made: the disk stands past where they knew it.
                    let made = 5 + later.below(20);
                    for file in 0..if hears { 1 } else { made } {
                        let other = format!("/both/of-others-{round}-{file}");
                        let made = server.put(&other, OTHER);
                        match machine {
                            true => theirs.push(other),
                            false if made => others.push(other),
                            false => {}
                        }
                    }
                    if hears {
                        steps(&mut bays, &[WRITES, WRITES], &mut latest, &mut tag);
                        std::thread::sleep(Duration::from_millis(latest.below(1_500)));
                        steps(&mut bays, &[WRITES, WRITES], &mut latest, &mut tag);
                    }
                    let what = if machine {
                        "the first server"
                    } else {
                        "the server"
                    };
                    for bay in &mut bays {
                        bay.log
                            .push(format!("others make files, and {what} starts again"));
                    }
                    match machine {
                        true => server.change_machine(),
                        false => server.crash(Duration::ZERO),
                    }
                    count.missed += 1;
                    count.machines += u64::from(machine);
                    steps(
                        &mut bays,
                        &[WRITES_HANDLE, WRITES_HANDLE],
                        &mut later,
                        &mut tag,
                    );
                }
            }
            tag += 1;
            let which = random.below(mounts as u64) as usize;
            if restore == Some(call) {
                // Some mounts are not there to hear what is refused, and hear of the restore first.
                if later.below(3) > 0 {
                    for bay in &mut bays {
                        bay.log.push("the server is back".to_string());
                        bay.proxy.join();
                    }
                }
                for bay in &mut bays {
                    bay.restored = true;
                    bay.log
                        .push("the disk is over its limit, then restored".to_string());
                }
                // What others made this round goes with it.
                theirs.extend(others.drain(known..));
                count.restored += 1;
                count.restored_and += u64::from(went_back);
                limit(&server, json!({ "bytes": 1 }));
                // Meanwhile the mounts write, and sort out what was refused.
                let wait = Duration::from_millis(later.below(900));
                let done = std::thread::scope(|scope| {
                    let restore = scope.spawn(|| {
                        std::thread::sleep(wait);

                        admin(&server, &format!("/snapshots/{began}/restore"), json!({}))
                    });
                    steps(&mut bays, &[WRITES, WRITES], &mut later, &mut tag);

                    restore.join().unwrap()
                });
                assert!(done, "{}", bays[which].story());
            }
            bays[which].step(&mut random, tag);
            if random.one_in(6) {
                std::thread::sleep(Duration::from_millis(random.below(400)));
            }
        }
        // Nobody would be left to say what a server without power lost, or whether the mount goes on.
        let mut killed = random.one_in(2) && !went_back;
        if killed && restore.is_some() {
            killed = latest.one_in(2);
            count.restored_and += u64::from(killed);
        }
        for bay in &mut bays {
            bay.log.push("the server is back".to_string());
            bay.proxy.join();
        }
        if killed || crash == Some(calls) {
            std::thread::sleep(Duration::from_micros(random.below(60_000)));
        }
        if crash == Some(calls) {
            for bay in &mut bays {
                bay.log.push("the server is killed".to_string());
            }
            server.crash(Duration::from_millis(random.below(200)));
        }
        for bay in &mut bays {
            if killed {
                // What only the kernel holds goes with the mount, and nobody can say so.
                let open: Vec<Id> = bay.handles.iter().map(|(_, id)| *id).collect();
                for id in open.iter().filter(|_| bay.writeback) {
                    bay.model.inodes.get_mut(id).unwrap().fail();
                }
                bay.log.push("killed".to_string());
                bay.kill();
            } else {
                bay.close_handles();
                let folder = bay.at("");
                let end = bay.call("the last sync".to_string(), move || {
                    File::open(folder)?.sync_all()
                });
                // It hears of what was lost, and of nothing else.
                let replaced = bay.replaced_by_restore().is_some_and(|count| count > 0);
                if let (Err(error), true) = (end, bay.notices().is_empty() && !replaced) {
                    bay.wrong
                        .push(format!("the last sync failed for no reason: {error}"));
                }
            }
        }
        std::thread::sleep(Duration::from_millis(60));
        let sure = others.iter().map(|other| (other, true));
        for (other, sure) in sure.chain(theirs.iter().map(|other| (other, false))) {
            let held = ask(&server, "/file", other);
            if held.as_deref() != Some(OTHER) && (sure || held.is_some()) {
                return Err(format!(
                    "seed {seed}: another file was written, {other}: {held:?}\n{}",
                    bays.iter().map(Bay::story).collect::<Vec<_>>().join("\n")
                ));
            }
        }
        for bay in &bays {
            // Who changes nothing takes nobody's place.
            let gone = bay
                .notices()
                .iter()
                .any(|(_, text)| text.contains("another writer"));
            if visited && mounts == 1 && gone {
                let story = bay.story();
                return Err(format!(
                    "seed {seed}, round {round}: cut off for a visit\n{story}"
                ));
            }
            bay.check(killed, limited)
                .map_err(|wrong| format!("seed {seed}, round {round}: {wrong}"))?;
        }
        limit(&server, json!({}));
        for bay in &mut bays {
            // One that lost its place only reads from then on.
            let cut_off = |(_, text): &(u64, String)| text.contains("was cut off");
            let ended = !killed && bay.notices().iter().any(cut_off);
            if ended {
                bay.log.push("mounted anew".to_string());
                bay.kill();
            }
            // One that lost something else goes on with files that miss bytes, and the next sync of
            // each says so, in whichever round that is.
            bay.lossy = !killed && !ended && (bay.lossy || !bay.notices().is_empty());
            bay.trouble = bay.lossy;
            if killed || ended {
                bay.start();
                continue;
            }
            if bay.restored {
                bay.goes_on()
                    .map_err(|wrong| format!("seed {seed}, round {round}: {wrong}"))?;
            }
            // The kernel hears a moment later what it showed for nothing.
            let deadline = Instant::now() + Duration::from_secs(5);
            loop {
                let held = bay.inodes_on_server();
                let wrong = held.iter().find_map(|(name, (.., time, held))| {
                    let shown = fs::read(bay.at(name)).unwrap_or_default();
                    let at = fs::metadata(bay.at(name));
                    let at = at.map_or(0, |at| at.mtime() * 1_000_000_000 + at.mtime_nsec());

                    (shown != *held || at != *time).then_some((
                        name,
                        (shown.len(), at),
                        (held.len(), *time),
                    ))
                });
                let Some((name, shown, held)) = wrong else {
                    break;
                };
                if Instant::now() > deadline {
                    return Err(format!(
                        "seed {seed}, round {round}: the mount shows {name} with {shown:?} bytes and time, the server {held:?}\n{}",
                        bay.story()
                    ));
                }
                std::thread::sleep(Duration::from_millis(50));
            }
        }
    }

    for bay in &bays {
        for (all, calls) in count.calls.iter_mut().zip(bay.calls) {
            *all = (all.0 + calls.0, all.1 + calls.1);
        }
        let log = fs::read_to_string(bay.dir.path().join("log")).unwrap();
        let mended = |line: &&str| line.contains("the disk was restored") && line.contains(MENDING);
        count.late += bay.late;
        count.mending += log.lines().filter(mended).count() as u64;
    }

    Ok(count)
}

fn number(name: &str) -> Option<u64> {
    std::env::var(name).ok().map(|value| value.parse().unwrap())
}

/// Runs `sequences` on several threads and says which failed.
fn run(seeds: Vec<u64>) {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let next = AtomicU64::new(0);
    let failed = Mutex::new(Vec::new());
    let counts = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for _ in 0..number("FILE_SYSTEM_WORKERS").unwrap_or(WORKERS) {
            scope.spawn(|| {
                loop {
                    let index = next.fetch_add(1, Ordering::SeqCst) as usize;
                    let Some(seed) = seeds.get(index) else {
                        return;
                    };
                    let ran = std::panic::catch_unwind(|| sequence(*seed));
                    let wrong = match ran {
                        Ok(Ok(count)) => {
                            counts.lock().unwrap().push(count);
                            continue;
                        }
                        Ok(Err(wrong)) => wrong,
                        Err(panic) => {
                            let said = panic.downcast_ref::<String>().cloned();
                            format!("seed {seed}: {}", said.unwrap_or_default())
                        }
                    };
                    println!("FAILED {wrong}\n");
                    failed.lock().unwrap().push(*seed);
                }
            });
        }
    });
    let failed = failed.into_inner().unwrap();
    let counts: Vec<Count> = counts.into_inner().unwrap();
    let calls = [0, 1].map(|which| {
        let calls = counts.iter().map(|count| count.calls[which]);

        calls.fold((0, 0), |all, calls| (all.0 + calls.0, all.1 + calls.1))
    });
    for ((made, through), which) in calls
        .iter()
        .zip(["where nothing speaks against it", "in all"])
    {
        println!("{through} of {made} calls went through, {which}");
    }
    let say = |what: &str, of: fn(&Count) -> u64| {
        let rounds: u64 = counts.iter().map(of).sum();
        let sequences = counts.iter().filter(|count| of(count) > 0).count();
        println!("{what} in {rounds} rounds of {sequences} sequences");
    };
    say("the server lost power", |count| count.dark);
    say("mounts missed a whole run of it", |count| count.missed);
    say(
        "of those, another machine had the disk meanwhile",
        |count| count.machines,
    );
    say("another mount came and went", |count| count.visited);
    say("the disk was restored", |count| count.restored);
    say(
        "of those, after a power loss or with the mounts killed",
        |count| count.restored_and,
    );
    say(
        "and that came while a mount sorted out its queue",
        |count| count.mending,
    );
    let late: u64 = counts.iter().map(|count| count.late).sum();
    println!("{late} replaces came after another writer");
    assert!(
        failed.is_empty(),
        "{} of {} sequences: {failed:?}",
        failed.len(),
        seeds.len()
    );
    for ((made, through), floor) in calls.iter().zip(FLOORS) {
        assert!(
            through * 100 >= made * floor,
            "{through} of {made} calls went through"
        );
    }
}

#[test]
fn whatever_was_answered_is_saved_or_named() {
    if let Some(seed) = number("FILE_SYSTEM_SEED") {
        return run(vec![seed]);
    }
    let first = number("FILE_SYSTEM_FIRST").unwrap_or(1);
    let count = number("FILE_SYSTEM_SEQUENCES").unwrap_or(SEQUENCES);
    let known = KNOWN.into_iter().chain(KNOWN_SINCE);
    run(known.chain(first..first + count).collect());
}
