//! `file-system session`: every state a sandbox's mount can be in times every command, against the
//! real server through a proxy that can be cut, and the races between commands. The table in
//! `every_state_times_every_command` is the one in docs/session.md.
//! Needs /dev/fuse, curl, and fusermount3 when not run as root.

mod support;

use serde_json::Value;
use std::collections::BTreeMap;
use std::fs;
use std::net::{Shutdown, TcpListener, TcpStream};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};
use support::Server;

const DONE: i32 = 0;
const LOST: i32 = 3;
const IN_USE: i32 = 4;
const RETRY: i32 = 5;
const NEEDS_ROOT: i32 = 6;
const FAILED: i32 = 7;
fn far() -> u64 {
    file_system::proto::unix_now() + 3600
}

/// Forwards TCP to the server until it is cut, and again once it is joined.
struct Proxy {
    address: String,
    cut: Arc<AtomicBool>,
    streams: Arc<Mutex<Vec<TcpStream>>>,
}

/// One sandbox: a mount point in a directory of its own.
struct Sandbox<'a> {
    dir: tempfile::TempDir,
    proxy: Proxy,
    server: &'a Server,
    user: Option<Child>,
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
                let server = TcpStream::connect(&upstream).unwrap();
                for (from, to) in [(&client, &server), (&server, &client)] {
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

impl Drop for Proxy {
    /// A test that makes many would run out of open files.
    fn drop(&mut self) {
        self.cut();
    }
}

impl<'a> Sandbox<'a> {
    fn new(server: &'a Server) -> Sandbox<'a> {
        Sandbox {
            dir: tempfile::tempdir().unwrap(),
            proxy: Proxy::start(server.mounts.clone()),
            server: server,
            user: None,
        }
    }

    fn point(&self) -> PathBuf {
        self.dir.path().join("work space")
    }

    fn folder(&self) -> PathBuf {
        self.dir.path().join(".work space.file-system")
    }

    /// Runs a session command on the mount point: its exit code and its JSON.
    fn run(&self, command: &str, extra: &[&str]) -> (i32, Value) {
        self.run_as(command, "one", extra)
    }

    fn run_as(&self, command: &str, sub: &str, extra: &[&str]) -> (i32, Value) {
        let output = self.command(command, sub, extra).output().unwrap();
        let printed = String::from_utf8_lossy(&output.stdout);

        (
            output.status.code().unwrap(),
            serde_json::from_str(&printed).unwrap_or_else(|_| panic!("{output:?}")),
        )
    }

    fn command(&self, command: &str, sub: &str, extra: &[&str]) -> Command {
        let mut run = Command::new(env!("CARGO_BIN_EXE_file-system"));
        run.args(["session", command, "--json", "--timeout", "2.5"]);
        if command == "up" {
            run.args(["--server", &self.proxy.address]);
            run.env("FILE_SYSTEM_TOKEN", self.server.token_for(sub, far()));
        }
        run.args(extra).arg(self.point());

        run
    }

    fn up(&self) {
        let (code, answer) = self.run("up", &["--timeout", "20"]);
        assert_eq!(code, DONE, "{answer}");
        assert_eq!(answer["state"], "up");
        // Listed, the root takes new files while the server is away.
        assert!(fs::read_dir(self.point()).unwrap().count() < 1000);
    }

    /// The mount process: the one that holds the lock on `alive`, which nothing but a test asks.
    fn pid(&self) -> i32 {
        let folder = self.folder();
        let found = fs::read_dir("/proc").unwrap().flatten().find_map(|entry| {
            let pid = entry.file_name().to_str()?.parse::<i32>().ok()?;
            let line = fs::read(entry.path().join("cmdline")).ok()?;
            let line = String::from_utf8_lossy(&line).into_owned();
            let ours = line.contains("\0mount\0") && line.contains(folder.to_str()?);

            ours.then_some(pid)
        });

        found.unwrap_or(0)
    }

    fn signal(&self, signal: i32) {
        let pid = self.pid();
        assert!(pid > 0, "no mount runs");
        unsafe { libc::kill(pid, signal) };
    }

    fn kill(&self) {
        let pid = self.pid();
        self.signal(libc::SIGKILL);
        // Its command line goes before its files do, and with them the lock that says it lives.
        wait("the mount to die", || {
            let stat = fs::read_to_string(format!("/proc/{pid}/stat")).unwrap_or_default();
            let state = stat
                .rsplit(") ")
                .next()
                .and_then(|rest| rest.chars().next());

            state.is_none_or(|state| ['Z', 'X'].contains(&state))
        });
    }

    fn unmount_lazily(&self) {
        assert!(detach(&self.point()));
    }

    fn on_server(&self, name: &str) -> bool {
        self.server.read(&format!("/{name}")).is_some()
    }

    fn mark(&self) -> bool {
        fs::read(self.folder().join("mark")).unwrap() == b"1"
    }
}

impl Drop for Sandbox<'_> {
    fn drop(&mut self) {
        if let Some(mut user) = self.user.take() {
            let _ = (user.kill(), user.wait());
        }
        if self.folder().exists() && self.pid() > 0 {
            self.signal(libc::SIGKILL);
        }
        detach(&self.point());
    }
}

/// Also where there is no fusermount3, as root.
fn detach(point: &Path) -> bool {
    [["fusermount3", "-uz"], ["umount", "-l"]]
        .iter()
        .any(|[program, flag]| {
            let run = Command::new(program)
                .arg(flag)
                .arg(point)
                .stderr(Stdio::null())
                .status();

            run.is_ok_and(|status| status.success())
        })
}

fn wait(what: &str, done: impl Fn() -> bool) {
    let deadline = Instant::now() + Duration::from_secs(15);
    while !done() {
        assert!(Instant::now() < deadline, "waited in vain for {what}");
        std::thread::sleep(Duration::from_millis(5));
    }
}

/// Where a command moved what lay in the bare mount point.
fn set_aside(sandbox: &Sandbox) -> PathBuf {
    let entries = fs::read_dir(sandbox.dir.path()).unwrap().flatten();
    let mut aside = entries.filter(|entry| {
        let name = entry.file_name().to_string_lossy().into_owned();
        name.starts_with("work space.aside-")
    });

    aside.next().expect("nothing was moved aside").path()
}

fn no_fuse() -> bool {
    !Path::new("/dev/fuse").exists()
}

/// Brings a sandbox into `state`, with the file `name` written last. A state that ends in
/// `unsent` holds that file back from the server, every other one has it saved.
fn bring<'a>(state: &str, server: &'a Server, name: &str) -> Sandbox<'a> {
    let mut sandbox = Sandbox::new(server);
    if state == "never mounted" {
        return sandbox;
    }
    sandbox.up();
    let file = sandbox.point().join(name);
    let (how, held) = match state.strip_suffix(", unsent") {
        Some(how) => (how, true),
        None => (state, false),
    };
    if held {
        sandbox.proxy.cut();
    }
    fs::write(&file, name).unwrap();
    if !held && how != "just wrote" {
        assert_eq!(sandbox.run("flush", &["--timeout", "20"]).0, DONE);
        assert!(!sandbox.mark(), "a flush leaves no mark");
    }
    match how {
        "cut off" => {
            sandbox.proxy.cut();
            // Long enough for the mount to have asked the server something meanwhile.
            if !held {
                std::thread::sleep(Duration::from_millis(1_500));
            }
        }
        "killed" => sandbox.kill(),
        "restarted" => {
            sandbox.kill();
            sandbox.unmount_lazily();
        }
        "frozen" => sandbox.signal(libc::SIGSTOP),
        "busy" => {
            let mut user = Command::new("sleep");
            user.arg("600").current_dir(sandbox.point());
            sandbox.user = Some(user.spawn().unwrap());
        }
        "unmounted by hand" => sandbox.unmount_lazily(),
        "revoked" => {
            let revoke = serde_json::json!({ "sub": "one" });
            let path = "/v1/disks/main/revoke";
            assert!(server.post_json(path, &revoke).is_some());
            sandbox.proxy.join();
        }
        "in the trash" => {
            assert!(server.api("DELETE", "/v1/disks/main", None).is_some());
            sandbox.proxy.join();
            wait("the mount to hear it", || {
                let error = sandbox.run("status", &[]).1["error"].to_string();
                error.contains("the workspace was deleted")
            });
        }
        "full" => {
            let limits = serde_json::json!({ "limits": { "bytes": 0 } });
            assert!(server.send_json("PUT", "/v1/disks/main", &limits).is_some());
            sandbox.proxy.join();
            wait("the mount to hear it", || {
                sandbox.run("status", &[]).1["lost"] == true
            });
        }
        "disk purged" => {
            wait("the purge", || {
                let purge = "/v1/disks/main?purge=1";
                server.api("DELETE", purge, None).is_some()
            });
            sandbox.proxy.join();
            wait("the mount to hear it", || {
                sandbox.run("status", &[]).1["state"] == "lost"
            });
        }
        "disk made again" => {
            sandbox.proxy.cut();
            make_again(server);
            sandbox.proxy.join();
            wait("the mount to end", || {
                sandbox.run("status", &[]).1["state"] == "dead"
            });
        }
        "lost its place" => {
            sandbox.signal(libc::SIGSTOP);
            sandbox.proxy.join();
            let clients = server.api("GET", "/v1/disks/main/clients", None).unwrap();
            let clients: Value = serde_json::from_slice(&clients).unwrap();
            for client in clients["clients"].as_array().unwrap() {
                let release = serde_json::json!({ "client": client["client"] });
                server.post_json("/v1/disks/main/leases/release", &release);
            }
            // Another writer moves the disk on, so the mount cannot come back as it was.
            assert!(server.put("/other.txt", b"by another writer"));
            sandbox.signal(libc::SIGCONT);
        }
        _ => {}
    }

    sandbox
}

/// The table. Exit code and state for `status`, `flush`, `up` and `down`, each on a mount
/// brought into the state anew. `notice` is whether a loss is told.
#[test]
fn every_state_times_every_command() {
    if no_fuse() {
        return;
    }
    let commands = ["status", "flush", "up", "down", "discard"];
    type Cell = (i32, &'static str);
    let table: [(&str, [Cell; 5], bool); 21] = [
        (
            "never mounted",
            [
                (DONE, "down"),
                (FAILED, "down"),
                (DONE, "up"),
                (DONE, "down"),
                (DONE, "down"),
            ],
            false,
        ),
        (
            "idle",
            [
                (DONE, "up"),
                (DONE, "up"),
                (DONE, "up"),
                (DONE, "down"),
                (DONE, "down"),
            ],
            false,
        ),
        (
            "just wrote",
            [
                (DONE, "up"),
                (DONE, "up"),
                (DONE, "up"),
                (DONE, "down"),
                (DONE, "down"),
            ],
            false,
        ),
        (
            "busy",
            [
                (DONE, "up"),
                (DONE, "up"),
                (DONE, "up"),
                (IN_USE, "up"),
                (DONE, "down"),
            ],
            false,
        ),
        (
            "cut off",
            [
                (RETRY, "cut off"),
                (DONE, "up"),
                (RETRY, "cut off"),
                (DONE, "down"),
                (DONE, "down"),
            ],
            false,
        ),
        (
            "cut off, unsent",
            [
                (RETRY, "cut off"),
                (RETRY, "silent"),
                (RETRY, "cut off"),
                (RETRY, "silent"),
                (LOST, "down"),
            ],
            false,
        ),
        (
            "lost its place, unsent",
            [
                (LOST, "lost"),
                (LOST, "dead"),
                (DONE, "up"),
                (LOST, "down"),
                (LOST, "down"),
            ],
            true,
        ),
        (
            "revoked, unsent",
            [
                (LOST, "lost"),
                (LOST, "dead"),
                (DONE, "up"),
                (LOST, "down"),
                (LOST, "down"),
            ],
            true,
        ),
        (
            "disk purged, unsent",
            [
                (LOST, "lost"),
                (LOST, "dead"),
                (DONE, "up"),
                (LOST, "down"),
                (LOST, "down"),
            ],
            true,
        ),
        (
            "in the trash, unsent",
            [
                (RETRY, "cut off"),
                (RETRY, "cut off"),
                (RETRY, "cut off"),
                (RETRY, "cut off"),
                (LOST, "down"),
            ],
            false,
        ),
        (
            "full, unsent",
            [
                (LOST, "up"),
                (LOST, "up"),
                (DONE, "up"),
                (LOST, "down"),
                (LOST, "down"),
            ],
            true,
        ),
        (
            "disk made again",
            [
                (DONE, "dead"),
                (DONE, "dead"),
                (DONE, "up"),
                (DONE, "down"),
                (DONE, "down"),
            ],
            false,
        ),
        (
            "disk made again, unsent",
            [
                (LOST, "dead"),
                (LOST, "dead"),
                (DONE, "up"),
                (LOST, "down"),
                (LOST, "down"),
            ],
            true,
        ),
        (
            "killed",
            [
                (DONE, "dead"),
                (DONE, "dead"),
                (DONE, "up"),
                (DONE, "down"),
                (DONE, "down"),
            ],
            false,
        ),
        (
            "killed, unsent",
            [
                (LOST, "dead"),
                (LOST, "dead"),
                (DONE, "up"),
                (LOST, "down"),
                (LOST, "down"),
            ],
            true,
        ),
        (
            "restarted",
            [
                (DONE, "down"),
                (DONE, "down"),
                (DONE, "up"),
                (DONE, "down"),
                (DONE, "down"),
            ],
            false,
        ),
        (
            "restarted, unsent",
            [
                (LOST, "down"),
                (LOST, "down"),
                (DONE, "up"),
                (LOST, "down"),
                (LOST, "down"),
            ],
            true,
        ),
        (
            "frozen",
            [
                (RETRY, "silent"),
                (RETRY, "silent"),
                (RETRY, "silent"),
                (RETRY, "silent"),
                (LOST, "down"),
            ],
            false,
        ),
        (
            "frozen, unsent",
            [
                (RETRY, "silent"),
                (RETRY, "silent"),
                (RETRY, "silent"),
                (RETRY, "silent"),
                (LOST, "down"),
            ],
            false,
        ),
        (
            "unmounted by hand",
            [
                (DONE, "down"),
                (DONE, "down"),
                (DONE, "up"),
                (DONE, "down"),
                (DONE, "down"),
            ],
            false,
        ),
        (
            "unmounted by hand, unsent",
            [
                (RETRY, "sending"),
                (RETRY, "sending"),
                (RETRY, "sending"),
                (RETRY, "sending"),
                (LOST, "down"),
            ],
            false,
        ),
    ];
    let mut wrong = Vec::new();
    for (row, (state, cells, notice)) in table.into_iter().enumerate() {
        for (command, (code, after)) in commands.into_iter().zip(cells) {
            let server = Server::start(false);
            let name = format!("{row}-{command}.txt");
            let sandbox = bring(state, &server, &name);
            if state == "unmounted by hand" {
                // Its lock is let go a moment after its command line is gone from /proc.
                wait("the mount to end", || {
                    sandbox.run("status", &[]).1["state"] != "sending"
                });
            }
            let dead = state.starts_with("killed") || state.starts_with("restarted");
            // The server gives a killed writer 5 s to come back before the next one gets in.
            let patience = match dead && command == "up" {
                true => "20",
                false => "2.5",
            };
            if dead {
                sandbox.proxy.join();
            }
            if state.starts_with("disk purged") && command == "up" {
                let make = "/v1/disks/main?mode=511";
                assert!(server.api("PUT", make, None).is_some());
            }
            let began = Instant::now();
            let (got, answer) = match command {
                "discard" => sandbox.run("down", &["--discard", "--timeout", "4"]),
                // The session that was ended is not the one that comes next.
                "up" if state.starts_with("revoked") => {
                    sandbox.run_as("up", "next", &["--timeout", "20"])
                }
                _ => sandbox.run(command, &["--timeout", patience]),
            };
            let took = began.elapsed().as_millis();
            println!(
                "{state} | {command} | {got} {} | {took} ms",
                answer["state"]
            );
            let told = !answer["notice"].is_null();
            // The mark left by a write that is on its way says so; nobody is told it is saved.
            let honest =
                !(answer["saved"] == true && (sandbox.folder().exists() && sandbox.mark()));
            if (got, answer["state"].as_str()) != (code, Some(after))
                || (told != (notice || (command == "discard" && code == LOST))
                    && answer["state"] != "lost")
                || !honest
            {
                wrong.push(format!("{state} | {command}: {got} {answer}"));
            }
            let gone = state == "never mounted" || state.starts_with("disk made again");
            let there = gone || sandbox.on_server(&name);
            let kept = ["idle", "just wrote", "busy", "full, unsent"].contains(&state);
            if answer["fresh"] != (command == "up" && got == DONE && !kept) {
                wrong.push(format!("{state} | {command}: fresh is wrong in {answer}"));
            }
            let claimed =
                answer["saved"] == true || ["flush", "down", "discard"].contains(&command);
            if got == DONE && claimed && !there && !told {
                wrong.push(format!(
                    "{state} | {command}: said nothing of {name}, which is gone"
                ));
            }
            // What a command could not save it left alone: it is saved once that is possible.
            if got == RETRY {
                sandbox.proxy.join();
                if state.starts_with("in the trash") {
                    let undelete = "/v1/disks/main/undelete";
                    assert!(server.api("POST", undelete, None).is_some());
                    // The delete refuses every token until now.
                    std::thread::sleep(Duration::from_millis(1100));
                    sandbox.run("up", &["--timeout", "20"]);
                }
                if state.starts_with("frozen") {
                    sandbox.signal(libc::SIGCONT);
                }
                let (code, answer) = sandbox.run("down", &["--timeout", "20"]);
                if code != DONE || answer["saved"] != true || !sandbox.on_server(&name) {
                    wrong.push(format!("{state} | {command}, then down: {code} {answer}"));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "\n{}", wrong.join("\n"));
}

/// A script whose variable is empty gets no yes: what it writes next would stay on this machine. No
/// command takes a path without a name, such as `.`, for a folder where nothing is mounted.
#[test]
fn a_path_that_names_no_mount_point_is_refused() {
    let dir = tempfile::tempdir().unwrap();
    let run = |args: &[&str]| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_file-system"));
        let command = command.args(args).current_dir(dir.path());
        let output = command.env("FILE_SYSTEM_TOKEN", "none").output().unwrap();
        let said = String::from_utf8_lossy(&output.stderr).into_owned();

        (output.status.code().unwrap(), said)
    };
    for path in ["", ".", "..", "/", "a/.."] {
        for args in [
            &["session", "up", "--server", "127.0.0.1:9", "--tls", path][..],
            &["session", "flush", path],
            &["session", "status", path],
            &["session", "down", "--clear", path],
        ] {
            let (code, said) = run(args);
            let named = said.contains(&format!("{path:?} is no mount point"));
            assert!(code == FAILED && named, "{args:?}: {code} {said}");
        }
    }
    let (code, said) = run(&["session", "status", "--all", ""]);
    assert!(code == FAILED && said.contains("is no"), "{code} {said}");
    for args in [
        &["mount", "--server", "127.0.0.1:9", ""][..],
        &["session", "exec", "", "--", "true"],
        &["status", ""],
    ] {
        let (code, said) = run(args);
        assert!(code != DONE && !said.is_empty(), "{args:?}: {code}");
    }
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
}

/// A mount of another sandbox (a copied disk or a fork) is replaced once it saved what it held,
/// and left alone while it cannot.
#[test]
fn a_mount_of_another_session_saves_first() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let sandbox = Sandbox::new(&server);
    sandbox.up();
    let first = sandbox.pid();
    sandbox.proxy.cut();
    fs::write(sandbox.point().join("held.txt"), "held").unwrap();
    let (code, answer) = sandbox.run_as("up", "two", &[]);
    assert_eq!((code, sandbox.pid()), (RETRY, first), "{answer}");
    sandbox.proxy.join();
    let (code, answer) = sandbox.run_as("up", "two", &["--timeout", "20"]);
    assert_eq!((code, &answer["notice"]), (DONE, &Value::Null), "{answer}");
    assert_ne!(sandbox.pid(), first);
    assert_eq!(fs::read(sandbox.point().join("held.txt")).unwrap(), b"held");
    // Connected, with changes not sent yet at every replacement.
    for round in 0..5 {
        let name = format!("fresh-{round}.txt");
        fs::write(sandbox.point().join(&name), "x").unwrap();
        let sub = if round % 2 == 0 { "three" } else { "two" };
        let (code, answer) = sandbox.run_as("up", sub, &["--timeout", "20"]);
        assert_eq!((code, &answer["notice"]), (DONE, &Value::Null), "{answer}");
        assert!(sandbox.on_server(&name), "{name} is gone");
    }
}

/// What the server may take back is waited for: a disk in the trash, all tokens so far revoked,
/// an expired token. Each time the mount saves once it may.
#[test]
fn what_may_come_back_is_not_given_up() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let sandbox = Sandbox::new(&server);
    sandbox.up();
    let hold = |name: &str| {
        let file = fs::File::create(sandbox.point().join(name)).unwrap();
        assert_eq!(sandbox.run("flush", &["--timeout", "20"]).0, DONE);
        sandbox.proxy.cut();
        std::io::Write::write_all(&mut &file, b"held").unwrap();

        file
    };
    let saved = |name: &str| server.read(&format!("/{name}")).unwrap() == b"held";

    let file = hold("trashed.txt");
    assert!(server.api("DELETE", "/v1/disks/main", None).is_some());
    sandbox.proxy.join();
    let (code, answer) = sandbox.run("down", &["--timeout", "4", "--stop-users", "0"]);
    assert_eq!((code, answer["lost"] == true), (RETRY, false), "{answer}");
    assert!(
        server
            .api("POST", "/v1/disks/main/undelete", None)
            .is_some()
    );
    // The delete refuses every token until now, for one of the next second there is a way back.
    std::thread::sleep(Duration::from_millis(1100));
    let (code, answer) = sandbox.run("up", &["--timeout", "20"]);
    assert_eq!((code, &answer["notice"]), (DONE, &Value::Null), "{answer}");
    assert_eq!(sandbox.run("flush", &["--timeout", "20"]).0, DONE);
    assert!(saved("trashed.txt"));
    drop(file);

    let file = hold("expired.txt");
    fs::write(
        sandbox.folder().join("token"),
        server.token_for("one", file_system::proto::unix_now() - 1),
    )
    .unwrap();
    sandbox.proxy.join();
    let (code, answer) = sandbox.run("flush", &["--timeout", "4"]);
    assert_eq!((code, answer["lost"] == true), (RETRY, false), "{answer}");
    let (code, answer) = sandbox.run("up", &["--timeout", "20"]);
    assert_eq!((code, &answer["notice"]), (DONE, &Value::Null), "{answer}");
    assert_eq!(sandbox.run("flush", &["--timeout", "20"]).0, DONE);
    assert!(saved("expired.txt"));
    drop(file);
}

/// Has `server` purge the disk and make it again, with a file of its own.
fn make_again(server: &Server) {
    // Refused until a writer that was cut off lost its place.
    wait("the purge", || {
        let purge = "/v1/disks/main?purge=1";
        server.api("DELETE", purge, None).is_some()
    });
    let make = "/v1/disks/main?mode=511";
    assert!(server.api("PUT", make, None).is_some());
    for name in ["/a", "/b", "/c"] {
        assert!(server.put(name, b"new"));
    }
}

/// A mount beside others that comes back to a disk made again writes nothing of what it held
/// into a file that has the same number there. It ends, tells the loss, and `up` starts afresh.
#[test]
fn a_disk_made_again_is_another_disk_to_a_shared_mount() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let (sandbox, other) = (Sandbox::new(&server), Sandbox::new(&server));
    sandbox.up();
    other.up();
    // Another process, as whatever this one starts would close its copy of the file and wait for
    // the server in that.
    let mut writer = Command::new("sh")
        .args(["-c", "exec 3>\"$0\"; read go; printf old >&3; sleep 600"])
        .arg(sandbox.point().join("old.txt"))
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    wait("the file", || sandbox.point().join("old.txt").exists());
    assert_eq!(sandbox.run("flush", &["--timeout", "20"]).0, DONE);
    sandbox.proxy.cut();
    other.proxy.cut();
    std::io::Write::write_all(writer.stdin.as_mut().unwrap(), b"go\n").unwrap();
    wait("the write", || sandbox.mark());
    make_again(&server);
    sandbox.proxy.join();
    let (code, answer) = sandbox.run("flush", &["--timeout", "8"]);
    let found = ["/a", "/b", "/c"].map(|name| server.read(name).unwrap());
    sandbox.run("down", &["--discard", "--timeout", "2"]);
    let _ = (writer.kill(), writer.wait());
    assert_eq!(found, [b"new"; 3]);
    assert_eq!(code, LOST, "{answer}");
    let told = answer["notice"]["text"].as_str().unwrap();
    assert!(
        told.contains("made again") && told.contains("/old.txt"),
        "{told}"
    );
    let (code, answer) = sandbox.run("up", &["--timeout", "20"]);
    assert_eq!((code, &answer["fresh"]), (DONE, &true.into()), "{answer}");
    assert_eq!(fs::read(sandbox.point().join("a")).unwrap(), b"new");
}

/// A mount that holds nothing shows nothing of the old disk either, whether it wrote alone, only
/// reads, or reads over more connections. A version it gave out before is refused after.
#[test]
fn an_idle_mount_of_a_disk_made_again_ends() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let sandbox = Sandbox::new(&server);
    sandbox.up();
    fs::write(sandbox.point().join("a"), "old").unwrap();
    assert_eq!(sandbox.run("flush", &["--timeout", "20"]).0, DONE);
    let file_system = |args: &[&str]| {
        let run = Command::new(env!("CARGO_BIN_EXE_file-system"))
            .args(args)
            .output();
        run.unwrap()
    };
    let file = sandbox.point().join("a");
    let file = file.to_str().unwrap();
    let version = String::from_utf8(file_system(&["file-version", file]).stdout).unwrap();
    let readers = [&[][..], &["--connections", "3"]]
        .map(|extra| support::Mount::start(&server.mounts, &server.read_token(), extra).unwrap());
    for reader in &readers {
        assert_eq!(fs::read(reader.path().join("a")).unwrap(), b"old");
    }
    sandbox.proxy.cut();
    make_again(&server);
    sandbox.proxy.join();
    wait("the readers to end", || {
        readers
            .iter()
            .all(|reader| fs::read(reader.path().join("a")).is_err())
    });
    let (code, answer) = sandbox.run("up", &["--timeout", "20"]);
    assert_eq!((code, &answer["notice"]), (DONE, &Value::Null), "{answer}");
    assert_eq!(answer["fresh"], true);
    let mut names: Vec<_> = fs::read_dir(sandbox.point())
        .unwrap()
        .map(|entry| entry.unwrap().file_name())
        .collect();
    names.sort();
    assert_eq!(names, ["a", "b", "c"]);
    assert_eq!(fs::read(file).unwrap(), b"new");
    let next = sandbox.point().join("next");
    fs::write(&next, "stale edit").unwrap();
    let next = next.to_str().unwrap();
    let edit = file_system(&["replace", "--if-version", version.trim(), next, file]);
    assert!(!edit.status.success(), "{edit:?}");
    assert_eq!(fs::read(file).unwrap(), b"new");
}

/// A revoked session that holds nothing loses nothing: its mount goes, and the next one starts.
#[test]
fn a_revoked_mount_that_holds_nothing_is_replaced() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let sandbox = bring("idle", &server, "kept.txt");
    let revoke = serde_json::json!({ "sub": "one" });
    assert!(server.post_json("/v1/disks/main/revoke", &revoke).is_some());
    wait("the server to end it", || {
        sandbox.run("status", &[]).0 != DONE
    });
    let (code, answer) = sandbox.run("status", &[]);
    assert_eq!(
        (code, &answer["state"], &answer["lost"]),
        (RETRY, &"cut off".into(), &false.into())
    );
    let (code, answer) = sandbox.run("flush", &[]);
    assert_eq!(code, DONE, "{answer}");
    let (code, answer) = sandbox.run("up", &["--timeout", "20"]);
    assert_eq!(
        (code, &answer["notice"]),
        (FAILED, &Value::Null),
        "{answer}"
    );
    assert!(
        answer["error"].as_str().unwrap().contains("revoked"),
        "{answer}"
    );
    let (code, answer) = sandbox.run_as("up", "next", &["--timeout", "20"]);
    assert_eq!((code, &answer["notice"]), (DONE, &Value::Null), "{answer}");
}

/// A mount that is itself at work in its mount point is no user of it: `--stop-users` leaves it
/// alone while it cannot save. As root only: another user cannot see what the mount has open.
#[test]
fn stop_users_spares_the_mount_itself() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let sandbox = Sandbox::new(&server);
    let mut up = sandbox.command("up", "one", &["--timeout", "20"]);
    assert!(
        up.env("FILE_SYSTEM_FAULT", "hang-syncfs")
            .status()
            .unwrap()
            .success()
    );
    assert_eq!(fs::read_dir(sandbox.point()).unwrap().count(), 0);
    let mount = sandbox.pid();
    sandbox.proxy.cut();
    fs::write(sandbox.point().join("held.txt"), "held").unwrap();
    // The mount now has its own mount point open, in a sync that does not end.
    assert_eq!(sandbox.run("flush", &["--timeout", "0.5"]).0, RETRY);
    let (code, answer) = sandbox.run("down", &["--stop-users", "0.5", "--timeout", "1"]);
    // Told to stop it would be unmounted, and give up what it holds after 15 s.
    let still = (code, answer["state"].as_str(), sandbox.pid());
    assert_eq!(still, (RETRY, Some("silent"), mount), "{answer}");
    let (code, answer) = sandbox.run("down", &["--timeout", "1"]);
    assert_eq!((code, sandbox.pid()), (RETRY, mount), "{answer}");
    sandbox.proxy.join();
    let (code, answer) = sandbox.run("down", &["--timeout", "25"]);
    assert_eq!((code, &answer["notice"]), (DONE, &Value::Null), "{answer}");
    assert!(sandbox.on_server("held.txt"));
}

/// Files written into the bare mount point, before a mount and while a killed one is replaced, are
/// kept beside it and told, and the workspace does not hide or hold them.
#[test]
fn files_in_the_bare_folder_are_moved_aside() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let sandbox = bring("restarted", &server, "saved.txt");
    fs::create_dir(sandbox.point().join("dir")).unwrap();
    fs::write(sandbox.point().join("dir/early.txt"), "early").unwrap();
    // The server holds the killed mount's place for some seconds: until then the folder is bare.
    let up = sandbox.command("up", "one", &["--timeout", "20"]);
    let up = { up }.stdout(Stdio::piped()).spawn().unwrap();
    std::thread::sleep(Duration::from_secs(1));
    fs::write(sandbox.point().join("late.txt"), "late").unwrap();
    let output = up.wait_with_output().unwrap();
    let answer: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(
        (output.status.code(), &answer["lost"]),
        (Some(DONE), &true.into()),
        "{answer}"
    );
    let aside = set_aside(&sandbox);
    let told = answer["notice"]["text"].as_str().unwrap();
    assert!(told.contains(aside.to_str().unwrap()), "{told}");
    assert_eq!(fs::read(aside.join("dir/early.txt")).unwrap(), b"early");
    assert_eq!(fs::read(aside.join("late.txt")).unwrap(), b"late");
    assert!(sandbox.point().join("saved.txt").exists() && !sandbox.point().join("dir").exists());
    let id = answer["notice"]["id"].to_string();
    let (code, answer) = sandbox.run("down", &["--clear", "--ack", &id]);
    assert_eq!((code, &answer["notice"]), (DONE, &Value::Null), "{answer}");
}

/// An `up` that gives up while its mount is starting leaves the work to the next one: that says the
/// mount is new, moves what lies under it aside, and only the one after finds it as it was.
#[test]
fn the_next_up_ends_the_work_of_one_that_timed_out() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let sandbox = bring("restarted", &server, "saved.txt");
    fs::write(sandbox.point().join("early.txt"), "early").unwrap();
    // The server holds the killed mount's place for some seconds.
    let (code, answer) = sandbox.run("up", &["--timeout", "0.5"]);
    assert_eq!(
        (code, &answer["fresh"], &answer["notice"]),
        (RETRY, &false.into(), &Value::Null),
        "{answer}"
    );
    wait("the mount", || {
        sandbox.run("status", &[]).1["state"] == "up"
    });
    let (code, answer) = sandbox.run("up", &[]);
    assert_eq!((code, &answer["fresh"]), (DONE, &true.into()), "{answer}");
    let aside = set_aside(&sandbox);
    let told = answer["notice"]["text"].as_str().unwrap();
    assert!(told.contains(aside.to_str().unwrap()), "{told}");
    assert_eq!(fs::read(aside.join("early.txt")).unwrap(), b"early");
    assert!(sandbox.point().join("saved.txt").exists());
    let id = answer["notice"]["id"].to_string();
    let (code, answer) = sandbox.run("up", &["--ack", &id]);
    assert_eq!(
        (code, &answer["fresh"], &answer["notice"]),
        (DONE, &false.into(), &Value::Null),
        "{answer}"
    );
    assert_eq!(sandbox.run("down", &[]).0, DONE);
}

/// Files in the bare mount point are writes nobody saved, also for a plain `down`: named, kept
/// beside it and told once.
#[test]
fn down_tells_of_files_in_the_bare_folder() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let sandbox = bring("restarted", &server, "saved.txt");
    fs::write(sandbox.point().join("bare.txt"), "bare").unwrap();
    let (code, answer) = sandbox.run("down", &[]);
    assert_eq!((code, &answer["lost"]), (LOST, &true.into()), "{answer}");
    let told = answer["notice"]["text"].as_str().unwrap();
    let aside = set_aside(&sandbox);
    assert!(
        told.contains("bare.txt") && told.contains(aside.to_str().unwrap()),
        "{told}"
    );
    assert_eq!(fs::read(aside.join("bare.txt")).unwrap(), b"bare");
    let (code, again) = sandbox.run("down", &[]);
    assert_eq!((code, &again["notice"]), (LOST, &answer["notice"]));
    let id = answer["notice"]["id"].to_string();
    let (code, answer) = sandbox.run("down", &["--ack", &id]);
    assert_eq!((code, &answer["notice"]), (DONE, &Value::Null), "{answer}");
}

/// What a `--clear` left that stopped after it had moved the folder out of the way is found by
/// `--all` and removed by the next `--clear`.
#[test]
fn a_clear_that_stopped_half_way_is_finished() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let sandbox = bring("restarted", &server, "saved.txt");
    assert_eq!(sandbox.run("down", &[]).0, DONE);
    let left = sandbox.dir.path().join(".work space.file-system-gone");
    fs::rename(sandbox.folder(), &left).unwrap();
    fs::remove_dir(sandbox.point()).unwrap();
    let mut all = Command::new(env!("CARGO_BIN_EXE_file-system"));
    all.args(["session", "status", "--json", "--timeout", "5", "--all"]);
    let output = all.arg(sandbox.dir.path()).output().unwrap();
    let found = String::from_utf8_lossy(&output.stdout).into_owned();
    assert!(found.contains(sandbox.point().to_str().unwrap()), "{found}");
    assert_eq!(sandbox.run("down", &["--clear"]).0, DONE);
    assert!(!left.exists() && !sandbox.folder().exists());
}

/// `--all` leaves a mount alone that `file-system session` did not start, names it, and counts it
/// only below the root. A bind mount of one of ours counts nowhere: ours answers for it.
#[test]
fn all_leaves_other_mounts_alone() {
    // See `clear_leaves_nothing_behind`.
    if no_fuse() || std::env::var_os("FILE_SYSTEM_TEST_ALONE").is_none() {
        return;
    }
    let server = Server::start(false);
    let (sandbox, other) = (Sandbox::new(&server), Sandbox::new(&server));
    sandbox.up();
    let by_hand = other.dir.path().join("by hand");
    fs::create_dir(&by_hand).unwrap();
    let mut mount = Command::new(env!("CARGO_BIN_EXE_file-system"));
    mount.args(["mount", "--server", &other.proxy.address, "--cache-dir"]);
    mount.arg(other.dir.path().join("cache")).arg(&by_hand);
    let token = server.token_for("two", far());
    let mut mount = mount.env("FILE_SYSTEM_TOKEN", token).spawn().unwrap();
    let mounted = |point: &Path| {
        let mounts = fs::read_to_string("/proc/self/mountinfo").unwrap();
        let point = point.to_str().unwrap().replace(' ', "\\040");

        mounts.contains(&format!(" {point} "))
    };
    wait("the mount by hand", || mounted(&by_hand));
    let all = |command: &str, root: &Path| {
        let mut run = Command::new(env!("CARGO_BIN_EXE_file-system"));
        run.args(["session", command, "--json", "--timeout", "5", "--all"]);
        let output = run.arg(root).output().unwrap();
        let answer: Value = serde_json::from_slice(&output.stdout).unwrap();
        let state = |point: &Path| {
            let mut mounts = answer["mounts"].as_array().unwrap().iter();
            let named = mounts.find(|mount| mount["mount"] == point.to_str().unwrap());

            named.map(|mount| mount["state"].as_str().unwrap().to_string())
        };
        let states = (state(&sandbox.point()), state(&by_hand));

        (output.status.code().unwrap(), states, answer)
    };
    let states = |ours: &str| (Some(ours.to_string()), Some("foreign".to_string()));
    let (inside, outside) = (sandbox.dir.path(), other.dir.path());
    for command in ["status", "flush"] {
        let (code, found, answer) = all(command, inside);
        assert_eq!((code, found), (DONE, states("up")), "{command} {answer}");
        let (code, found, answer) = all(command, outside);
        assert_eq!((code, found), (FAILED, states("up")), "{command} {answer}");
    }
    let bound = inside.join("bound");
    fs::create_dir(&bound).unwrap();
    let mut bind = Command::new("mount");
    let bind = bind.arg("--bind").arg(sandbox.point()).arg(&bound);
    let binds = bind.stderr(Stdio::null()).status().unwrap().success();
    assert_eq!(binds, unsafe { libc::geteuid() } == 0);
    fs::write(sandbox.point().join("last.txt"), "last").unwrap();
    // It does not hold ours busy: whoever is in it gets an error once ours has ended.
    let mut user = Command::new("sleep");
    let mut user = user.arg("600").current_dir(&bound).spawn().unwrap();
    let (code, found, answer) = all("down", inside);
    let _ = (user.kill(), user.wait());
    assert_eq!((code, found), (DONE, states("down")), "{answer}");
    assert!(sandbox.on_server("last.txt") && mounted(&by_hand));
    if binds {
        let named = answer.to_string().contains(bound.to_str().unwrap());
        assert!(named && mounted(&bound), "{answer}");
        let gone = fs::read_dir(&bound).err().and_then(|e| e.raw_os_error());
        assert_eq!(gone, Some(libc::ENOTCONN));
        detach(&bound);
    }
    assert!(detach(&by_hand));
    mount.wait().unwrap();
}

/// `--all` finds a mount outside the root and one below it that is gone, is not stopped by a
/// folder it may not enter, and needs no root.
#[test]
fn all_finds_every_mount_and_is_not_stopped_by_a_closed_folder() {
    // See `clear_leaves_nothing_behind`: it keeps other tests' commands from their mounts.
    if no_fuse() || std::env::var_os("FILE_SYSTEM_TEST_ALONE").is_none() {
        return;
    }
    let server = Server::start(false);
    let (outside, inside) = (Sandbox::new(&server), bring("restarted", &server, "a"));
    outside.up();
    let all = |root: &Path| {
        let mut run = Command::new(env!("CARGO_BIN_EXE_file-system"));
        run.args(["session", "status", "--json", "--timeout", "5", "--all"]);
        let output = run.arg(root).output().unwrap();
        let answer: Value =
            serde_json::from_slice(&output.stdout).unwrap_or_else(|_| panic!("{output:?}"));
        let mounts = answer["mounts"].as_array().unwrap().iter();
        let found: Vec<String> = mounts
            .map(|mount| mount["mount"].as_str().unwrap().to_string())
            .collect();

        (output.status.code().unwrap(), found)
    };
    let has = |found: &[String], sandbox: &Sandbox| {
        found.contains(&sandbox.point().to_str().unwrap().to_string())
    };
    let closed = inside.dir.path().join("closed");
    fs::create_dir(&closed).unwrap();
    let mode = |mode: u32| {
        let mode = std::os::unix::fs::PermissionsExt::from_mode(mode);
        fs::set_permissions(&closed, mode).unwrap();
    };
    mode(0);
    let (_, found) = all(inside.dir.path());
    assert!(has(&found, &outside) && has(&found, &inside), "{found:?}");
    let (_, found) = all(Path::new("/nowhere/at/all"));
    assert!(has(&found, &outside) && !has(&found, &inside), "{found:?}");
    mode(0o700);
}

/// A server that cannot be reached at the start is one to try again, a refused token is not. So
/// is a token that cannot be written beside a mount that goes on.
#[test]
fn up_says_try_again_when_that_may_help() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let sandbox = Sandbox::new(&server);
    sandbox.proxy.cut();
    let (code, answer) = sandbox.run("up", &["--timeout", "20"]);
    assert_eq!((code, &answer["fresh"]), (RETRY, &false.into()), "{answer}");
    sandbox.proxy.join();
    sandbox.up();
    // Stands in for a full disk: the new token's file cannot be made.
    fs::create_dir(sandbox.folder().join("token.new")).unwrap();
    let (code, answer) = sandbox.run("up", &[]);
    assert_eq!(
        (code, answer["state"].as_str()),
        (RETRY, Some("up")),
        "{answer}"
    );
    fs::remove_dir(sandbox.folder().join("token.new")).unwrap();
    sandbox.up();
}

/// A loss is told once, and one that could not be written down is told by the next `up`.
#[test]
fn a_loss_is_told_once_and_never_forgotten() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let sandbox = bring("revoked, unsent", &server, "gone.txt");
    wait("the loss", || {
        sandbox.run("status", &[]).1["state"] == "lost"
    });
    let (_, answer) = sandbox.run_as("up", "next", &["--timeout", "20"]);
    let losses = || {
        let entries = fs::read_dir(sandbox.folder()).unwrap().flatten();
        let names = entries.map(|entry| entry.file_name().to_string_lossy().into_owned());
        names.filter(|name| name.starts_with("lost-")).count()
    };
    assert_eq!(losses(), 1, "{answer}");
    drop(sandbox);

    if unsafe { libc::geteuid() } == 0 {
        return;
    }
    let server = Server::start(false);
    let sandbox = bring("cut off, unsent", &server, "gone too.txt");
    // Stands in for a full disk: no file can be made in the folder.
    let mode = |mode: u32| {
        let mode = std::os::unix::fs::PermissionsExt::from_mode(mode);
        fs::set_permissions(sandbox.folder(), mode).unwrap();
    };
    mode(0o500);
    let revoke = serde_json::json!({ "sub": "one" });
    assert!(server.post_json("/v1/disks/main/revoke", &revoke).is_some());
    sandbox.proxy.join();
    let log = || fs::read_to_string(sandbox.folder().join("log")).unwrap();
    wait("the loss", || log().contains("LEASE LOST"));
    std::thread::sleep(Duration::from_millis(1500));
    assert!(sandbox.mark(), "the mark went with the loss untold");
    mode(0o700);
    let (code, answer) = sandbox.run_as("up", "last", &["--timeout", "20"]);
    assert_eq!((code, &answer["lost"]), (DONE, &true.into()), "{answer}");
}

/// A mount that is unmounted here and lives on in a copy of the mount namespace, or behind an
/// open file, is ended by the next command once it holds nothing.
#[test]
fn a_mount_kept_alive_elsewhere_is_ended() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let sandbox = Sandbox::new(&server);
    sandbox.up();
    fs::write(sandbox.point().join("kept.txt"), "kept").unwrap();
    let copied = Command::new("unshare").args(["-m", "sleep", "600"]).spawn();
    let mut copied = copied.unwrap();
    std::thread::sleep(Duration::from_millis(500));
    let copies = copied.try_wait().unwrap().is_none();
    let (code, answer) = sandbox.run("down", &["--timeout", "5"]);
    assert_eq!(
        (code, &answer["notice"]),
        (DONE, &Value::Null),
        "copies: {copies}, {answer}"
    );
    assert!(sandbox.on_server("kept.txt"));
    sandbox.up();
    let _ = (copied.kill(), copied.wait());
}

/// `exec` on a mount point that was cleared makes no folder there.
#[test]
fn exec_makes_no_folder() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let sandbox = Sandbox::new(&server);
    let exec = || {
        let mut run = Command::new(env!("CARGO_BIN_EXE_file-system"));
        run.args(["session", "exec"]).arg(sandbox.point());
        run.args(["--", "true"])
            .stderr(Stdio::null())
            .status()
            .unwrap()
    };
    for _ in 0..12 {
        sandbox.up();
        let done = AtomicBool::new(false);
        std::thread::scope(|scope| {
            for _ in 0..3 {
                scope.spawn(|| {
                    while !done.load(Ordering::SeqCst) {
                        exec();
                    }
                });
            }
            let stop = ["--clear", "--stop-users", "2", "--timeout", "20"];
            let (code, answer) = sandbox.run("down", &stop);
            done.store(true, Ordering::SeqCst);
            assert!(answer["notice"].is_null(), "{code} {answer}");
        });
        assert!(!sandbox.folder().exists(), "exec made the folder again");
    }
}

/// A mount killed while it waits for an answer of its own, here to open its mount point for a sync,
/// is gone at once and does not hold its lock for good.
#[test]
fn a_mount_killed_in_its_own_sync_is_gone() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let sandbox = Sandbox::new(&server);
    let mut up = sandbox.command("up", "one", &["--timeout", "20"]);
    assert!(
        up.env("FILE_SYSTEM_FAULT", "hang-opendir")
            .status()
            .unwrap()
            .success()
    );
    let (code, answer) = sandbox.run("flush", &["--timeout", "0.5"]);
    assert_eq!(code, RETRY, "{answer}");
    sandbox.signal(libc::SIGKILL);
    let (code, answer) = sandbox.run("down", &["--timeout", "5"]);
    assert_eq!((code, &answer["notice"]), (DONE, &Value::Null), "{answer}");
}

/// `--discard` gives up nothing that can still be saved, also of a mount in use, and nothing but
/// it ends a frozen mount.
#[test]
fn discard_saves_what_it_can() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let sandbox = bring("busy", &server, "busy.txt");
    fs::write(sandbox.point().join("last.txt"), "x").unwrap();
    let (code, answer) = sandbox.run("down", &["--discard", "--timeout", "20"]);
    assert_eq!((code, &answer["notice"]), (DONE, &Value::Null), "{answer}");
    assert!(sandbox.on_server("last.txt"));

    let sandbox = bring("frozen, unsent", &server, "never.txt");
    let pid = sandbox.pid();
    for command in ["up", "flush", "down"] {
        assert_eq!(sandbox.run(command, &["--timeout", "0.5"]).0, RETRY);
    }
    assert_eq!(sandbox.pid(), pid);
    let began = Instant::now();
    let (code, answer) = sandbox.run("down", &["--discard", "--clear", "--timeout", "6"]);
    assert!(
        began.elapsed() < Duration::from_secs(15),
        "{:?}",
        began.elapsed()
    );
    assert_eq!(code, LOST, "{answer}");
    let told = answer["notice"]["text"].as_str().unwrap();
    assert!(told.contains("given up as asked"), "{told}");
    assert!(!sandbox.folder().exists() && !sandbox.point().exists());
}

/// Beside another writer the mark covers what an open file holds back, and a kill then is a loss.
#[test]
fn a_shared_mount_marks_what_an_open_file_holds() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let (sandbox, other) = (Sandbox::new(&server), Sandbox::new(&server));
    sandbox.up();
    other.up();
    let file = fs::File::create(sandbox.point().join("log")).unwrap();
    wait("a clean start", || !sandbox.mark());
    sandbox.proxy.cut();
    std::io::Write::write_all(&mut &file, b"a line nobody sent").unwrap();
    let marked = sandbox.mark();
    // Before the asserts: a close would wait for the server.
    sandbox.kill();
    drop(file);
    assert!(marked);
    let (code, answer) = sandbox.run("flush", &[]);
    assert_eq!((code, &answer["saved"]), (LOST, &false.into()), "{answer}");
    assert_eq!(other.run("down", &[]).0, DONE);
}

/// A loss is told on every `up` until it is acknowledged, a later loss is not acknowledged with
/// it, and `down --clear` tells it one last time.
#[test]
fn a_loss_is_told_until_someone_read_it() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let sandbox = bring("killed, unsent", &server, "gone.txt");
    sandbox.proxy.join();
    let (code, told) = sandbox.run("up", &["--timeout", "20"]);
    assert_eq!(
        (code, &told["saved"], &told["lost"]),
        (DONE, &false.into(), &true.into())
    );
    let (_, again) = sandbox.run("up", &[]);
    assert_eq!(again["notice"], told["notice"]);
    let first = told["notice"]["id"].to_string();
    let file = fs::File::create(sandbox.point().join("gone too.txt")).unwrap();
    sandbox.proxy.cut();
    std::io::Write::write_all(&mut &file, b"x").unwrap();
    sandbox.kill();
    drop(file);
    sandbox.proxy.join();
    assert_eq!(sandbox.run("flush", &[]).0, LOST);
    let (_, second) = sandbox.run("up", &["--timeout", "20", "--ack", &first]);
    let second = &second["notice"]["id"];
    assert!(second.as_u64() > told["notice"]["id"].as_u64());
    let (code, last) = sandbox.run("down", &["--clear"]);
    assert_eq!((code, &last["notice"]["id"]), (LOST, second));
    assert!(!sandbox.folder().exists() && !sandbox.point().exists());
    assert_eq!(sandbox.run("down", &["--clear"]).0, DONE);
    let (_, fresh) = sandbox.run("up", &["--timeout", "20"]);
    assert_eq!(
        (&fresh["notice"], &fresh["saved"]),
        (&Value::Null, &true.into())
    );
}

/// `down --clear` leaves nothing of the token, also for a mount that is long gone, and moves files
/// in the bare mount point aside.
#[test]
fn clear_leaves_nothing_behind() {
    // `--all` ends every mount of this user on the machine, other tests' and yours too: only
    // where nothing else runs, with `--test-threads 1`.
    if no_fuse() || std::env::var_os("FILE_SYSTEM_TEST_ALONE").is_none() {
        return;
    }
    let server = Server::start(false);
    let sandbox = bring("restarted", &server, "kept.txt");
    let root = sandbox.dir.path().to_str().unwrap();
    let all = |extra: &[&str]| {
        let mut run = Command::new(env!("CARGO_BIN_EXE_file-system"));
        run.args(["session", "down", "--json", "--timeout", "5", "--clear"]);
        let output = run.args(extra).args(["--all", root]).output().unwrap();
        let answer: Value = serde_json::from_slice(&output.stdout).unwrap_or_default();

        (output.status.code().unwrap(), answer)
    };
    fs::write(sandbox.point().join("bare.txt"), "written to nothing").unwrap();
    let (code, answer) = all(&[]);
    assert_eq!(code, LOST, "{answer}");
    let told = answer["mounts"][0]["notice"]["text"].as_str().unwrap();
    assert!(!sandbox.folder().exists() && !sandbox.point().exists());
    let aside = set_aside(&sandbox);
    assert!(told.contains(aside.to_str().unwrap()), "{told}");
    let bare = fs::read(aside.join("bare.txt")).unwrap();
    assert_eq!(bare, b"written to nothing");
    sandbox.up();
    // One mount in use keeps the others' folders too: the caller tries again as a whole.
    let deep = sandbox.dir.path().join("deep/er");
    let mut up = sandbox.command("up", "one", &["--timeout", "20"]);
    let args: Vec<_> = up.get_args().map(|arg| arg.to_owned()).collect();
    let token = server.token_for("one", far());
    up = Command::new(env!("CARGO_BIN_EXE_file-system"));
    up.args(&args[..args.len() - 1]).arg(&deep);
    assert!(
        up.env("FILE_SYSTEM_TOKEN", token)
            .output()
            .unwrap()
            .status
            .success()
    );
    let mut user = Command::new("sleep")
        .arg("600")
        .current_dir(&deep)
        .spawn()
        .unwrap();
    let (code, answer) = all(&[]);
    assert_eq!(
        (code, answer["mounts"].as_array().unwrap().len()),
        (IN_USE, 2),
        "{answer}"
    );
    assert!(sandbox.folder().exists());
    let used = &answer["mounts"].as_array().unwrap()[1]["in_use"][0];
    let other = &answer["mounts"].as_array().unwrap()[0]["in_use"][0];
    let named = [used, other].map(|user| user["pid"].as_u64());
    assert!(named.contains(&Some(u64::from(user.id()))), "{answer}");
    let (code, answer) = all(&["--stop-users", "2"]);
    assert_eq!(code, DONE, "{answer}");
    user.wait().unwrap();
    assert!(!deep.exists() && !sandbox.folder().exists());
    let left: Vec<_> = fs::read_dir(sandbox.dir.path().join("deep"))
        .unwrap()
        .collect();
    assert!(left.is_empty(), "{left:?}");
}

/// A process that ignores SIGTERM and one that keeps the mount busy are stopped, and what they
/// wrote until then is saved.
#[test]
fn stop_users_ends_a_stubborn_writer_and_saves_what_it_wrote() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let sandbox = Sandbox::new(&server);
    sandbox.up();
    let script = "trap '' TERM; i=0; while :; do i=$((i+1)); echo $i >> lines; echo $i > $0; done";
    let count = sandbox.dir.path().join("count");
    let mut writer = Command::new("bash")
        .args(["-c", script])
        .arg(&count)
        .current_dir(sandbox.point())
        .spawn()
        .unwrap();
    wait("the writer", || count.exists());
    let (code, answer) = sandbox.run("down", &["--stop-users", "0.6", "--timeout", "20"]);
    writer.wait().unwrap();
    assert_eq!((code, &answer["saved"]), (DONE, &true.into()), "{answer}");
    let saved = server.read("/lines").unwrap();
    let saved = saved.iter().filter(|byte| **byte == b'\n').count();
    let counted = fs::read_to_string(&count).unwrap();
    let counted: usize = counted.trim().parse().unwrap_or(0);
    assert!(saved >= counted, "{saved} lines saved, {counted} written");
}

/// Many `up` at once make one mount, and against `down --clear` every one ends with a mount or
/// an answer that says try again: never a mount without a folder.
#[test]
fn commands_at_once_take_turns() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let sandbox = Sandbox::new(&server);
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| sandbox.up());
        }
    });
    let mounts = fs::read_to_string("/proc/self/mountinfo").unwrap();
    let point = sandbox.point().to_str().unwrap().replace(' ', "\\040");
    assert_eq!(mounts.matches(&format!(" {point} ")).count(), 1);
    for round in 0..15 {
        std::thread::scope(|scope| {
            let ups = [0, 1].map(|_| scope.spawn(|| sandbox.run("up", &["--timeout", "20"])));
            let (code, answer) = sandbox.run("down", &["--clear", "--timeout", "20"]);
            assert!([DONE, FAILED].contains(&code), "round {round}: {answer}");
            assert!(answer["notice"].is_null(), "{answer}");
            for up in ups {
                let (code, answer) = up.join().unwrap();
                assert_eq!(code, DONE, "round {round}: {answer}");
                assert!(answer["notice"].is_null(), "{answer}");
            }
        });
        let mounted = fs::read_to_string("/proc/self/mountinfo")
            .unwrap()
            .contains(&point);
        assert_eq!(mounted, sandbox.folder().exists(), "round {round}");
        // On a loaded machine the server may take more than the second a status asks it for.
        wait("the state", || {
            let (_, answer) = sandbox.run("status", &[]);
            mounted == (answer["state"] == "up") && answer["state"] != "cut off"
        });
    }
}

/// Another TMPDIR, no XDG_RUNTIME_DIR and a path too long for a socket change nothing.
#[test]
fn the_socket_is_found_from_anywhere() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let sandbox = Sandbox::new(&server);
    let deep = sandbox.dir.path().join("a".repeat(120)).join("ws");
    let run = |command: &str, tmp: &str| {
        let mut run = Command::new(env!("CARGO_BIN_EXE_file-system"));
        run.args(["session", command, "--json", "--timeout", "10"]);
        if command == "up" {
            run.args(["--server", &server.mounts]);
            run.env("FILE_SYSTEM_TOKEN", server.token_for("one", far()));
        }
        let output = run
            .arg(&deep)
            .env("TMPDIR", tmp)
            .env_remove("XDG_RUNTIME_DIR")
            .output();
        let output = output.unwrap();

        (
            output.status.code().unwrap(),
            serde_json::from_slice::<Value>(&output.stdout).unwrap(),
        )
    };
    assert_eq!(run("up", "/tmp").0, DONE);
    let plain = Command::new(env!("CARGO_BIN_EXE_file-system"))
        .arg("status")
        .arg(&deep)
        .env("TMPDIR", "/nowhere")
        .output()
        .unwrap();
    assert!(plain.status.success(), "{plain:?}");
    assert_eq!(run("status", "/nowhere").1["state"], "up");
    assert_eq!(run("down", "/var/tmp").0, DONE);
}

/// The caller hears which folders it has to make with root's rights.
#[test]
fn what_the_caller_must_do_is_said() {
    if no_fuse() || unsafe { libc::geteuid() } == 0 {
        return;
    }
    let server = Server::start(false);
    let up = |point: &str| {
        Command::new(env!("CARGO_BIN_EXE_file-system"))
            .args(["session", "up", "--json", "--server", &server.mounts, point])
            .env("FILE_SYSTEM_TOKEN", server.token_for("one", far()))
            .output()
            .unwrap()
    };
    let refused = up("/file-system-nowhere/ws");
    let answer: Value = serde_json::from_slice(&refused.stdout).unwrap();
    assert_eq!(refused.status.code(), Some(NEEDS_ROOT), "{answer}");
    assert_eq!(
        answer["needs_root"],
        serde_json::json!(["/file-system-nowhere/ws", "/file-system-nowhere"])
    );
}

/// `exec` runs a command in the workspace or not at all, and `down` sees it as a user of the
/// mount wherever it went.
#[test]
fn exec_never_runs_on_the_bare_folder() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let sandbox = Sandbox::new(&server);
    fs::create_dir(sandbox.point()).unwrap();
    let exec = |script: &str| {
        let mut run = Command::new(env!("CARGO_BIN_EXE_file-system"));
        run.args(["session", "exec"]).arg(sandbox.point());
        run.args(["--", "sh", "-c", script]);
        run.env("FILE_SYSTEM_TOKEN", "secret");

        run
    };
    assert_eq!(exec("echo x > file").status().unwrap().code(), Some(125));
    sandbox.up();
    let ran = exec("echo \"$FILE_SYSTEM_TOKEN\" > file; exit 41").status();
    assert_eq!(ran.unwrap().code(), Some(41));
    assert_eq!(fs::read(sandbox.point().join("file")).unwrap(), b"\n");
    let mut away = exec("cd /; sleep 600").process_group(0).spawn().unwrap();
    let pid = away.id();
    wait("the command", || {
        fs::read_link(format!("/proc/{pid}/cwd")).is_ok_and(|cwd| cwd == Path::new("/"))
    });
    let (code, answer) = sandbox.run("down", &[]);
    assert_eq!(code, IN_USE, "{answer}");
    assert_eq!(sandbox.run("down", &["--stop-users", "2"]).0, DONE);
    away.wait().unwrap();
    assert_eq!(exec("echo x > file").status().unwrap().code(), Some(125));
    assert_eq!(fs::read_dir(sandbox.point()).unwrap().count(), 0);
}

/// Every SIGTERM asks again, and a mount in use gets away from its mount point, serves who still
/// uses it and saves what they write, until the next `up` replaces it.
#[test]
fn sigterm_while_busy_keeps_the_mount_working_until_it_is_free() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let sandbox = Sandbox::new(&server);
    sandbox.up();
    let file = fs::File::create(sandbox.point().join("open.txt")).unwrap();
    sandbox.signal(libc::SIGTERM);
    wait("the detach", || !sandbox.point().join("open.txt").exists());
    sandbox.signal(libc::SIGTERM);
    std::io::Write::write_all(&mut &file, b"after the signal").unwrap();
    let (code, answer) = sandbox.run("up", &["--timeout", "20"]);
    assert_eq!((code, &answer["notice"]), (DONE, &Value::Null), "{answer}");
    let read = fs::read(sandbox.point().join("open.txt")).unwrap();
    assert_eq!(read, b"after the signal");
    // The mount that served it saved that and is gone: whoever goes on writing hears it.
    assert!(std::io::Write::write_all(&mut &file, b"too late").is_err());
}

/// How long `up` takes on a healthy mount and how often a busy one writes its mark. Printed, and
/// held to bounds a loaded machine keeps.
#[test]
fn up_on_a_healthy_mount_is_fast() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let sandbox = Sandbox::new(&server);
    sandbox.up();
    let mut times: Vec<Duration> = (0..50)
        .map(|_| {
            let began = Instant::now();
            sandbox.up();

            began.elapsed()
        })
        .collect();
    times.sort();
    println!(
        "up on a healthy mount: p50 {:?} p95 {:?}",
        times[25], times[47]
    );
    assert!(times[25] < Duration::from_millis(100));
    let mut kinds = BTreeMap::new();
    for _ in 0..200 {
        fs::write(sandbox.point().join("often.txt"), "x").unwrap();
        *kinds.entry(sandbox.mark()).or_insert(0) += 1;
    }
    println!("mark after each of 200 writes: {kinds:?}");
    assert_eq!(kinds.keys().collect::<Vec<_>>(), [&true]);
    wait("the mark to go", || !sandbox.mark());
}
