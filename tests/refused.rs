//! What a mount does when the server says no: a disk over its limit, a workspace that was deleted,
//! a token that no longer counts. Nothing is answered ok and then lost without a word, no program
//! hangs, and what may still be saved is saved. A server that does not answer is waited for.
//! Needs /dev/fuse, curl, and fusermount3 when not run as root.

mod support;

use serde_json::{Value, json};
use std::fs::{self, File, OpenOptions};
use std::io::Write;
use std::net::{Shutdown, TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};
use support::Server;

const DONE: i32 = 0;
const LOST: i32 = 3;
const RETRY: i32 = 5;
/// How long a program may wait for a server that says no: the grace of the token, that of the
/// answer, and a loaded machine.
const SAYS_NO: Duration = Duration::from_secs(20);

/// Forwards TCP to the server until it is cut, and again once it is joined.
struct Proxy {
    address: String,
    cut: Arc<AtomicBool>,
    /// How long each piece waits before it goes on.
    delay: Arc<Mutex<Duration>>,
    streams: Arc<Mutex<Vec<TcpStream>>>,
}

/// One mount behind a proxy: of `byeol session`, or of `byeol mount` in the foreground, which
/// keeps the kernel's writeback cache. Dropping it kills the mount, so nothing stays hung.
struct Bay<'a> {
    dir: tempfile::TempDir,
    /// A test hook that the mount of `byeol session` starts with.
    fault: Option<&'static str>,
    foreground: Option<Child>,
    proxy: Proxy,
    server: &'a Server,
}

impl Proxy {
    fn start(upstream: String) -> Proxy {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let proxy = Proxy {
            address: listener.local_addr().unwrap().to_string(),
            cut: Arc::default(),
            delay: Arc::default(),
            streams: Arc::default(),
        };
        let (cut, streams) = (Arc::clone(&proxy.cut), Arc::clone(&proxy.streams));
        let delay = Arc::clone(&proxy.delay);
        std::thread::spawn(move || {
            for client in listener.incoming().flatten() {
                let mut open = streams.lock().unwrap();
                if cut.load(Ordering::SeqCst) {
                    continue;
                }
                let server = TcpStream::connect(&upstream).unwrap();
                client.set_nodelay(true).unwrap();
                server.set_nodelay(true).unwrap();
                for (from, to) in [(&client, &server), (&server, &client)] {
                    let (mut from, mut to) = (from.try_clone().unwrap(), to.try_clone().unwrap());
                    let delay = Arc::clone(&delay);
                    std::thread::spawn(move || {
                        let mut piece = vec![0u8; 1 << 20];
                        while let Ok(read @ 1..) = std::io::Read::read(&mut from, &mut piece) {
                            std::thread::sleep(*delay.lock().unwrap());
                            if to.write_all(&piece[..read]).is_err() {
                                break;
                            }
                        }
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

    fn slow(&self, delay: Duration) {
        *self.delay.lock().unwrap() = delay;
    }
}

impl<'a> Bay<'a> {
    fn session(server: &'a Server) -> Bay<'a> {
        let made = Bay::new(server);
        let (code, answer) = made.run("up", &[]);
        assert_eq!(code, DONE, "{answer}");
        made.list();

        made
    }

    fn foreground(server: &'a Server) -> Bay<'a> {
        Bay::foreground_with(server, &[])
    }

    fn foreground_with(server: &'a Server, extra: &[&str]) -> Bay<'a> {
        let mut made = Bay::new(server);
        made.mount(extra, None);

        made
    }

    /// In the foreground without the writeback cache, and none of its files may pass `bytes`.
    fn capped(server: &'a Server, bytes: u64) -> Bay<'a> {
        let mut made = Bay::new(server);
        made.mount(&["--no-writeback-cache"], Some(bytes));

        made
    }

    fn mount(&mut self, extra: &[&str], cap: Option<u64>) {
        fs::create_dir(self.point()).unwrap();
        let log = File::create(self.log()).unwrap();
        let mut command = Command::new(env!("CARGO_BIN_EXE_byeol"));
        command
            .args(["mount", "--server", &self.proxy.address, "--cache-dir"])
            .arg(self.dir.path().join("cache"))
            .args(extra)
            .arg(self.point())
            .stderr(log);
        if !extra.contains(&"--token-file") {
            command.env("BYEOL_TOKEN", self.server.token_for("one", far()));
        }
        if let Some(cap) = cap {
            let limit = libc::rlimit {
                rlim_cur: cap,
                rlim_max: cap,
            };
            let cap = move || {
                unsafe { libc::signal(libc::SIGXFSZ, libc::SIG_IGN) };
                match unsafe { libc::setrlimit(libc::RLIMIT_FSIZE, &limit) } {
                    0 => Ok(()),
                    _ => Err(std::io::Error::last_os_error()),
                }
            };
            unsafe { std::os::unix::process::CommandExt::pre_exec(&mut command, cap) };
        }
        self.foreground = Some(command.spawn().unwrap());
        wait("the mount", || self.said().contains("byeol: mounted"));
        self.list();
    }

    fn new(server: &'a Server) -> Bay<'a> {
        Bay {
            dir: tempfile::tempdir().unwrap(),
            fault: None,
            foreground: None,
            proxy: Proxy::start(server.mounts.clone()),
            server: server,
        }
    }

    fn point(&self) -> PathBuf {
        self.dir.path().join("ws")
    }

    fn at(&self, name: &str) -> PathBuf {
        self.point().join(name)
    }

    fn log(&self) -> PathBuf {
        self.dir.path().join("log")
    }

    /// What a mount in the foreground printed.
    fn said(&self) -> String {
        fs::read_to_string(self.log()).unwrap()
    }

    /// Listed, the root takes new files while the server is away.
    fn list(&self) {
        assert!(fs::read_dir(self.point()).unwrap().count() < 1000);
    }

    fn run(&self, command: &str, extra: &[&str]) -> (i32, Value) {
        let mut run = Command::new(env!("CARGO_BIN_EXE_byeol"));
        run.args(["session", command, "--json", "--timeout", "20"]);
        if command == "up" {
            run.args(["--server", &self.proxy.address]);
            run.env("BYEOL_TOKEN", self.server.token_for("one", far()));
            run.envs(self.fault.map(|fault| ("BYEOL_FAULT", fault)));
        }
        let output = run.args(extra).arg(self.point()).output().unwrap();
        let printed = String::from_utf8_lossy(&output.stdout);

        (
            output.status.code().unwrap(),
            serde_json::from_str(&printed).unwrap_or_else(|_| panic!("{output:?}")),
        )
    }

    fn status(&self) -> Value {
        let output = Command::new(env!("CARGO_BIN_EXE_byeol"))
            .arg("status")
            .arg(self.point())
            .output()
            .unwrap();

        serde_json::from_slice(&output.stdout).unwrap_or_else(|_| panic!("{output:?}"))
    }

    /// Kills the process that mounts it, whichever way it was started.
    fn kill(&self) {
        let point = self.point();
        for entry in fs::read_dir("/proc").unwrap().flatten() {
            let line = fs::read(entry.path().join("cmdline")).unwrap_or_default();
            let line = String::from_utf8_lossy(&line).into_owned();
            let pid = entry.file_name().to_string_lossy().parse::<i32>();
            if let Ok(pid) = pid
                && line.contains("\0mount\0")
                && line.contains(point.to_str().unwrap())
            {
                unsafe { libc::kill(pid, libc::SIGKILL) };
            }
        }
    }

    fn flush_is(&self, wanted: i32) -> Value {
        let (code, answer) = self.run("flush", &[]);
        assert_eq!(code, wanted, "{answer}");

        answer
    }

    /// Has someone read the loss.
    fn read_notice(&self, answer: &Value) {
        let id = answer["notice"]["id"].to_string();
        let (code, answer) = self.run("flush", &["--ack", &id]);
        assert_eq!((code, answer["saved"] == true), (DONE, true), "{answer}");
    }
}

impl Drop for Bay<'_> {
    fn drop(&mut self) {
        self.kill();
        if let Some(mut child) = self.foreground.take() {
            let _ = child.wait();
        }
        for [program, flag] in [["fusermount3", "-uz"], ["umount", "-l"]] {
            let mut unmount = Command::new(program);
            let _ = unmount
                .arg(flag)
                .arg(self.point())
                .stderr(Stdio::null())
                .status();
        }
        self.proxy.cut();
    }
}

fn far() -> u64 {
    byeol::proto::unix_now() + 3600
}

fn no_fuse() -> bool {
    !Path::new("/dev/fuse").exists()
}

fn wait(what: &str, done: impl Fn() -> bool) {
    let deadline = Instant::now() + Duration::from_secs(20);
    while !done() {
        assert!(Instant::now() < deadline, "waited in vain for {what}");
        std::thread::sleep(Duration::from_millis(5));
    }
}

/// Runs `work` on a thread and fails when it takes longer than `SAYS_NO`: it hangs then.
fn in_time<T: Send + 'static>(what: &str, work: impl FnOnce() -> T + Send + 'static) -> T {
    let (done, finished) = std::sync::mpsc::channel();
    std::thread::spawn(move || done.send(work()));

    finished
        .recv_timeout(SAYS_NO)
        .unwrap_or_else(|_| panic!("{what} hangs"))
}

/// A shell command's exit code and what it printed as an error.
fn sh(command: &str, at: &Path) -> (i32, String) {
    let output = Command::new("sh")
        .args(["-c", command])
        .current_dir(at)
        .output()
        .unwrap();

    (
        output.status.code().unwrap(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

fn errno<T: std::fmt::Debug>(result: std::io::Result<T>) -> i32 {
    result.unwrap_err().raw_os_error().unwrap()
}

fn limit(server: &Server, limits: Value) {
    let body = json!({ "limits": limits });
    main_disk(server, "PUT", &body.to_string());
}

/// Asks from this process: a new one would close its copy of every open file first, and a close of
/// one with unsent data waits for a server that is away.
fn main_disk(server: &Server, method: &str, body: &str) -> Value {
    let url = format!("http://{}/v1/disks/main", server.admin);
    let secret = format!("Bearer {}", support::ADMIN_SECRET);
    let request = ureq::request(method, &url).set("Authorization", &secret);
    let answer = match body {
        "" => request.call(),
        body => request
            .set("Content-Type", "application/json")
            .send_string(body),
    };

    serde_json::from_reader(answer.unwrap().into_reader()).unwrap()
}

/// A server whose disk holds the 1,500,000 bytes of `/a.bin`, with room for 500,000 more.
fn nearly_full() -> Server {
    let server = Server::start(false);
    assert!(server.put("/a.bin", &vec![1u8; 1_500_000]));
    limit(&server, json!({ "bytes": 2_000_000 }));

    server
}

fn size(server: &Server, name: &str) -> Option<usize> {
    server.read(name).map(|file| file.len())
}

/// A write that does not fit is refused when it is made, and nothing else is held up by it: not a
/// small file after it, not a delete, and not what a delete made room for.
#[test]
fn a_full_disk_refuses_the_write_itself() {
    if no_fuse() {
        return;
    }
    for writeback in [false, true] {
        let server = nearly_full();
        let mount = match writeback {
            true => Bay::foreground(&server),
            false => Bay::session(&server),
        };
        let write = |name: &str, bytes: usize| {
            let file = mount.at(name);
            in_time("a write", move || fs::write(file, vec![2u8; bytes]))
        };
        assert_eq!(errno(write("big.bin", 900_000)), libc::EDQUOT);
        write("note.txt", 9).unwrap();
        wait("the note", || size(&server, "/note.txt") == Some(9));
        // The kernel may have answered this one before the mount saw it: then the fsync says no.
        let mut grown = OpenOptions::new()
            .append(true)
            .open(mount.at("a.bin"))
            .unwrap();
        let written = grown.write_all(&[3u8; 700_000]);
        assert_eq!(written.is_ok(), writeback);
        assert_eq!(errno(written.and_then(|()| grown.sync_all())), libc::EDQUOT);
        drop(grown);
        let shell = "head -c 900000 /dev/zero > more.bin";
        let (code, said) = sh(shell, &mount.point());
        assert!(code != 0 && said.contains("Disk quota exceeded"), "{said}");
        fs::remove_file(mount.at("a.bin")).unwrap();
        write("again.bin", 900_000).unwrap();
        wait("the next file", || {
            size(&server, "/again.bin") == Some(900_000) && size(&server, "/a.bin").is_none()
        });
        let status = mount.status();
        let named = match writeback {
            true => json!(["/a.bin"]),
            false => json!([]),
        };
        assert_eq!(status["not_saved"], named, "{status}");
        if !writeback {
            assert_eq!(mount.flush_is(DONE)["notice"], Value::Null);
        }
    }
}

/// The disk fills up, or its limit goes down, while a mount holds writes it answered. What cannot
/// be saved is named and its open file fails; everything else is saved, and so is what comes after.
#[test]
fn what_a_full_disk_refuses_later_is_named_and_holds_nothing_up() {
    if no_fuse() {
        return;
    }
    for writeback in [false, true] {
        let server = nearly_full();
        assert!(server.put("/config", b"the old one") && server.put("/old.txt", b"goes away"));
        let mount = match writeback {
            true => Bay::foreground(&server),
            false => Bay::session(&server),
        };
        fs::write(mount.at("log.txt"), "before\n").unwrap();
        wait("the log", || size(&server, "/log.txt") == Some(7));
        mount.proxy.cut();
        let mut big = File::create(mount.at("big.bin")).unwrap();
        big.write_all(&vec![2u8; 300_000]).unwrap();
        fs::write(mount.at("config.new"), vec![3u8; 100_000]).unwrap();
        fs::rename(mount.at("config.new"), mount.at("config")).unwrap();
        fs::write(mount.at("note.txt"), "important").unwrap();
        fs::remove_file(mount.at("old.txt")).unwrap();
        limit(&server, json!({ "bytes": 1_500_100 }));
        mount.proxy.join();
        let synced = in_time("an fsync", move || (big.sync_all(), big));
        assert_eq!(errno(synced.0), libc::EDQUOT);
        wait("what fits", || {
            server.read("/note.txt").as_deref() == Some(b"important")
                && size(&server, "/old.txt").is_none()
        });
        assert_eq!(
            server.read("/config").as_deref(),
            Some(&b"the old one"[..]),
            "a file that could not be saved took the place of one that was"
        );
        wait("the names", || {
            let named = mount.status()["not_saved"].to_string();
            named.contains("/big.bin") && named.contains("/config")
        });
        if !writeback {
            let told = mount.flush_is(LOST);
            let text = told["notice"]["text"].as_str().unwrap().to_string();
            assert!(
                text.contains("the disk is over its limit")
                    && text.contains("/big.bin")
                    && !text.contains("note.txt"),
                "{text}"
            );
            mount.read_notice(&told);
        }
        // The mount shows what the disk has.
        assert_eq!(fs::read(mount.at("config")).unwrap(), b"the old one");
        assert_eq!(
            fs::metadata(mount.at("big.bin")).unwrap().len(),
            size(&server, "/big.bin").unwrap() as u64
        );
        // Room again: the same mount saves, also to the file that lost its data.
        fs::remove_file(mount.at("a.bin")).unwrap();
        let file = mount.at("big.bin");
        in_time("a write", move || {
            fs::write(&file, vec![4u8; 400_000]).unwrap();
            File::open(&file).unwrap().sync_all().unwrap();
        });
        assert_eq!(server.read("/big.bin"), Some(vec![4u8; 400_000]));
    }
}

/// Many small files over the limit while the server is away: as many as fit are saved whole, each
/// other one is counted in the notice.
#[test]
fn many_small_files_over_the_limit() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let mount = Bay::session(&server);
    mount.proxy.cut();
    fs::create_dir(mount.at("d")).unwrap();
    for file in 0..300 {
        fs::write(mount.at(&format!("d/{file}")), vec![5u8; 10_000]).unwrap();
    }
    limit(&server, json!({ "bytes": 1_005_000 }));
    mount.proxy.join();
    let told = mount.flush_is(LOST);
    let text = told["notice"]["text"].as_str().unwrap();
    let whole = (0..300).filter(|file| size(&server, &format!("/d/{file}")) == Some(10_000));
    assert_eq!(whole.count(), 100);
    assert!(text.contains("200 "), "{text}");
    mount.read_notice(&told);
    fs::remove_dir_all(mount.at("d")).unwrap();
    fs::write(mount.at("after"), "x").unwrap();
    mount.flush_is(DONE);
    assert_eq!(size(&server, "/after"), Some(1));
}

/// The limit on files: a directory and all in it that were made too late are named, what was
/// there goes on, and deleting makes room.
#[test]
fn a_disk_out_of_inodes() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    assert!(server.put("/kept", b"1"));
    let mount = Bay::session(&server);
    mount.proxy.cut();
    fs::create_dir(mount.at("d")).unwrap();
    fs::write(mount.at("d/in"), "in").unwrap();
    fs::rename(mount.at("d/in"), mount.at("kept")).unwrap();
    limit(&server, json!({ "inodes": 2 }));
    mount.proxy.join();
    let told = mount.flush_is(LOST);
    assert!(
        told["notice"]["text"].as_str().unwrap().contains("/d"),
        "{told}"
    );
    mount.read_notice(&told);
    assert_eq!(server.read("/kept").as_deref(), Some(&b"1"[..]));
    assert_eq!(errno(File::create(mount.at("new"))), libc::EDQUOT);
    assert_eq!(errno(fs::create_dir(mount.at("dir"))), libc::EDQUOT);
    fs::write(mount.at("kept"), "changed").unwrap();
    fs::remove_file(mount.at("kept")).unwrap();
    fs::write(mount.at("new"), "new").unwrap();
    mount.flush_is(DONE);
    assert_eq!(server.read("/new").as_deref(), Some(&b"new"[..]));
}

/// Two mounts fill the disk at once: a file that was written and closed without an error is on
/// the server whole.
#[test]
fn two_mounts_fill_a_disk_at_once() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    limit(&server, json!({ "bytes": 3_000_000 }));
    let mounts = [Bay::session(&server), Bay::session(&server)];
    let fill = |mount: &Bay, name: &str| {
        let mut saved = Vec::new();
        for file in 0..100 {
            let (file, bytes) = (format!("{name}{file}"), 50_000 + file * 100);
            let written = File::create(mount.at(&file)).and_then(|mut open| {
                open.write_all(&vec![6u8; bytes])?;
                open.sync_all()
            });
            match written {
                Ok(()) => saved.push((file, bytes)),
                Err(error) => assert_eq!(error.raw_os_error(), Some(libc::EDQUOT)),
            }
        }

        saved
    };
    let saved: Vec<(String, usize)> = std::thread::scope(|scope| {
        let other = scope.spawn(|| fill(&mounts[0], "a"));
        let mine = fill(&mounts[1], "b");

        [other.join().unwrap(), mine].concat()
    });
    assert!(saved.len() > 40, "{}", saved.len());
    for (name, bytes) in saved {
        assert_eq!(size(&server, &format!("/{name}")), Some(bytes), "{name}");
    }
    for mount in &mounts {
        let (code, answer) = mount.run("flush", &[]);
        assert!([DONE, LOST].contains(&code), "{answer}");
        if code == LOST {
            mount.read_notice(&answer);
        }
        fs::remove_file(mount.at("a0"))
            .or_else(|_| fs::remove_file(mount.at("b0")))
            .unwrap();
        fs::write(mount.at("last"), "x").unwrap();
        mount.flush_is(DONE);
    }
}

/// Another mount joins while the first one holds what the disk has no room for: the first gives up
/// working alone, and from then on neither makes a name the other has.
#[test]
fn a_mount_that_was_refused_shares_the_disk() {
    if no_fuse() {
        return;
    }
    let server = nearly_full();
    let first = Bay::session(&server);
    first.proxy.cut();
    fs::write(first.at("big.bin"), vec![2u8; 400_000]).unwrap();
    limit(&server, json!({ "bytes": 1_500_100 }));
    let second = std::thread::scope(|scope| {
        let second = scope.spawn(|| Bay::session(&server));
        std::thread::sleep(Duration::from_millis(300));
        first.proxy.join();

        second.join().unwrap()
    });
    let told = first.flush_is(LOST);
    first.read_notice(&told);
    assert_eq!(first.status()["lease"], "shared");
    for round in 0..20 {
        let name = format!("one-{round}");
        let make = |mount: &Bay| {
            OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(mount.at(&name))
        };
        let made = std::thread::scope(|scope| {
            let other = scope.spawn(|| make(&first).is_ok());

            [make(&second).is_ok(), other.join().unwrap()]
        });
        assert!(made[0] != made[1], "{name}: {made:?}");
    }
}

/// Killed while it held what the disk has no room for: a loss like any other of a killed mount.
#[test]
fn a_mount_killed_before_the_refusal_tells_a_loss() {
    if no_fuse() {
        return;
    }
    let server = nearly_full();
    let mount = Bay::session(&server);
    mount.proxy.cut();
    fs::write(mount.at("big.bin"), vec![2u8; 400_000]).unwrap();
    limit(&server, json!({ "bytes": 1_500_000 }));
    mount.kill();
    mount.proxy.join();
    let (code, answer) = mount.run("down", &[]);
    assert_eq!((code, answer["lost"] == true), (LOST, true), "{answer}");
}

/// A workspace in the trash: programs get an error within seconds, the mount says why, and ends
/// at once when asked, naming what it could not save.
#[test]
fn a_deleted_workspace_hangs_nobody() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    assert!(server.put("/unread.txt", b"never read here"));
    let mut mount = Bay::foreground(&server);
    let mut late = File::create(mount.at("late.txt")).unwrap();
    late.sync_all().unwrap();
    // Gone before the change is on its way: the server lets an open connection live 5 s longer.
    mount.proxy.cut();
    late.write_all(b"late").unwrap();
    assert!(server.api("DELETE", "/v1/disks/main", None).is_some());
    mount.proxy.join();
    let (synced, late) = in_time("an fsync", move || (late.sync_all(), late));
    assert_eq!(errno(synced), libc::ENODEV);
    let unread = mount.at("unread.txt");
    let read = in_time("a read", move || fs::read(unread));
    assert_eq!(
        errno(read),
        libc::EIO,
        "the kernel's word for any failed read"
    );
    let fresh = mount.at("fresh.txt");
    let made = in_time("a create", move || fs::write(fresh, "x"));
    assert_eq!(errno(made), libc::ENODEV);
    let status = mount.status();
    let why = status["refused"].as_str().unwrap_or_default().to_string();
    assert!(why.contains("the workspace was deleted"), "{status}");
    assert!(
        status["unsaved"].to_string().contains("/late.txt"),
        "{status}"
    );
    assert!(mount.said().contains("the workspace was deleted"));
    drop(late);
    let mut child = mount.foreground.take().unwrap();
    unsafe { libc::kill(child.id() as i32, libc::SIGINT) };
    let began = Instant::now();
    let ended = in_time("Ctrl-C", move || child.wait().unwrap());
    assert!(
        began.elapsed() < Duration::from_secs(3),
        "{:?}",
        began.elapsed()
    );
    assert!(!ended.success());
    let said = mount.said();
    assert!(
        said.contains("not saved: ") && said.contains("/late.txt"),
        "{said}"
    );
}

/// The same of a mount that a program keeps in use: Ctrl-C ends it, and the program gets errors.
#[test]
fn a_deleted_workspace_lets_go_of_a_mount_in_use() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let mut mount = Bay::foreground(&server);
    let mut open = File::create(mount.at("open.txt")).unwrap();
    open.sync_all().unwrap();
    assert!(server.api("DELETE", "/v1/disks/main", None).is_some());
    wait("the mount to hear it", || {
        !mount.status()["refused"].is_null()
    });
    let mut child = mount.foreground.take().unwrap();
    unsafe { libc::kill(child.id() as i32, libc::SIGINT) };
    in_time("Ctrl-C", move || child.wait().unwrap());
    let written = in_time("a write", move || {
        open.write_all(b"x").and_then(|()| open.sync_all())
    });
    assert!(written.is_err());
}

/// Undeleted, and with a new token, the mount works on and saves what it held. Until then its
/// session commands say why nothing is saved.
#[test]
fn an_undeleted_workspace_goes_on() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let mount = Bay::session(&server);
    fs::write(mount.at("first"), "x").unwrap();
    mount.flush_is(DONE);
    mount.proxy.cut();
    fs::write(mount.at("held"), "held").unwrap();
    assert!(server.api("DELETE", "/v1/disks/main", None).is_some());
    mount.proxy.join();
    let (code, answer) = mount.run("flush", &[]);
    let why = answer["error"].as_str().unwrap();
    assert_eq!((code, answer["lost"] == true), (RETRY, false), "{answer}");
    assert!(why.contains("the workspace was deleted"), "{why}");
    let undelete = "/v1/disks/main/undelete";
    assert!(server.api("POST", undelete, None).is_some());
    // The delete refuses every token until now.
    std::thread::sleep(Duration::from_millis(1100));
    let (code, answer) = mount.run("up", &[]);
    assert_eq!((code, &answer["fresh"]), (DONE, &json!(false)), "{answer}");
    assert_eq!(mount.flush_is(DONE)["notice"], Value::Null);
    assert_eq!(server.read("/held").as_deref(), Some(&b"held"[..]));
    fs::write(mount.at("after"), "after").unwrap();
    mount.flush_is(DONE);
    assert_eq!(server.read("/after").as_deref(), Some(&b"after"[..]));
}

/// A session that was revoked never comes back: `byeol mount` says so and ends by itself.
#[test]
fn a_revoked_mount_in_the_foreground_ends() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let mut mount = Bay::foreground(&server);
    fs::write(mount.at("first"), "x").unwrap();
    let revoke = json!({ "sub": "one" });
    assert!(server.post_json("/v1/disks/main/revoke", &revoke).is_some());
    let mut child = mount.foreground.take().unwrap();
    let ended = in_time("the mount", move || child.wait().unwrap());
    assert!(!ended.success());
    let said = mount.said();
    assert!(said.contains("mount token was revoked"), "{said}");
    assert!(
        !fs::read_to_string("/proc/mounts")
            .unwrap()
            .contains(mount.point().to_str().unwrap())
    );
}

/// Every token of the disk refused, or its address: an fsync fails, and the change is saved once
/// the server lets the mount in again.
#[test]
fn a_refused_address_hangs_nobody_and_keeps_the_change() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let mount = Bay::session(&server);
    let mut file = File::create(mount.at("held")).unwrap();
    file.sync_all().unwrap();
    let allow = |ips: Value| {
        let body = json!({ "allowed_ips": ips });
        let path = "/v1/disks/main/network";
        assert!(server.send_json("PUT", path, &body).is_some());
    };
    allow(json!(["203.0.113.0/24"]));
    file.write_all(b"held").unwrap();
    let (synced, file) = in_time("an fsync", move || (file.sync_all(), file));
    assert_eq!(errno(synced), libc::EACCES);
    allow(json!([]));
    wait("the change", || size(&server, "/held") == Some(4));
    in_time("an fsync", move || file.sync_all()).unwrap();
}

/// While the server is away a lone writer goes on in the directories it knows, also with a change on
/// its way that waits for the server.
#[test]
fn a_lone_writer_goes_on_while_the_server_is_away() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let mount = Bay::session(&server);
    fs::write(mount.at("first"), "x").unwrap();
    mount.flush_is(DONE);
    mount.proxy.cut();
    fs::write(mount.at("held"), "held").unwrap();
    // By now the mount tries to send it.
    std::thread::sleep(Duration::from_secs(2));
    let point = mount.point();
    in_time("a create", move || {
        fs::create_dir(point.join("dir")).unwrap();
        fs::write(point.join("dir/new"), "new").unwrap();
        fs::rename(point.join("dir/new"), point.join("first")).unwrap();
        fs::remove_file(point.join("held")).unwrap();
    });
    mount.proxy.join();
    mount.flush_is(DONE);
    assert_eq!(server.read("/first").as_deref(), Some(&b"new"[..]));
    assert!(size(&server, "/held").is_none());
}

/// A server that does not answer is no refusal: an fsync waits for it and then succeeds.
#[test]
fn a_server_that_is_away_is_waited_for() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let mount = Bay::session(&server);
    let mut file = File::create(mount.at("held")).unwrap();
    mount.flush_is(DONE);
    mount.proxy.cut();
    file.write_all(b"held").unwrap();
    let (done, synced) = std::sync::mpsc::channel();
    std::thread::spawn(move || done.send(file.sync_all()));
    assert!(synced.recv_timeout(Duration::from_secs(12)).is_err());
    assert_eq!(mount.status()["refused"], Value::Null);
    mount.proxy.join();
    synced.recv_timeout(SAYS_NO).unwrap().unwrap();
    assert_eq!(size(&server, "/held"), Some(4));
}

fn freeze(server: &Server, frozen: bool) {
    let body = json!({ "immutable": frozen });
    assert!(server.send_json("PATCH", "/v1/disks/main", &body).is_some());
}

/// While the disk is immutable every mount that may write refuses each change with EROFS when it is
/// made, whether it was there before or came meanwhile, and writes on by itself afterwards.
#[test]
fn a_frozen_disk_is_written_again_after_the_thaw() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    assert!(server.put("/file", b"0"));
    let before = Bay::session(&server);
    fs::write(before.at("early"), "x").unwrap();
    freeze(&server, true);
    let meanwhile = Bay::session(&server);
    let pids = [&before, &meanwhile].map(|mount| mount.status()["client_id"].clone());
    for mount in [&before, &meanwhile] {
        wait("the freeze", || mount.status()["frozen"] == true);
        assert_eq!(fs::read(mount.at("file")).unwrap(), b"0");
        assert_eq!(errno(fs::write(mount.at("new"), "x")), libc::EROFS);
        let grown = OpenOptions::new().append(true).open(mount.at("file"));
        assert_eq!(errno(grown.unwrap().write_all(b"1")), libc::EROFS);
        assert_eq!(errno(fs::remove_file(mount.at("file"))), libc::EROFS);
        assert_eq!(errno(fs::create_dir(mount.at("dir"))), libc::EROFS);
        let status = mount.status();
        assert_eq!(status["read_only"], false, "{status}");
        assert_eq!(mount.flush_is(DONE)["notice"], Value::Null);
        let (code, answer) = mount.run("up", &[]);
        assert_eq!((code, &answer["fresh"]), (DONE, &json!(false)), "{answer}");
    }
    freeze(&server, false);
    for (name, mount) in [("a", &before), ("b", &meanwhile)] {
        wait("the thaw", || fs::write(mount.at(name), name).is_ok());
        mount.flush_is(DONE);
        assert_eq!(
            server.read(&format!("/{name}")).as_deref(),
            Some(name.as_bytes())
        );
    }
    let after = [&before, &meanwhile].map(|mount| mount.status()["client_id"].clone());
    assert_eq!(pids, after, "a mount was made again");
}

/// A change answered just before the freeze reached the mount is kept, and saved after the thaw.
#[test]
fn a_change_made_as_the_disk_froze_is_saved_after_the_thaw() {
    if no_fuse() {
        return;
    }
    let server = Server::start(false);
    let mount = Bay::session(&server);
    fs::write(mount.at("first"), "x").unwrap();
    mount.flush_is(DONE);
    mount.proxy.cut();
    fs::write(mount.at("held"), "held").unwrap();
    // The server waits a while for the writer that is away, then freezes without it.
    let frozen = json!({ "immutable": true });
    wait("the freeze", || {
        server
            .send_json("PATCH", "/v1/disks/main", &frozen)
            .is_some()
    });
    mount.proxy.join();
    wait("the mount to hear it", || mount.status()["frozen"] == true);
    let status = mount.status();
    assert!(status["unsaved"].to_string().contains("/held"), "{status}");
    let (code, answer) = mount.run("flush", &["--timeout", "2"]);
    assert_eq!((code, answer["lost"] == true), (RETRY, false), "{answer}");
    freeze(&server, false);
    wait("the change", || {
        server.read("/held").as_deref() == Some(b"held")
    });
    assert_eq!(mount.flush_is(DONE)["notice"], Value::Null);
}

/// Two bytes of room are left, and the disk holds what `files` say.
fn full_with(files: &[(&str, &[u8])]) -> Server {
    let server = Server::start(false);
    for (name, bytes) in files {
        assert!(server.put(name, bytes));
    }

    server
}

/// Lets nothing more in than is there and `room`.
fn fill_up(server: &Server, room: u64) {
    let held = main_disk(server, "GET", "")["bytes"].as_u64().unwrap();
    limit(server, json!({ "bytes": held + room }));
}

/// Swaps two names, as `mv --exchange` does.
fn exchange(a: &Path, b: &Path) {
    let name = |path: &Path| std::ffi::CString::new(path.to_str().unwrap()).unwrap();
    let (a, b) = (name(a), name(b));
    let done =
        unsafe { libc::renameat2(libc::AT_FDCWD, a.as_ptr(), libc::AT_FDCWD, b.as_ptr(), 2) };
    assert_eq!(done, 0, "{}", std::io::Error::last_os_error());
}

/// Y1: what came after a rename that was refused acts on the files it was meant for, or not at all.
#[test]
fn y1_a_change_after_a_refused_one_hits_no_other_file() {
    if no_fuse() {
        return;
    }
    let server = full_with(&[("/victim", b"whole"), ("/temp", b"")]);
    let mount = Bay::session(&server);
    mount.proxy.cut();
    fs::write(mount.at("temp"), vec![1u8; 300_000]).unwrap();
    fs::rename(mount.at("temp"), mount.at("victim")).unwrap();
    fs::hard_link(mount.at("victim"), mount.at("keep")).unwrap();
    fs::remove_file(mount.at("victim")).unwrap();
    fill_up(&server, 2);
    mount.proxy.join();
    let told = mount.flush_is(LOST);
    let text = told["notice"]["text"].as_str().unwrap();
    assert_eq!(
        server.read("/victim").as_deref(),
        Some(&b"whole"[..]),
        "{text}"
    );
    assert!(text.contains("/keep") && text.contains("/victim"), "{text}");
}

/// Z2: two saves by rename in one interval, near the limit: the old file or a new one is there.
#[test]
fn z2_two_saves_near_the_limit_leave_one_version() {
    if no_fuse() {
        return;
    }
    let server = full_with(&[("/state", b"version 0")]);
    let mount = Bay::session(&server);
    mount.proxy.cut();
    for version in 1..3 {
        fs::write(mount.at("tmp"), vec![b'0' + version; 200_000]).unwrap();
        fs::rename(mount.at("tmp"), mount.at("state")).unwrap();
    }
    fill_up(&server, 2);
    mount.proxy.join();
    mount.flush_is(LOST);
    assert_eq!(server.read("/state").as_deref(), Some(&b"version 0"[..]));
}

/// Z2 without a full disk: killed after any commit, an atomic save leaves the old or a new version.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn z2_a_kill_between_commits_leaves_one_version() {
    if no_fuse() {
        return;
    }
    let server = full_with(&[("/state", b"version 0"), ("/pad", b"")]);
    let mut mount = Bay::new(&server);
    mount.fault = Some("die-after-data");
    let (code, answer) = mount.run("up", &[]);
    assert_eq!(code, DONE, "{answer}");
    mount.list();
    mount.proxy.cut();
    let save = |bytes: &[u8]| {
        fs::write(mount.at("tmp"), bytes).unwrap();
        fs::rename(mount.at("tmp"), mount.at("state")).unwrap();
    };
    save(b"version 1");
    // More than one commit holds.
    save(&b"version 2".repeat(20 << 17));
    mount.proxy.join();
    wait("the mount to die", || {
        mount.run("status", &[]).1["state"] == "dead"
    });
    let state = server.read("/state").unwrap();
    assert!(state.starts_with(b"version"), "{} bytes", state.len());
}

/// Z1: beside another mount a rename goes to the server at once, after what was kept back: refused
/// data stops it there too.
#[test]
fn z1_a_shared_mount_replaces_nothing_with_a_file_that_misses_data() {
    if no_fuse() {
        return;
    }
    let server = full_with(&[("/config", b"the old one")]);
    let (mount, _other) = (Bay::session(&server), Bay::session(&server));
    wait("two writers", || mount.status()["lease"] == "shared");
    for round in 0..8 {
        let mut file = File::create(mount.at("new")).unwrap();
        limit(&server, json!({}));
        // The mount hears of it with its next pull.
        std::thread::sleep(Duration::from_millis(1200));
        mount.proxy.cut();
        // More than one commit holds, so the rename goes out as one of its own.
        file.write_all(&vec![1u8; 18 << 20]).unwrap();
        fill_up(&server, 2);
        let (from, to) = (mount.at("new"), mount.at("config"));
        let moved = std::thread::spawn(move || fs::rename(from, to));
        std::thread::sleep(Duration::from_millis(round * 150));
        mount.proxy.join();
        let moved = moved.join().unwrap();
        let config = server.read("/config").unwrap();
        assert!(
            config == b"the old one",
            "{} bytes, {moved:?}",
            config.len()
        );
        assert!(moved.is_err());
        drop(file);
        let _ = fs::remove_file(mount.at("new"));
    }
}

/// W2: a file that misses data takes no other's place however often it is asked, until it was
/// written anew.
#[test]
fn w2_a_file_that_misses_data_never_replaces_another() {
    if no_fuse() {
        return;
    }
    let server = full_with(&[("/config", b"the old one")]);
    let mount = Bay::session(&server);
    mount.proxy.cut();
    let mut file = File::create(mount.at("new")).unwrap();
    file.write_all(&vec![1u8; 300_000]).unwrap();
    fill_up(&server, 100);
    mount.proxy.join();
    let (synced, file) = in_time("an fsync", move || (file.sync_all(), file));
    assert_eq!(errno(synced), libc::EDQUOT);
    drop(file);
    for _ in 0..3 {
        assert_eq!(
            errno(fs::rename(mount.at("new"), mount.at("config"))),
            libc::EDQUOT
        );
    }
    assert_eq!(server.read("/config").as_deref(), Some(&b"the old one"[..]));
    fs::write(mount.at("new"), "a new one").unwrap();
    fs::rename(mount.at("new"), mount.at("config")).unwrap();
    let told = mount.flush_is(LOST);
    mount.read_notice(&told);
    assert_eq!(server.read("/config").as_deref(), Some(&b"a new one"[..]));
}

/// Y5: emptying the file through one descriptor does not take back what another one is owed.
#[test]
fn y5_a_truncate_elsewhere_clears_no_error() {
    if no_fuse() {
        return;
    }
    let server = full_with(&[("/file", b"")]);
    let mount = Bay::session(&server);
    mount.proxy.cut();
    let mut a = File::create(mount.at("file")).unwrap();
    a.write_all(&vec![1u8; 300_000]).unwrap();
    fill_up(&server, 100);
    mount.proxy.join();
    let told = mount.flush_is(LOST);
    mount.read_notice(&told);
    fs::write(mount.at("file"), "short").unwrap();
    let (synced, a) = in_time("an fsync", move || (a.sync_all(), a));
    assert_eq!(errno(synced), libc::EDQUOT);
    drop(a);
    mount.flush_is(DONE);
    assert_eq!(server.read("/file").as_deref(), Some(&b"short"[..]));
}

/// A save by rename whose new file was refused: an fsync of the name hears of it, though the old file
/// that is still there is whole.
#[test]
fn an_fsync_of_the_name_hears_of_a_refused_save() {
    if no_fuse() {
        return;
    }
    let server = full_with(&[("/file", b"old")]);
    let mount = Bay::session(&server);
    mount.proxy.cut();
    // Alone the save would fit: it makes one file and removes one.
    fs::write(mount.at("other"), "new").unwrap();
    fs::write(mount.at("tmp"), "new").unwrap();
    fs::rename(mount.at("tmp"), mount.at("file")).unwrap();
    let inodes = main_disk(&server, "GET", "")["inodes"].as_u64().unwrap();
    limit(&server, json!({ "inodes": inodes }));
    mount.proxy.join();
    let told = mount.flush_is(LOST);
    mount.read_notice(&told);
    let sync = |path: PathBuf| in_time("an fsync", move || File::open(path)?.sync_all());
    assert_eq!(errno(sync(mount.at("file"))), libc::EDQUOT);
    sync(mount.at("file")).unwrap();
    assert_eq!(fs::read(mount.at("file")).unwrap(), b"old");
    assert_eq!(server.read("/file").as_deref(), Some(&b"old"[..]));

    // The same of a file that the save was to replace before the server ever saw it.
    limit(&server, json!({}));
    wait("room", || fs::write(mount.at("warm"), "up").is_ok());
    mount.flush_is(DONE);
    mount.proxy.cut();
    fs::write(mount.at("twice"), vec![1u8; 60_000]).unwrap();
    fs::write(mount.at("tmp"), vec![2u8; 60_000]).unwrap();
    fs::rename(mount.at("tmp"), mount.at("twice")).unwrap();
    fill_up(&server, 0);
    mount.proxy.join();
    let told = mount.flush_is(LOST);
    mount.read_notice(&told);
    assert_eq!(size(&server, "/twice"), Some(0));
    assert_eq!(errno(sync(mount.at("twice"))), libc::EDQUOT);
}

/// The close of a copy of the open file, such as every child process makes as it starts, does not take
/// the error that is owed: nobody looks at it.
#[test]
fn a_childs_close_takes_no_error() {
    if no_fuse() {
        return;
    }
    let server = full_with(&[("/file", b"")]);
    let mount = Bay::session(&server);
    mount.proxy.cut();
    let mut file = File::create(mount.at("file")).unwrap();
    file.write_all(&vec![1u8; 300_000]).unwrap();
    fill_up(&server, 100);
    mount.proxy.join();
    let told = mount.flush_is(LOST);
    mount.read_notice(&told);
    drop(file.try_clone().unwrap());
    let sync = |path: PathBuf| in_time("an fsync", move || File::open(path)?.sync_all());
    assert_eq!(errno(sync(mount.at("file"))), libc::EDQUOT);
    sync(mount.at("file")).unwrap();
    let (synced, file) = in_time("an fsync", move || (file.sync_all(), file));
    assert_eq!(errno(synced), libc::EDQUOT);
    drop(file);
}

/// Z8: a truncate that takes no room is saved, also behind data that was refused.
#[test]
fn z8_a_cut_behind_refused_data_is_saved() {
    if no_fuse() {
        return;
    }
    let server = full_with(&[("/file", b"0123456789")]);
    let mount = Bay::session(&server);
    mount.proxy.cut();
    let mut file = OpenOptions::new()
        .append(true)
        .open(mount.at("file"))
        .unwrap();
    file.write_all(&vec![1u8; 300_000]).unwrap();
    // On its way as a change of its own.
    std::thread::sleep(Duration::from_millis(1500));
    file.set_len(5).unwrap();
    fill_up(&server, 2);
    mount.proxy.join();
    let (code, answer) = mount.run("flush", &[]);
    assert!([DONE, LOST].contains(&code), "{answer}");
    assert_eq!(server.read("/file").as_deref(), Some(&b"01234"[..]));
}

/// Z9: swapped with a file that could not be saved, and the other one deleted: the old one is kept.
#[test]
fn z9_an_exchange_with_a_refused_file_harms_nothing() {
    if no_fuse() {
        return;
    }
    let server = full_with(&[("/state", b"the old one")]);
    let mount = Bay::session(&server);
    mount.proxy.cut();
    fs::write(mount.at("tmp"), vec![1u8; 300_000]).unwrap();
    exchange(&mount.at("tmp"), &mount.at("state"));
    fs::remove_file(mount.at("tmp")).unwrap();
    fill_up(&server, 2);
    mount.proxy.join();
    let told = mount.flush_is(LOST);
    let old = |name: &str| server.read(name).as_deref() == Some(b"the old one");
    assert!(old("/state") || old("/tmp"), "{told}");
}

/// Z10, Z11 and W9: a file whose create was refused is no file: its handle takes no write, its
/// directory's fsync fails once, and a file that gets its number is another one.
#[test]
fn z10_w9_a_handle_of_a_refused_file_writes_nowhere() {
    if no_fuse() {
        return;
    }
    let server = full_with(&[("/kept", b"1")]);
    let mount = Bay::session(&server);
    let dir = File::open(mount.point()).unwrap();
    mount.proxy.cut();
    let mut mine = File::create(mount.at("mine")).unwrap();
    let ino = std::os::unix::fs::MetadataExt::ino(&mine.metadata().unwrap());
    limit(&server, json!({ "inodes": 2 }));
    mount.proxy.join();
    let told = mount.flush_is(LOST);
    mount.read_notice(&told);
    let synced = in_time("an fsync of the folder", move || dir.sync_all());
    limit(&server, json!({}));
    // The next numbers go to other files.
    for file in 0..5 {
        assert!(server.put(&format!("/other-{file}"), b"of someone else"));
    }
    let same = |name: &str| {
        let files = server
            .api("GET", "/v1/disks/main/files", Some("/"))
            .unwrap();
        let files: Value = serde_json::from_slice(&files).unwrap();
        let mut files = files["files"].as_array().unwrap().iter();

        files.any(|file| file["name"] == name && file["ino"] == ino)
    };
    println!(
        "the number {ino} is of: {:?}",
        (0..5).find(|file| same(&format!("other-{file}")))
    );
    wait("the other files", || {
        fs::read_dir(mount.point()).unwrap().count() == 6
    });
    let written = in_time("a write", move || {
        let written = mine.write_all(b"MINE");
        (written, mine.set_len(1), mine.sync_all())
    });
    let _ = mount.run("flush", &[]);
    for file in 0..5 {
        let name = format!("/other-{file}");
        assert_eq!(
            server.read(&name).as_deref(),
            Some(&b"of someone else"[..]),
            "{name}"
        );
    }
    assert!(written.0.is_err(), "the write says ok");
    assert!(written.1.is_err() && written.2.is_err());
    assert_eq!(errno(synced), libc::EDQUOT);
}

/// Z4: attributes over the server's limit are refused when they are set, and hold nothing up.
#[test]
fn z4_too_many_attributes_hold_nothing_up() {
    if no_fuse() {
        return;
    }
    let server = full_with(&[("/file", b"1")]);
    let mount = Bay::foreground_with(&server, &["--xattrs"]);
    let path = std::ffi::CString::new(mount.at("file").to_str().unwrap()).unwrap();
    let set = |name: &str, bytes: usize| {
        let (name, value) = (std::ffi::CString::new(name).unwrap(), vec![1u8; bytes]);
        let set = unsafe {
            libc::setxattr(
                path.as_ptr(),
                name.as_ptr(),
                value.as_ptr().cast(),
                bytes,
                0,
            )
        };

        (set == 0)
            .then_some(())
            .ok_or_else(std::io::Error::last_os_error)
    };
    set("user.a", 40_000).unwrap();
    let second = set("user.b", 40_000);
    fs::write(mount.at("after"), "x").unwrap();
    wait("the next file", || size(&server, "/after") == Some(1));
    assert_eq!(errno(second), libc::ENOSPC);
}

/// Z5: a write held back because too much is unsent gets an answer when the workspace is deleted.
#[test]
fn z5_a_parked_write_hears_of_the_delete() {
    if no_fuse() {
        return;
    }
    let server = full_with(&[("/file", b"1")]);
    let mount = Bay::foreground_with(
        &server,
        &["--max-dirty-bytes", "100000", "--no-writeback-cache"],
    );
    mount.proxy.cut();
    let file = mount.at("big");
    let (done, written) = std::sync::mpsc::channel();
    std::thread::spawn(move || done.send(fs::write(file, vec![1u8; 300_000])));
    assert!(written.recv_timeout(Duration::from_secs(1)).is_err());
    assert!(server.api("DELETE", "/v1/disks/main", None).is_some());
    mount.proxy.join();
    let answer = written.recv_timeout(SAYS_NO).expect("the write hangs");
    assert!(answer.is_err());
}

/// W3: killed right after the refusal, before the mount has sorted itself out: the files are named.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn w3_a_kill_after_the_refusal_still_names_the_files() {
    if no_fuse() {
        return;
    }
    let server = full_with(&[("/file", b"1")]);
    let mut mount = Bay::new(&server);
    mount.fault = Some("die-in-mend");
    let (code, answer) = mount.run("up", &[]);
    assert_eq!(code, DONE, "{answer}");
    mount.list();
    mount.proxy.cut();
    fs::write(mount.at("big.bin"), vec![1u8; 300_000]).unwrap();
    fill_up(&server, 2);
    mount.proxy.join();
    wait("the mount to die", || {
        mount.run("status", &[]).1["state"] == "dead"
    });
    let told = mount.run("status", &[]).1["notice"].to_string();
    assert!(told.contains("/big.bin"), "{told}");
}

/// W5: many saves behind a refusal, 20 ms from the server, are sorted out in seconds.
#[test]
fn w5_a_long_queue_is_sorted_out_soon() {
    if no_fuse() {
        return;
    }
    let server = full_with(&[("/f0", b"old")]);
    let mount = Bay::session(&server);
    mount.proxy.cut();
    for file in 0..300 {
        fs::write(mount.at("tmp"), vec![1u8; 10_000]).unwrap();
        fs::rename(mount.at("tmp"), mount.at(&format!("f{file}"))).unwrap();
    }
    fill_up(&server, 100_000);
    mount.proxy.slow(Duration::from_millis(10));
    mount.proxy.join();
    let began = Instant::now();
    let (code, answer) = mount.run("flush", &["--timeout", "60"]);
    assert_eq!(code, LOST, "{answer}");
    assert!(
        began.elapsed() < Duration::from_secs(8),
        "{:?}",
        began.elapsed()
    );
    assert!(
        server
            .read("/f0")
            .is_some_and(|f0| f0 == b"old" || f0.len() == 10_000)
    );
}

/// Y7: a write that fails half-way in a full cache leaves what was answered before as it was.
#[test]
fn y7_a_full_cache_overwrites_nothing_it_answered() {
    if no_fuse() {
        return;
    }
    let server = full_with(&[("/file", b"")]);
    // Stands in for a full cache: no file of the mount may grow past 300,000 bytes.
    let mount = Bay::capped(&server, 300_000);
    let mut file = OpenOptions::new()
        .write(true)
        .open(mount.at("file"))
        .unwrap();
    file.write_all(&vec![1u8; 250_000]).unwrap();
    mount.proxy.cut();
    std::os::unix::fs::FileExt::write_all_at(&file, &vec![2u8; 250_000], 0).unwrap();
    let over = std::os::unix::fs::FileExt::write_all_at(&file, &vec![3u8; 131_072], 196_608);
    assert!(over.is_err());
    let read = fs::read(mount.at("file")).unwrap();
    mount.proxy.join();
    wait("the file", || {
        server
            .read("/file")
            .is_some_and(|file| file.first() == Some(&2))
    });
    let _ = in_time("an fsync", move || file.sync_all());
    let saved = server.read("/file").unwrap();
    assert!(
        saved == vec![2u8; 250_000],
        "{:?}",
        saved.iter().filter(|b| **b == 3).count()
    );
    assert!(read == vec![2u8; 250_000]);
}

/// W12: a mount asked to end while a program uses it goes on for a new token.
#[test]
fn w12_an_expired_token_ends_no_mount_that_still_holds_changes() {
    if no_fuse() {
        return;
    }
    let server = full_with(&[("/file", b"1")]);
    let token = |exp: u64| server.token_for("one", exp);
    let mut mount = Bay::new(&server);
    let file = mount.dir.path().join("token");
    fs::write(&file, token(far())).unwrap();
    mount.mount(&["--token-file", file.to_str().unwrap()], None);
    let mut open = File::create(mount.at("held")).unwrap();
    open.sync_all().unwrap();
    mount.proxy.cut();
    open.write_all(b"held").unwrap();
    fs::write(&file, token(byeol::proto::unix_now() - 1)).unwrap();
    let mut child = mount.foreground.take().unwrap();
    unsafe { libc::kill(child.id() as i32, libc::SIGINT) };
    mount.proxy.join();
    // An expired token stands as a no after 30 s.
    std::thread::sleep(Duration::from_secs(34));
    assert!(child.try_wait().unwrap().is_none(), "{}", mount.said());
    fs::write(&file, token(far())).unwrap();
    wait("the change", || size(&server, "/held") == Some(4));
    drop(open);
    in_time("the end", move || child.wait().unwrap());
}
