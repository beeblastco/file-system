//! Several `file-system mount`s of one disk against the real `file-system serve`: what each sees of
//! the others, who holds the whole lease, and what a lost holder leaves behind. Needs /dev/fuse,
//! fusermount3, curl and git. Set FILE_SYSTEM_TEST_REPO to a git repository to share that one
//! instead of a small one made here. The stress tests are ignored by default: run them with
//! `cargo test --test shared_mounts -- --ignored --nocapture`.

mod support;

use std::collections::BTreeMap;
use std::fs::{self, File, OpenOptions};
use std::io::{ErrorKind, Read, Write};
use std::os::fd::{AsRawFd, IntoRawFd};
use std::os::unix::fs::{FileExt, MetadataExt};
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{Sender, channel};
use std::sync::{Barrier, Mutex};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};
use support::{Mount, Server, digest, manifest, set_mtime, try_manifest};

/// Opens a file, waits for the end of its input, writes to it, has a child process close its copy, and
/// says what its own close answers.
const WRITES_LATE: &str = "import os, sys
file = os.open(sys.argv[1], os.O_WRONLY)
os.write(1, b'open\\n')
sys.stdin.read()
os.write(file, b'late')
child = os.fork()
if child == 0:
    os._exit(0)
os.waitpid(child, 0)
try:
    os.close(file)
    print('closed: 0')
except OSError as error:
    print('closed:', error.errno)";
/// How long one mount may take to show what another did.
const SEEN_WITHIN: Duration = Duration::from_secs(2);
const STRESS: Duration = Duration::from_secs(30);

/// A read-only shared mapping of the start of a file, unmapped when dropped.
struct Mapping {
    at: *mut libc::c_void,
    len: usize,
}

/// One write of the writer loop in the restore test: which file, when, and the errno it got.
struct Round {
    index: u64,
    started: Instant,
    ended: Instant,
    result: Result<(), i32>,
}

impl Mapping {
    fn new(file: &File, len: usize) -> Mapping {
        let (prot, flags, fd) = (libc::PROT_READ, libc::MAP_SHARED, file.as_raw_fd());
        let at = unsafe { libc::mmap(std::ptr::null_mut(), len, prot, flags, fd, 0) };
        assert_ne!(
            at,
            libc::MAP_FAILED,
            "mmap: {}",
            std::io::Error::last_os_error()
        );

        Mapping { at: at, len: len }
    }

    /// The mapped bytes. A page the kernel cannot fill kills the process with SIGBUS.
    fn bytes(&self) -> &[u8] {
        unsafe { std::slice::from_raw_parts(self.at as *const u8, self.len) }
    }
}

impl Drop for Mapping {
    fn drop(&mut self) {
        unsafe { libc::munmap(self.at, self.len) };
    }
}

/// Waits until both mounts list the same tree and returns how long that took. Panics with
/// the lines that differ after `limit`.
fn agree(a: &Path, b: &Path, limit: Duration) -> Duration {
    let started = Instant::now();
    loop {
        let on_a = try_manifest(a).unwrap_or_else(|error| format!("{error}\n"));
        let on_b = try_manifest(b).unwrap_or_else(|error| format!("{error} \n"));
        if on_a == on_b {
            return started.elapsed();
        }
        if started.elapsed() > limit {
            let only = |mine: &str, theirs: &str| -> Vec<String> {
                let lines = mine
                    .lines()
                    .filter(|line| !theirs.lines().any(|other| other == *line));
                lines.map(str::to_string).collect()
            };
            panic!(
                "the mounts differ.\nonly on the first: {:#?}\nonly on the second: {:#?}",
                only(&on_a, &on_b),
                only(&on_b, &on_a)
            );
        }
        std::thread::sleep(Duration::from_millis(50));
    }
}

/// Waits until `check` holds and returns how long that took. Panics after `limit`.
fn eventually(what: &str, limit: Duration, check: impl Fn() -> bool) -> Duration {
    let started = Instant::now();
    while !check() {
        assert!(started.elapsed() < limit, "{what}: not within {limit:?}");
        std::thread::sleep(Duration::from_millis(10));
    }

    started.elapsed()
}

fn git(dir: &Path, args: &[&str]) -> String {
    let output = Command::new("git")
        .arg("-C")
        .arg(dir)
        .args([
            "-c",
            "user.name=file-system",
            "-c",
            "user.email=file-system@example.com",
        ])
        .args(args)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "git {args:?} in {}: {}",
        dir.display(),
        String::from_utf8_lossy(&output.stderr)
    );

    String::from_utf8_lossy(&output.stdout).into_owned()
}

/// Runs git in `dir`. False when another git holds `index.lock`; any other failure, and git
/// dying of a signal, fails the test.
fn git_try(dir: &Path, args: &[&str]) -> bool {
    let output = Command::new("git")
        .arg("-C")
        .arg(dir)
        .args(args)
        .output()
        .unwrap();
    let said = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.signal().is_none(),
        "git {args:?} in {} died of signal {:?}: {said}",
        dir.display(),
        output.status.signal()
    );
    assert!(
        output.status.success() || said.contains("index.lock"),
        "git {args:?} in {}: {said}",
        dir.display()
    );

    output.status.success()
}

/// One writer of the stress test: files of its own in `own`, and a fight over a few names in
/// `shared`. Returns the files in `own` that it wrote, closed and left in place, with their
/// content.
fn hammer(root: &Path, own: &str, seed: u64, stop: &AtomicBool) -> BTreeMap<String, Vec<u8>> {
    let mut kept = BTreeMap::new();
    let mut round = seed;
    fs::create_dir_all(root.join(own)).unwrap();
    let _ = fs::create_dir(root.join("shared"));
    while !stop.load(Ordering::Relaxed) {
        round += 1;
        let name = format!("{own}/file-{}", round % 40);
        let body = format!("{own} round {round} ").repeat(1 + (round % 500) as usize);
        let temp = format!("{own}/temp-{round}");
        let mut file = File::create(root.join(&temp)).unwrap();
        file.write_all(body.as_bytes()).unwrap();
        if round.is_multiple_of(5) {
            file.sync_all().unwrap();
        }
        drop(file);
        fs::rename(root.join(&temp), root.join(&name)).unwrap();
        kept.insert(format!("/{name}"), body.into_bytes());
        if round.is_multiple_of(7) {
            let gone = format!("{own}/file-{}", (round / 7) % 40);
            if fs::remove_file(root.join(&gone)).is_ok() {
                kept.remove(&format!("/{gone}"));
            }
        }

        let contested = root.join(format!("shared/name-{}", round % 6));
        let _ = match round % 4 {
            0 => fs::write(&contested, format!("{own} was here in round {round}")),
            1 => fs::rename(
                &contested,
                root.join(format!("shared/name-{}", (round + 1) % 6)),
            ),
            2 => fs::remove_file(&contested),
            _ => fs::create_dir(root.join(format!("shared/dir-{}", round % 3)))
                .or_else(|_| fs::remove_dir(root.join(format!("shared/dir-{}", round % 3)))),
        };
    }

    kept
}

/// Writes `body` to `path` and keeps the file open on a thread with a file table of its own, so
/// a process the test starts meanwhile does not close it at exec, which waits for the mount.
/// The thread closes it when told and returns the errno of that close, None when it worked.
fn hold_open(path: PathBuf, body: &'static str) -> (Sender<()>, JoinHandle<Option<i32>>) {
    let (ready, opened) = channel();
    let (close, told) = channel::<()>();
    let holder = std::thread::spawn(move || {
        let unshared = unsafe { libc::close_range(3, u32::MAX, libc::CLOSE_RANGE_UNSHARE as i32) };
        assert_eq!(
            unshared,
            0,
            "close_range: {}",
            std::io::Error::last_os_error()
        );
        let file = File::create(&path).unwrap();
        fs::write(&path, body).unwrap();
        ready.send(()).unwrap();
        let _ = told.recv();
        let closed = unsafe { libc::close(file.into_raw_fd()) };

        errno(match closed {
            0 => Ok(()),
            _ => Err(std::io::Error::last_os_error()),
        })
    });
    opened.recv().unwrap();

    (close, holder)
}

/// The errno of a failed file operation, None when it worked.
fn errno<T>(result: std::io::Result<T>) -> Option<i32> {
    result.err().map(|error| error.raw_os_error().unwrap_or(0))
}

/// True for a file of the writer loop from round `cut` on.
fn is_late(path: &str, cut: u64) -> bool {
    path.strip_prefix("/loop/")
        .and_then(|name| name.parse::<u64>().ok())
        .is_some_and(|index| index >= cut)
}

fn loop_body(index: u64) -> String {
    format!("loop round {index}\n").repeat(1 + (index % 50) as usize)
}

fn read(path: PathBuf) -> String {
    fs::read_to_string(path).unwrap_or_default()
}

/// The repository the git tests put on a mount: `FILE_SYSTEM_TEST_REPO`, or a small one made in
/// `scratch` with two commits.
fn source_repo(scratch: &Path) -> PathBuf {
    if let Ok(repo) = std::env::var("FILE_SYSTEM_TEST_REPO") {
        return PathBuf::from(repo);
    }
    let source = scratch.join("source");
    fs::create_dir_all(source.join("src/deep")).unwrap();
    git(&source, &["init", "-q", "-b", "main"]);
    for index in 0..200 {
        let body = format!("line {index}\n").repeat(1 + index % 50);
        fs::write(source.join(format!("src/deep/file-{index}.txt")), body).unwrap();
    }
    git(&source, &["add", "."]);
    git(&source, &["commit", "-q", "-m", "first"]);
    fs::write(source.join("README"), "second commit").unwrap();
    git(&source, &["add", "."]);
    git(&source, &["commit", "-q", "-m", "second"]);

    source
}

/// Writes `dir/<n>` for n = 0, 1, ... until `stop`, and notes how each write went.
fn write_loop(dir: &Path, stop: &AtomicBool, rounds: &Mutex<Vec<Round>>) {
    let mut index = 0;
    while !stop.load(Ordering::Relaxed) {
        let started = Instant::now();
        let result = fs::write(dir.join(index.to_string()), loop_body(index));
        let round = Round {
            index: index,
            started: started,
            ended: Instant::now(),
            result: result.map_err(|error| error.raw_os_error().unwrap_or(0)),
        };
        rounds.lock().unwrap().push(round);
        index += 1;
        std::thread::sleep(Duration::from_millis(25));
    }
}

/// A mount and the API append to one log in turns. The API appends at the end the server has,
/// after what the mount appended and closed, and after what it kept back while it held the
/// whole lease; the mount's next append follows the API's line once it sees it. No line is lost.
#[test]
fn api_appends_after_what_a_mount_appended() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let mount = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let log = mount.path().join("app.log");
    let mut expected = String::new();
    for round in 0..20 {
        let line = format!("mount {round:02}\n");
        let mut file = OpenOptions::new()
            .create(true)
            .append(true)
            .open(&log)
            .unwrap();
        file.write_all(line.as_bytes()).unwrap();
        drop(file);
        expected.push_str(&line);
        let line = format!("api {round:02}\n");
        assert!(server.append("/app.log", line.as_bytes()));
        expected.push_str(&line);
        eventually("the API line on the mount", SEEN_WITHIN, || {
            read(log.clone()) == expected
        });
    }
    assert_eq!(
        server.api("GET", "/v1/disks/main/file", Some("/app.log")),
        Some(expected.into_bytes())
    );
    assert!(mount.stop().0);
}

/// Two mounts append 1,000 lines each to one file with O_APPEND, at once: every line lands
/// whole, none overwrites another, and each mount's lines keep their order.
#[test]
fn appends_from_two_mounts_keep_every_line() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let first = Mount::start(&server.mounts, &server.token(), &["--no-writeback-cache"]).unwrap();
    fs::write(first.path().join("shared.log"), "").unwrap();
    let second = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let start = Barrier::new(2);
    std::thread::scope(|scope| {
        for (mount, name) in [(&first, "a"), (&second, "b")] {
            let start = &start;
            scope.spawn(move || {
                let mut file = OpenOptions::new()
                    .append(true)
                    .open(mount.path().join("shared.log"))
                    .unwrap();
                start.wait();
                for line in 0..1000 {
                    file.write_all(format!("mount {name} line {line:04}\n").as_bytes())
                        .unwrap();
                    if line % 100 == 99 {
                        file.sync_data().unwrap();
                    }
                }
            });
        }
    });
    let body = server
        .api("GET", "/v1/disks/main/file", Some("/shared.log"))
        .unwrap();
    let body = String::from_utf8(body).unwrap();
    let lines: Vec<&str> = body.lines().collect();
    assert_eq!(lines.len(), 2000, "{body}");
    for name in ["a", "b"] {
        let own: Vec<String> = lines
            .iter()
            .filter(|line| line.starts_with(&format!("mount {name} ")))
            .map(|line| line.to_string())
            .collect();
        let expected: Vec<String> = (0..1000)
            .map(|line| format!("mount {name} line {line:04}"))
            .collect();
        assert_eq!(own, expected);
    }
    for mount in [&first, &second] {
        eventually("every line on both mounts", SEEN_WITHIN, || {
            read(mount.path().join("shared.log")) == body
        });
    }
    assert!(first.stop().0);
    assert!(second.stop().0);
}

/// One `write` to an O_APPEND file lands in one piece while others append, also when the kernel
/// has to wait for the second half of the caller's memory: here that half is a mapped file of
/// a mount that is stopped until the API appended a line of its own.
#[test]
fn an_append_stays_whole_while_the_kernel_waits_for_its_bytes() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let first = Mount::start(&server.mounts, &server.token(), &["--no-writeback-cache"]).unwrap();
    let slow = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    assert!(server.put("/tail", &[b't'; 100]));
    fs::write(first.path().join("shared.log"), "").unwrap();
    eventually("the tail on the slow mount", SEEN_WITHIN, || {
        fs::metadata(slow.path().join("tail")).is_ok_and(|tail| tail.len() == 100)
    });
    let tail = Mapping::new(&File::open(slow.path().join("tail")).unwrap(), 100);
    let log = OpenOptions::new()
        .append(true)
        .open(first.path().join("shared.log"))
        .unwrap();
    slow.signal(libc::SIGSTOP);
    let written = std::thread::scope(|scope| {
        let (tail, log) = (tail.at as usize, &log);
        let writer = scope.spawn(move || {
            let parts = [
                (b"h".repeat(100).leak().as_ptr() as usize, 100),
                (tail, 100),
            ];
            let parts = parts.map(|(at, len)| libc::iovec {
                iov_base: at as *mut libc::c_void,
                iov_len: len,
            });

            unsafe { libc::writev(log.as_raw_fd(), parts.as_ptr(), 2) }
        });
        std::thread::sleep(Duration::from_millis(1500));
        assert!(server.append("/shared.log", b"-api-"));
        slow.signal(libc::SIGCONT);

        writer.join().unwrap()
    });
    assert_eq!(written, 200);
    log.sync_all().unwrap();
    let body = server
        .api("GET", "/v1/disks/main/file", Some("/shared.log"))
        .unwrap();
    let whole = "h".repeat(100) + &"t".repeat(100);
    let body = String::from_utf8(body).unwrap();
    assert!(body == format!("-api-{whole}"), "{body}");
}

/// An append that reaches the server together with a new directory lands after what another mount
/// appended meanwhile, and the mount that made it reads the file as the server has it.
#[test]
fn an_append_sent_with_a_new_name_reads_as_the_server_has_it() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let first = Mount::start(&server.mounts, &server.token(), &["--no-writeback-cache"]).unwrap();
    let second = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    for round in 0..5 {
        let name = format!("log-{round}");
        assert!(server.put(&format!("/{name}"), b""));
        let open = |mount: &Mount| {
            let path = mount.path().join(&name);
            eventually("the log", SEEN_WITHIN, || path.exists());
            OpenOptions::new().append(true).open(path).unwrap()
        };
        let (mut log, mut other) = (open(&first), open(&second));
        log.write_all(&[b'a'; 100]).unwrap();
        other.write_all(b"0123456789").unwrap();
        other.sync_all().unwrap();
        std::thread::sleep(Duration::from_millis(100));
        fs::create_dir(first.path().join(format!("dir-{round}"))).unwrap();
        let body = String::from_utf8(server.read(&format!("/{name}")).unwrap()).unwrap();
        assert_eq!(body.len(), 110);
        eventually("the file as the server has it", SEEN_WITHIN, || {
            read(first.path().join(&name)) == body
        });
        log.write_all(b"end").unwrap();
        log.sync_all().unwrap();
        let after = String::from_utf8(server.read(&format!("/{name}")).unwrap()).unwrap();
        assert_eq!(after, body + "end");
    }
}

/// A mount appends through one open file before, while and after another writer has the disk.
/// Back under the whole lease its next append goes after what the other one appended.
#[test]
fn an_append_under_the_whole_lease_follows_what_others_appended() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let first = Mount::start(&server.mounts, &server.token(), &["--no-writeback-cache"]).unwrap();
    let path = first.path().join("shared.log");
    let mut log = OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
        .unwrap();
    log.write_all(b"first\n").unwrap();
    let second = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let mut other = OpenOptions::new()
        .append(true)
        .open(second.path().join("shared.log"))
        .unwrap();
    other.write_all(b"second\n").unwrap();
    drop(other);
    assert!(second.stop().0);
    eventually("the whole lease back", Duration::from_secs(15), || {
        server.status()["lease_holder"].is_string()
    });
    std::thread::sleep(Duration::from_secs(2));
    log.write_all(b"third\n").unwrap();
    log.sync_all().unwrap();
    let body = server.api("GET", "/v1/disks/main/file", Some("/shared.log"));
    assert_eq!(
        String::from_utf8(body.unwrap()).unwrap(),
        "first\nsecond\nthird\n"
    );
}

#[test]
fn api_write_recalls_the_whole_lease_and_it_comes_back() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let mount = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let root = mount.path();
    let holder = server.status()["lease_holder"].as_str().map(str::to_string);
    assert!(holder.is_some());

    // The API write waits until the holder has shipped what it kept back, so both are there.
    fs::write(root.join("buffered.txt"), "written under the whole lease").unwrap();
    let asked = Instant::now();
    assert!(server.put("/from-api.txt", b"written through the API"));
    let recalled = asked.elapsed();
    let seen = eventually("the API file on the mount", SEEN_WITHIN, || {
        read(root.join("from-api.txt")) == "written through the API"
    });
    assert_eq!(
        server.api("GET", "/v1/disks/main/file", Some("/buffered.txt")),
        Some(b"written under the whole lease".to_vec())
    );
    let status = server.status();
    assert_eq!(
        (status["lease_holder"].as_str(), status["writers"].as_u64()),
        (None, Some(1))
    );

    // While shared, a second API write does not wait, and a delete through the API shows too.
    let asked = Instant::now();
    assert!(server.put("/from-api.txt", b"second version, longer than the first"));
    let shared_write = asked.elapsed();
    eventually("the second API write on the mount", SEEN_WITHIN, || {
        read(root.join("from-api.txt")) == "second version, longer than the first"
    });
    assert!(
        server
            .api("DELETE", "/v1/disks/main/file", Some("/buffered.txt"))
            .is_some()
    );
    eventually("the API delete on the mount", SEEN_WITHIN, || {
        !root.join("buffered.txt").exists()
    });

    // Ten quiet seconds later the mount is the lone writer again.
    let back = eventually("the whole lease", Duration::from_secs(15), || {
        server.status()["lease_holder"].as_str().map(str::to_string) == holder
    });
    fs::write(root.join("after.txt"), "whole again").unwrap();
    let (clean, printed) = mount.stop();
    assert!(clean, "client failed: {printed}");
    assert!(
        printed.contains("lease is now shared") && printed.contains("lease is now whole"),
        "{printed}"
    );
    assert_eq!(
        server.api("GET", "/v1/disks/main/file", Some("/after.txt")),
        Some(b"whole again".to_vec())
    );
    eprintln!(
        "API write while a mount held the whole lease: answered in {recalled:?}, on the mount {seen:?} \
         later; API write while shared: {shared_write:?}; whole lease back {back:?} after the last API write"
    );
}

/// A mount that started as the lone writer and now shares the disk: what it wrote and closed,
/// without fsync, is what the API reads right after the close, every time.
#[test]
fn close_on_a_shared_writer_is_what_the_api_reads_next() {
    const ROUNDS: usize = 200;
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let mount = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    assert!(server.put("/from-api.txt", b"the API makes the lease shared"));
    assert_eq!(server.status()["lease_holder"].as_str(), None);
    let note = mount.path().join("note.txt");
    let mut stale = Vec::new();
    let started = Instant::now();
    for round in 0..ROUNDS {
        let body = loop_body(round as u64);
        fs::write(&note, &body).unwrap();
        if server.read("/note.txt") != Some(body.into_bytes()) {
            stale.push(round);
        }
    }
    let took = started.elapsed();
    assert_eq!(server.status()["lease_holder"].as_str(), None);
    assert!(
        stale.is_empty(),
        "the API read old bytes after {} of {ROUNDS} closes, in rounds {stale:?}",
        stale.len()
    );
    let (clean, printed) = mount.stop();
    assert!(clean, "{printed}");
    eprintln!(
        "{ROUNDS} writes closed on a shared writer and read through the API right after: none \
         stale, {:?} per round",
        took / ROUNDS as u32
    );
}

/// Each mount runs `git add` of its own files in one repository at the same time, through
/// `index.lock`: the adds take turns, none is lost, and the repository stays sound.
#[test]
fn delegation_git_add_from_two_mounts_takes_turns() {
    const FILES: usize = 15;
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let first = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let second = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let (on_a, on_b) = (first.path().join("repo"), second.path().join("repo"));
    fs::create_dir(&on_a).unwrap();
    git(&on_a, &["init", "-q", "-b", "main"]);
    for index in 0..FILES {
        fs::write(on_a.join(format!("a-{index}.txt")), format!("a {index}\n")).unwrap();
        fs::write(on_a.join(format!("b-{index}.txt")), format!("b {index}\n")).unwrap();
    }
    assert_eq!(server.status()["delegations"].as_u64(), Some(1));
    eventually("the repository on b", SEEN_WITHIN, || {
        on_b.join(format!("b-{}.txt", FILES - 1)).exists()
    });

    let add = |repo: &Path, prefix: &str| -> usize {
        let mut busy = 0;
        for index in 0..FILES {
            let name = format!("{prefix}-{index}.txt");
            while !git_try(repo, &["add", &name]) {
                busy += 1;
                std::thread::sleep(Duration::from_millis(5));
            }
        }

        busy
    };
    let started = Instant::now();
    let (busy_a, busy_b) = std::thread::scope(|scope| {
        let by_a = scope.spawn(|| add(&on_a, "a"));
        let by_b = scope.spawn(|| add(&on_b, "b"));

        (by_a.join().unwrap(), by_b.join().unwrap())
    });
    let took = started.elapsed();
    let wanted: Vec<String> = (0..FILES)
        .flat_map(|index| [format!("a-{index}.txt"), format!("b-{index}.txt")])
        .collect();
    let listed = |repo: &Path| {
        let output = Command::new("git")
            .arg("-C")
            .arg(repo)
            .args(["ls-files"])
            .output()
            .unwrap();
        let mut files: Vec<String> = String::from_utf8_lossy(&output.stdout)
            .lines()
            .map(str::to_string)
            .collect();
        files.sort();
        files
    };
    let mut sorted = wanted.clone();
    sorted.sort();
    let seen_a = eventually("every add on a", SEEN_WITHIN, || listed(&on_a) == sorted);
    let seen_b = eventually("every add on b", SEEN_WITHIN, || listed(&on_b) == sorted);
    git(&on_a, &["fsck", "--strict"]);
    git(&on_b, &["fsck", "--strict"]);
    agree(&first.path(), &second.path(), SEEN_WITHIN);
    assert!(first.stop().0 && second.stop().0);
    eprintln!(
        "{} git adds from two mounts into one repository in {took:?}: every file in the index \
         on both ({seen_a:?} on a, {seen_b:?} more on b), fsck clean; index.lock was busy \
         {busy_a} times on a and {busy_b} on b",
        2 * FILES
    );
}

/// A mount killed while files it made in its delegation had not reached the server, after the
/// tick shipped the first half: a create there from the other mount waits for the grace, then
/// goes through, and the server holds a prefix of what the dead mount did, nothing half applied.
#[test]
fn delegation_holder_killed_is_passed_over_after_the_grace() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let holder = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let other = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let (a, b) = (holder.path(), other.path());
    fs::create_dir(a.join("work")).unwrap();
    assert_eq!(server.status()["delegations"].as_u64(), Some(1));
    eventually("the directory on b", SEEN_WITHIN, || {
        b.join("work").is_dir()
    });
    let extras: Vec<String> = (0..50).map(|index| format!("/work/part-{index}")).collect();
    for (index, path) in extras.iter().enumerate() {
        if index == 25 {
            std::thread::sleep(Duration::from_millis(1500));
        }
        fs::write(a.join(&path[1..]), vec![index as u8; 10_000]).unwrap();
    }
    holder.kill();
    let killed = Instant::now();

    fs::write(b.join("work/next.txt"), "made after the holder died").unwrap();
    let waited = killed.elapsed();
    assert!(
        waited > Duration::from_secs(3) && waited < Duration::from_secs(8),
        "the create waited {waited:?}"
    );
    let status = server.status();
    assert_eq!(
        (status["writers"].as_u64(), status["delegations"].as_u64()),
        (Some(1), Some(0))
    );
    let mut on_server = BTreeMap::new();
    server.digest("", &mut on_server);
    let shipped = extras
        .iter()
        .take_while(|path| on_server.contains_key(*path))
        .count();
    let whole = |path: &String| on_server[path].1 == 10_000;
    assert!(shipped >= 25, "the tick shipped only {shipped} files");
    assert!(
        extras[..shipped.saturating_sub(1)].iter().all(whole),
        "a file made before the last shipped one is not whole"
    );
    assert_eq!(
        on_server.len(),
        shipped + 1,
        "the server holds something that is not a prefix of what the holder did: {:?}",
        on_server.keys()
    );
    eventually("the server's tree on b", SEEN_WITHIN, || {
        digest(&b)
            .into_iter()
            .map(|(path, (size, hash))| (path.clone(), (on_server[&path].0, size, hash)))
            .collect::<BTreeMap<_, _>>()
            == on_server
    });
    let (clean, printed) = other.stop();
    assert!(clean, "{printed}");
    eprintln!(
        "holder of a delegation killed with 50 files it made there: a create there from the other \
         mount went through after {waited:?}; the server holds the first {shipped} of them and \
         nothing after"
    );
}

/// A mount that makes a directory changes it alone, so its files stay on that mount until
/// the tick. A create there from the other mount recalls the directory: it waits until the
/// first mount shipped everything, and then sees all of it.
#[test]
fn delegation_is_recalled_for_a_create_from_another_mount() {
    const FILES: usize = 200;
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let first = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let second = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let (a, b) = (first.path(), second.path());
    fs::create_dir(a.join("work")).unwrap();
    assert_eq!(server.status()["delegations"].as_u64(), Some(1));
    eventually("the directory on b", SEEN_WITHIN, || {
        b.join("work").is_dir()
    });

    let names: Vec<String> = (0..FILES)
        .map(|index| format!("work/a-{index}.txt"))
        .collect();
    let started = Instant::now();
    for name in &names {
        fs::write(a.join(name), name).unwrap();
    }
    fs::rename(a.join("work/a-0.txt"), a.join("work/renamed.txt")).unwrap();
    fs::remove_file(a.join("work/a-1.txt")).unwrap();
    let written = started.elapsed();
    let asked = Instant::now();
    fs::write(b.join("work/from-b.txt"), "made on b").unwrap();
    let recalled = asked.elapsed();
    assert_eq!(server.status()["delegations"].as_u64(), Some(0));
    for name in &names[2..] {
        assert_eq!(
            read(b.join(name)),
            *name,
            "{name} on b right after its create"
        );
    }
    assert_eq!(read(b.join("work/renamed.txt")), "work/a-0.txt");
    assert!(!b.join("work/a-0.txt").exists() && !b.join("work/a-1.txt").exists());

    let seen = eventually("b's file on a", SEEN_WITHIN, || {
        read(a.join("work/from-b.txt")) == "made on b"
    });
    fs::write(a.join("work/after.txt"), "made on a after the recall").unwrap();
    eventually("a's next file on b", SEEN_WITHIN, || {
        read(b.join("work/after.txt")) == "made on a after the recall"
    });

    // Removing a delegated directory from the other mount recalls it too: the file the holder
    // made inside reaches the server first, so the directory is not empty.
    fs::create_dir(a.join("fresh")).unwrap();
    fs::write(a.join("fresh/kept.txt"), "kept").unwrap();
    eventually("the fresh directory on b", SEEN_WITHIN, || {
        b.join("fresh").is_dir()
    });
    assert_eq!(
        fs::remove_dir(b.join("fresh")).unwrap_err().kind(),
        ErrorKind::DirectoryNotEmpty
    );
    assert_eq!(read(b.join("fresh/kept.txt")), "kept");
    agree(&a, &b, SEEN_WITHIN);
    let (first_clean, first_printed) = first.stop();
    let (second_clean, second_printed) = second.stop();
    assert!(
        first_clean && second_clean,
        "{first_printed}\n{second_printed}"
    );
    eprintln!(
        "{FILES} files made in a delegated directory in {written:?}; a create there from the other \
         mount took {recalled:?} with the recall and then saw all of them; it showed on the first \
         mount {seen:?} later"
    );
}

/// Both mounts make the same name at once in a directory one of them changes alone: exactly
/// one of them gets it, whichever mount holds the directory.
#[test]
fn delegation_race_for_one_name_gets_one_eexist() {
    const ROUNDS: usize = 20;
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let first = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let second = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let (a, b) = (first.path(), second.path());
    let mut won_by_holder = 0;
    for round in 0..ROUNDS {
        let (holder, other) = match round % 2 {
            0 => (&a, &b),
            _ => (&b, &a),
        };
        let dir = format!("race-{round}");
        fs::create_dir(holder.join(&dir)).unwrap();
        assert_eq!(server.status()["delegations"].as_u64(), Some(1));
        eventually("the directory on the other mount", SEEN_WITHIN, || {
            other.join(&dir).is_dir()
        });
        let barrier = Barrier::new(2);
        let make = |root: &Path| {
            barrier.wait();
            let made = OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(root.join(format!("{dir}/name")));
            made.map(drop).map_err(|error| error.kind())
        };
        let (by_holder, by_other) = std::thread::scope(|scope| {
            let by_holder = scope.spawn(|| make(holder));
            let by_other = scope.spawn(|| make(other));

            (by_holder.join().unwrap(), by_other.join().unwrap())
        });
        match (&by_holder, &by_other) {
            (Ok(()), Err(ErrorKind::AlreadyExists)) => won_by_holder += 1,
            (Err(ErrorKind::AlreadyExists), Ok(())) => {}
            _ => panic!("round {round}: holder got {by_holder:?}, other got {by_other:?}"),
        }
    }
    agree(&a, &b, SEEN_WITHIN);
    assert!(first.stop().0 && second.stop().0);
    eprintln!(
        "{ROUNDS} same-name races in a delegated directory ended with exactly one EEXIST; the \
         holder of the directory won {won_by_holder} of them"
    );
}

/// A snapshot holds what a mount made in its delegation and leaves the delegation in place.
/// A restore recalls it first: what the mount made after the snapshot is gone on both mounts.
#[test]
fn delegation_snapshot_and_restore() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let first = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let second = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let (a, b) = (first.path(), second.path());
    fs::create_dir(a.join("work")).unwrap();
    for index in 0..20 {
        fs::write(
            a.join(format!("work/before-{index}")),
            format!("before {index}"),
        )
        .unwrap();
    }
    let body = serde_json::json!({ "name": "held" });
    assert!(
        server
            .post_json("/v1/disks/main/snapshots", &body)
            .is_some()
    );
    assert_eq!(server.status()["delegations"].as_u64(), Some(1));
    let view = serde_json::json!({ "new_disk": "held-view", "from_snapshot": "held" });
    assert!(server.post_json("/v1/disks/main/branches", &view).is_some());
    let mut in_snapshot = BTreeMap::new();
    server.digest_of("held-view", "", &mut in_snapshot);
    let names: Vec<String> = in_snapshot.keys().cloned().collect();
    let wanted: Vec<String> = (0..20)
        .map(|index| format!("/work/before-{index}"))
        .collect();
    let mut sorted = wanted.clone();
    sorted.sort();
    assert_eq!(names, sorted, "the snapshot misses what the mount made");

    for index in 0..20 {
        fs::write(a.join(format!("work/after-{index}")), "after").unwrap();
    }
    fs::write(a.join("work/before-0"), "changed after the snapshot").unwrap();
    let asked = Instant::now();
    let answer = server.api("POST", "/v1/disks/main/snapshots/held/restore", None);
    let restored = asked.elapsed();
    assert!(answer.is_some(), "the restore was refused");
    assert_eq!(server.status()["delegations"].as_u64(), Some(0));
    let mut on_server = BTreeMap::new();
    server.digest("", &mut on_server);
    assert_eq!(on_server.keys().cloned().collect::<Vec<_>>(), sorted);
    let shows_snapshot = |root: &Path| {
        let files: Vec<String> = digest(root).into_keys().collect();
        files == sorted && read(root.join("work/before-0")) == "before 0"
    };
    eventually("the restore on both mounts", SEEN_WITHIN, || {
        shows_snapshot(&a) && shows_snapshot(&b)
    });
    fs::write(a.join("work/again.txt"), "made after the restore").unwrap();
    eventually("a's file after the restore on b", SEEN_WITHIN, || {
        read(b.join("work/again.txt")) == "made after the restore"
    });
    agree(&a, &b, SEEN_WITHIN);
    let (first_clean, first_printed) = first.stop();
    let (second_clean, second_printed) = second.stop();
    assert!(
        first_clean && second_clean,
        "{first_printed}\n{second_printed}"
    );
    eprintln!(
        "a snapshot held the 20 files made in a delegation and kept the delegation; the restore \
         recalled it and took {restored:?}; both mounts show the snapshot after it"
    );
}

/// Each mount runs `git add` and `git status` in turn in one repository, so each keeps
/// replacing `.git/index` while git on the other has it mapped: no git dies of SIGBUS, no
/// `index.lock` is left behind, and the repository stays sound.
#[test]
#[ignore]
fn git_add_and_status_from_two_mounts() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let scratch = tempfile::tempdir().unwrap();
    let source = source_repo(scratch.path());
    let server = Server::start(false);
    let first = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let second = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let (on_a, on_b) = (first.path().join("repo"), second.path().join("repo"));
    let cloned = Command::new("git")
        .args(["clone", "-q", "--no-hardlinks"])
        .arg(&source)
        .arg(&on_a)
        .status()
        .unwrap();
    assert!(cloned.success());
    eventually("the clone on b", Duration::from_secs(10), || {
        fs::read(on_a.join(".git/index")).ok() == fs::read(on_b.join(".git/index")).ok()
    });

    let stop = AtomicBool::new(false);
    let work = |repo: &Path, name: &str| -> (u64, u64) {
        let (mut rounds, mut busy) = (0, 0);
        while !stop.load(Ordering::Relaxed) {
            rounds += 1;
            let file = format!("{name}-{}.txt", rounds % 20);
            fs::write(repo.join(&file), format!("{name} round {rounds}\n")).unwrap();
            busy += u64::from(!git_try(repo, &["add", &file]));
            busy += u64::from(!git_try(repo, &["status", "--porcelain"]));
        }

        (rounds, busy)
    };
    let ((rounds_a, busy_a), (rounds_b, busy_b)) = std::thread::scope(|scope| {
        let by_a = scope.spawn(|| work(&on_a, "a"));
        let by_b = scope.spawn(|| work(&on_b, "b"));
        std::thread::sleep(STRESS);
        stop.store(true, Ordering::Relaxed);

        (by_a.join().unwrap(), by_b.join().unwrap())
    });
    for repo in [&on_a, &on_b] {
        assert!(
            !repo.join(".git/index.lock").exists(),
            "index.lock left in {repo:?}"
        );
    }
    eventually("both mounts list the same index", SEEN_WITHIN, || {
        git(&on_a, &["ls-files", "-s"]) == git(&on_b, &["ls-files", "-s"])
    });
    git(&on_a, &["fsck", "--strict"]);
    git(&on_b, &["fsck", "--strict"]);
    assert!(first.stop().0 && second.stop().0);
    eprintln!(
        "git add + git status for {STRESS:?} from two mounts in one repository: {rounds_a} rounds \
         on a, {rounds_b} on b, none died of a signal; index.lock was busy {busy_a} times on a \
         and {busy_b} on b; none left behind; fsck clean on both"
    );
}

#[test]
fn git_repository_is_shared() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let scratch = tempfile::tempdir().unwrap();
    let source = source_repo(scratch.path());
    let server = Server::start(false);
    let first = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let second = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let (on_first, on_second) = (first.path().join("repo"), second.path().join("repo"));

    let started = Instant::now();
    let cloned = Command::new("git")
        .args(["clone", "-q", "--no-hardlinks"])
        .arg(&source)
        .arg(&on_first)
        .status()
        .unwrap();
    assert!(cloned.success());
    let clone_time = started.elapsed();
    let head = git(&on_first, &["rev-parse", "HEAD"]);
    let seen = eventually("the clone on the second mount", SEEN_WITHIN, || {
        fs::read_to_string(on_second.join(".git/HEAD")).is_ok()
            && Command::new("git")
                .arg("-C")
                .arg(&on_second)
                .args(["rev-parse", "HEAD"])
                .output()
                .is_ok_and(|output| String::from_utf8_lossy(&output.stdout) == head)
    });
    let caught_up = eventually("the whole clone on the second mount", SEEN_WITHIN, || {
        fs::read(on_first.join(".git/index")).ok() == fs::read(on_second.join(".git/index")).ok()
    });
    assert_eq!(git(&on_second, &["status", "--porcelain"]), "");
    git(&on_second, &["fsck", "--strict"]);

    fs::write(on_second.join("made-on-second.txt"), "a new file").unwrap();
    git(&on_second, &["add", "made-on-second.txt"]);
    git(
        &on_second,
        &["commit", "-q", "-m", "made on the second mount"],
    );
    let new_head = git(&on_second, &["rev-parse", "HEAD"]);
    let logged = eventually("the commit on the first mount", SEEN_WITHIN, || {
        Command::new("git")
            .arg("-C")
            .arg(&on_first)
            .args(["log", "--oneline", "-1", "--format=%H %s"])
            .output()
            .is_ok_and(|output| {
                String::from_utf8_lossy(&output.stdout)
                    == format!("{} made on the second mount\n", new_head.trim())
            })
    });
    eventually("a clean status on the first mount", SEEN_WITHIN, || {
        git(&on_first, &["status", "--porcelain"]).is_empty()
    });
    git(&on_first, &["fsck", "--strict"]);
    let files = manifest(&on_first).lines().count();
    agree(&on_first, &on_second, SEEN_WITHIN);
    assert!(first.stop().0 && second.stop().0);
    eprintln!(
        "git clone on one mount took {clone_time:?} ({files} paths), HEAD readable on the other {seen:?} \
         later and the index {caught_up:?} after that, status clean and fsck passed there; its commit showed in git log on the first after {logged:?}"
    );
}

#[test]
fn killed_holder_is_passed_over_after_the_grace() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let holder = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let root = holder.path();
    fs::create_dir(root.join("safe")).unwrap();
    let mut synced = File::create(root.join("safe/synced.txt")).unwrap();
    synced.write_all(b"this was fsynced").unwrap();
    synced.sync_all().unwrap();
    drop(synced);
    let extras: Vec<String> = (0..50).map(|index| format!("/lost/part-{index}")).collect();
    fs::create_dir(root.join("lost")).unwrap();
    for (index, path) in extras.iter().enumerate() {
        fs::write(root.join(&path[1..]), vec![index as u8; 10_000]).unwrap();
    }
    fs::rename(root.join("safe/synced.txt"), root.join("safe/renamed.txt")).unwrap();
    holder.kill();
    let killed = Instant::now();

    let next = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let waited = killed.elapsed();
    assert!(
        waited > Duration::from_secs(4) && waited < Duration::from_secs(8),
        "the second writer waited {waited:?}"
    );
    let mut on_server = BTreeMap::new();
    server.digest("", &mut on_server);
    let shipped = extras
        .iter()
        .take_while(|path| on_server.contains_key(*path))
        .count();
    let whole = |path: &String| on_server[path].1 == 10_000;
    assert!(
        extras[..shipped.saturating_sub(1)].iter().all(whole),
        "a file made before the last shipped one is not whole"
    );
    let renamed = on_server.contains_key("/safe/renamed.txt");
    assert!(!renamed || shipped == extras.len());
    assert_eq!(
        on_server.len(),
        shipped + 1,
        "the server holds something that is not a prefix of what the holder did: {:?}",
        on_server.keys()
    );
    assert!(on_server.contains_key("/safe/synced.txt") != renamed);
    assert_eq!(
        digest(&next.path())
            .into_iter()
            .map(|(path, (size, hash))| (path.clone(), (on_server[&path].0, size, hash)))
            .collect::<BTreeMap<_, _>>(),
        on_server
    );
    fs::write(next.path().join("next.txt"), "the second writer works").unwrap();
    let (clean, printed) = next.stop();
    assert!(clean && printed.contains("lease=whole"), "{printed}");
    eprintln!(
        "holder killed with 51 changes it had not synced: the next writer was let in after {waited:?}; \
         the server holds the first {shipped} of them and nothing after"
    );
}

#[test]
fn read_only_mount_follows_the_writers() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let writer = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    fs::write(writer.path().join("note"), "first").unwrap();
    File::open(writer.path().join("note"))
        .unwrap()
        .sync_all()
        .unwrap();
    let reader = Mount::start(&server.mounts, &server.read_token(), &[]).unwrap();
    assert_eq!(read(reader.path().join("note")), "first");
    assert!(fs::write(reader.path().join("other"), "x").is_err());
    assert!(server.status()["lease_holder"].as_str().is_some());

    fs::write(writer.path().join("note"), "second, and longer").unwrap();
    fs::write(writer.path().join("new"), "new file").unwrap();
    let seen = eventually("the writer's changes", Duration::from_secs(3), || {
        read(reader.path().join("note")) == "second, and longer"
            && read(reader.path().join("new")) == "new file"
    });
    fs::remove_file(writer.path().join("new")).unwrap();
    eventually("the writer's delete", Duration::from_secs(3), || {
        !reader.path().join("new").exists()
    });
    let (reader_clean, reader_printed) = reader.stop();
    assert!(
        reader_clean && reader_printed.contains("lease=read-only"),
        "{reader_printed}"
    );
    let (writer_clean, writer_printed) = writer.stop();
    assert!(
        writer_clean && !writer_printed.contains("lease is now shared"),
        "{writer_printed}"
    );
    eprintln!("a read-only mount saw the lone writer's unsynced changes after {seen:?}");
}

/// A file that another mount renames over or removes stays readable where it is open and
/// mapped, through read and through the mapping, with its size: what this mount never cached
/// comes from the server, which keeps a removed file while a mount holds it.
#[test]
fn removed_file_stays_readable_where_it_is_open() {
    const BYTES: usize = 20 << 20;
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let first = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let second = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let old: Vec<u8> = (0..BYTES).map(|index| (index * 7 % 251) as u8).collect();
    let (on_a, on_b, other) = (
        first.path().join("f"),
        second.path().join("f"),
        second.path().join("g"),
    );
    for how in ["rename over", "unlink"] {
        fs::write(&on_b, &old).unwrap();
        fs::write(&other, "new").unwrap();
        eventually("the file on a", SEEN_WITHIN, || {
            fs::metadata(&on_a).is_ok_and(|meta| meta.len() == BYTES as u64)
        });
        let file = File::open(&on_a).unwrap();
        let mapping = Mapping::new(&file, BYTES);
        assert!(mapping.bytes()[..4096] == old[..4096]);

        match how {
            "rename over" => fs::rename(&other, &on_b).unwrap(),
            _ => fs::remove_file(&on_b).unwrap(),
        }
        eventually("the change on a", SEEN_WITHIN, || {
            fs::metadata(&on_a).map_or(true, |meta| meta.len() != BYTES as u64)
        });
        let mut read = vec![0u8; BYTES];
        file.read_exact_at(&mut read, 0).unwrap();
        assert!(read == old, "{how}: read() gave other bytes");
        assert!(
            mapping.bytes() == old,
            "{how}: the mapping gave other bytes"
        );
        let meta = file.metadata().unwrap();
        assert_eq!((meta.len(), meta.nlink()), (BYTES as u64, 0), "{how}");
        let _ = fs::remove_file(&other);
    }
    assert!(first.stop().0 && second.stop().0);
    eprintln!(
        "a {BYTES}-byte file renamed over and then unlinked on b read back whole on a, through \
         read() and an mmap made before, with its size and nlink 0"
    );
}

#[test]
fn restore_while_mounted() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let scratch = tempfile::tempdir().unwrap();
    let source = source_repo(scratch.path());
    let server = Server::start(false);
    let writer = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let reader = Mount::start(&server.mounts, &server.read_token(), &[]).unwrap();
    let (w, r) = (writer.path(), reader.path());
    assert!(server.status()["lease_holder"].as_str().is_some());

    // In the checkpoint: a repository with a commit made on the mount, the loop's directory,
    // and three files that get handles held open across the restore.
    let cloned = Command::new("git")
        .args(["clone", "-q", "--no-hardlinks"])
        .arg(&source)
        .arg(w.join("repo"))
        .status()
        .unwrap();
    assert!(cloned.success());
    fs::write(w.join("repo/before.txt"), "made before the checkpoint").unwrap();
    git(&w.join("repo"), &["add", "before.txt"]);
    git(
        &w.join("repo"),
        &["commit", "-q", "-m", "before the checkpoint"],
    );
    let checkpoint_head = git(&w.join("repo"), &["rev-parse", "HEAD"]);
    fs::create_dir(w.join("loop")).unwrap();
    fs::write(w.join("held.txt"), "held: in the checkpoint").unwrap();
    fs::write(w.join("steady.txt"), "steady").unwrap();
    fs::write(w.join("revived.txt"), "revived: in the checkpoint").unwrap();

    let stop = AtomicBool::new(false);
    let rounds = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        let looping = scope.spawn(|| write_loop(&w.join("loop"), &stop, &rounds));
        std::thread::sleep(Duration::from_millis(300));
        let checkpoint = serde_json::json!({ "name": "cp" });
        assert!(
            server
                .post_json("/v1/disks/main/snapshots", &checkpoint)
                .is_some()
        );
        let checkpoint_taken = Instant::now();

        // After the checkpoint: more commits and an edit, a changed, a new and a removed file.
        for round in 0..2 {
            fs::write(w.join(format!("repo/after-{round}.txt")), "after").unwrap();
            git(&w.join("repo"), &["add", "."]);
            git(
                &w.join("repo"),
                &["commit", "-q", "-m", "after the checkpoint"],
            );
        }
        fs::write(w.join("repo/before.txt"), "edited, not committed").unwrap();
        fs::write(w.join("held.txt"), "held: changed after the checkpoint").unwrap();
        fs::write(w.join("doomed.txt"), "doomed: made after the checkpoint").unwrap();
        let rw = || OpenOptions::new().read(true).write(true).clone();
        let held = rw().open(w.join("held.txt")).unwrap();
        let doomed = rw().open(w.join("doomed.txt")).unwrap();
        let steady = rw().open(w.join("steady.txt")).unwrap();
        let revived = rw().open(w.join("revived.txt")).unwrap();
        fs::remove_file(w.join("revived.txt")).unwrap();
        assert!(fs::metadata(w.join("revived.txt")).is_err());
        eventually("the change on the reader", SEEN_WITHIN, || {
            read(r.join("held.txt")) == "held: changed after the checkpoint"
        });
        let held_on_reader = File::open(r.join("held.txt")).unwrap();
        assert_eq!(held_on_reader.read_at(&mut [0u8; 64], 0).unwrap(), 34);
        std::thread::sleep(Duration::from_millis(300));

        let restore_asked = Instant::now();
        let answer = server.api("POST", "/v1/disks/main/snapshots/cp/restore", None);
        let restore_done = Instant::now();
        assert!(answer.is_some(), "the restore was refused");
        let cut = rounds
            .lock()
            .unwrap()
            .iter()
            .take_while(|round| round.ended <= restore_asked)
            .count() as u64;

        // Both mounts take the restore in within the usual pull time.
        let shows_checkpoint = |root: &Path| {
            read(root.join("held.txt")) == "held: in the checkpoint"
                && read(root.join("revived.txt")) == "revived: in the checkpoint"
                && !root.join("doomed.txt").exists()
                && read(root.join("repo/before.txt")) == "made before the checkpoint"
        };
        let on_writer = eventually("the restore on the writer", SEEN_WITHIN, || {
            shows_checkpoint(&w)
        });
        let on_reader = eventually("the restore on the reader", SEEN_WITHIN, || {
            shows_checkpoint(&r)
        });
        std::thread::sleep(Duration::from_secs(1));
        stop.store(true, Ordering::Relaxed);
        looping.join().unwrap();
        let rounds = std::mem::take(&mut *rounds.lock().unwrap());

        // Exactly the checkpoint's files and bytes, apart from what the loop wrote since.
        let view = serde_json::json!({ "new_disk": "cp-view", "from_snapshot": "cp" });
        assert!(server.post_json("/v1/disks/main/branches", &view).is_some());
        let mut in_checkpoint = BTreeMap::new();
        server.digest_of("cp-view", "", &mut in_checkpoint);
        let in_checkpoint: BTreeMap<String, (u64, String)> = in_checkpoint
            .into_iter()
            .map(|(path, (_, size, hash))| (path, (size, hash)))
            .collect();
        assert!(!in_checkpoint.keys().any(|path| is_late(path, cut)));
        for root in [&w, &r] {
            let mut shown = digest(root);
            shown.retain(|path, _| !is_late(path, cut));
            assert_eq!(
                shown,
                in_checkpoint,
                "{} differs from the checkpoint",
                root.display()
            );
        }

        // Handles held open across the restore.
        let mut buffer = [0u8; 64];
        let stale = |code: Option<i32>| matches!(code, Some(libc::ESTALE | libc::EIO));
        let mut seen_by_handles = Vec::new();
        for (name, file) in [("held", &held), ("doomed", &doomed), ("revived", &revived)] {
            let read_code = errno(file.read_at(&mut buffer, 0));
            let write_code = errno(file.write_all_at(b"via the old handle", 0));
            let sync_code = errno(file.sync_all());
            assert!(stale(read_code), "{name}: read gave {read_code:?}");
            assert!(
                stale(write_code) || stale(sync_code),
                "{name}: write gave {write_code:?}, fsync {sync_code:?}"
            );
            seen_by_handles.push(format!(
                "{name}: read {read_code:?} write {write_code:?} fsync {sync_code:?}"
            ));
        }
        let reader_code = errno(held_on_reader.read_at(&mut buffer, 0));
        assert!(
            stale(reader_code),
            "held on the reader: read gave {reader_code:?}"
        );
        let count = steady.read_at(&mut buffer, 0).unwrap();
        assert_eq!(&buffer[..count], b"steady");
        steady.write_all_at(b"STEADY", 0).unwrap();
        steady.sync_all().unwrap();
        drop((held, doomed, steady, revived, held_on_reader));

        // The repository is the checkpoint's, on both mounts.
        for root in [&w, &r] {
            let repo = root.join("repo");
            assert_eq!(git(&repo, &["rev-parse", "HEAD"]), checkpoint_head);
            assert_eq!(git(&repo, &["status", "--porcelain"]), "");
            git(&repo, &["fsck", "--strict"]);
        }

        // Writes after the restore land on top of it.
        fs::write(w.join("held.txt"), "held: written after the restore").unwrap();
        agree(&w, &r, SEEN_WITHIN);
        let mut on_server = BTreeMap::new();
        server.digest("", &mut on_server);
        let on_server: BTreeMap<String, (u64, String)> = on_server
            .into_iter()
            .map(|(path, (_, size, hash))| (path, (size, hash)))
            .collect();
        assert_eq!(digest(&w), on_server);
        assert_eq!(read(r.join("steady.txt")), "STEADY");
        assert_eq!(read(r.join("held.txt")), "held: written after the restore");
        assert!(!r.join("doomed.txt").exists());
        let found = Command::new("grep")
            .args(["-rl", "via the old handle"])
            .arg(&w)
            .output()
            .unwrap();
        assert_eq!(String::from_utf8_lossy(&found.stdout), "");
        let after: Vec<&Round> = rounds
            .iter()
            .filter(|round| round.started > restore_done)
            .collect();
        assert!(after.len() > 10, "the loop stopped after the restore");
        for round in &after {
            assert_eq!(
                round.result,
                Ok(()),
                "round {} after the restore",
                round.index
            );
            let body = fs::read_to_string(r.join(format!("loop/{}", round.index))).unwrap();
            assert_eq!(body, loop_body(round.index));
        }
        let wiped = rounds
            .iter()
            .filter(|round| round.started > checkpoint_taken && round.ended < restore_asked);
        for round in wiped {
            let path = format!("/loop/{}", round.index);
            assert!(
                !on_server.contains_key(&path),
                "{path} outlived the restore"
            );
        }
        let failed: Vec<(u64, i32)> = rounds
            .iter()
            .filter_map(|round| round.result.err().map(|code| (round.index, code)))
            .collect();
        eprintln!(
            "restore answered in {:?} while the loop wrote; checkpoint on the writer {on_writer:?} \
             and on the reader {on_reader:?} after the answer; {} loop rounds, {} after the restore, \
             failed rounds (index, errno): {failed:?}; old handles: {seen_by_handles:?}, held on \
             the reader: {reader_code:?}",
            restore_done - restore_asked,
            rounds.len(),
            after.len()
        );
    });
    let (writer_clean, writer_printed) = writer.stop();
    let (reader_clean, reader_printed) = reader.stop();
    assert!(writer_clean, "{writer_printed}");
    assert!(reader_clean, "{reader_printed}");
    for printed in [&writer_printed, &reader_printed] {
        assert!(
            printed.contains("the disk was restored at seq"),
            "{printed}"
        );
    }
}

/// A shared writer that makes file after file sends each file's data in the same commit as
/// the next create, and an idle second mount does not pull once per commit of the other.
#[test]
fn shared_writer_ships_a_file_with_its_next_create() {
    const FILES: usize = 200;
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let writer = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let idle = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let dir = writer.path().join("many");
    fs::create_dir(&dir).unwrap();
    let started = Instant::now();
    for index in 0..FILES {
        fs::write(dir.join(format!("file-{index}")), loop_body(index as u64)).unwrap();
    }
    let made = started.elapsed();
    let last = idle.path().join(format!("many/file-{}", FILES - 1));
    eventually("the last file on the idle mount", SEEN_WITHIN, || {
        read(last.clone()) == loop_body(FILES as u64 - 1)
    });

    let round_trips = |printed: &str| -> usize {
        let mut counted = printed
            .lines()
            .filter_map(|line| line.split_once("unmounted: "))
            .filter_map(|(_, rest)| rest.split_once(" round trips"))
            .map(|(count, _)| count.parse::<usize>().unwrap());

        counted.next_back().unwrap()
    };
    let (writer_clean, writer_printed) = writer.stop();
    let (idle_clean, idle_printed) = idle.stop();
    assert!(
        writer_clean && idle_clean,
        "{writer_printed}\n{idle_printed}"
    );
    let (by_writer, by_idle) = (round_trips(&writer_printed), round_trips(&idle_printed));
    assert!(
        by_writer <= FILES * 3 / 2,
        "the writer made {by_writer} round trips"
    );
    assert!(
        by_idle <= FILES / 2,
        "the idle mount made {by_idle} round trips"
    );
    eprintln!(
        "{FILES} files made on a shared writer in {made:?}: {by_writer} round trips by the writer, \
         {by_idle} by the idle mount"
    );
}

#[test]
fn snapshot_holds_what_mounts_wrote() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let scratch = tempfile::tempdir().unwrap();
    let source = source_repo(scratch.path());
    let server = Server::start(false);
    let writer = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let w = writer.path();
    assert!(server.status()["lease_holder"].as_str().is_some());
    let snapshot = |name: &str| {
        let asked = Instant::now();
        let body = serde_json::json!({ "name": name });
        let taken = server.post_json("/v1/disks/main/snapshots", &body);
        assert!(taken.is_some(), "snapshot {name} was refused");

        asked.elapsed()
    };
    let p50 = |mut times: Vec<Duration>| {
        times.sort();
        times[times.len() / 2]
    };

    // Latency with an idle holder, then with one that writes all the time. The last snapshot
    // of the busy holder holds every file the loop had closed before it was asked for.
    let idle: Vec<Duration> = (0..20)
        .map(|index| snapshot(&format!("idle-{index}")))
        .collect();
    fs::create_dir(w.join("loop")).unwrap();
    let stop = AtomicBool::new(false);
    let rounds = Mutex::new(Vec::new());
    let (busy, check_asked) = std::thread::scope(|scope| {
        let looping = scope.spawn(|| write_loop(&w.join("loop"), &stop, &rounds));
        std::thread::sleep(Duration::from_millis(300));
        let busy: Vec<Duration> = (0..20)
            .map(|index| snapshot(&format!("busy-{index}")))
            .collect();
        eventually("30 loop files", Duration::from_secs(10), || {
            rounds.lock().unwrap().len() > 30
        });
        let check_asked = Instant::now();
        snapshot("busy-check");
        stop.store(true, Ordering::Relaxed);
        looping.join().unwrap();

        (busy, check_asked)
    });
    let view = serde_json::json!({ "new_disk": "busy-view", "from_snapshot": "busy-check" });
    assert!(server.post_json("/v1/disks/main/branches", &view).is_some());
    let listing = server.api("GET", "/v1/disks/busy-view/files", Some("/loop"));
    let listing: serde_json::Value = serde_json::from_slice(&listing.unwrap()).unwrap();
    let held: BTreeMap<String, u64> = listing["files"]
        .as_array()
        .unwrap()
        .iter()
        .map(|entry| {
            let name = entry["name"].as_str().unwrap().to_string();
            (name, entry["size"].as_u64().unwrap())
        })
        .collect();
    let closed: Vec<u64> = rounds
        .lock()
        .unwrap()
        .iter()
        .filter(|round| round.ended < check_asked)
        .map(|round| round.index)
        .collect();
    assert!(closed.len() > 20);
    for index in &closed {
        let size = loop_body(*index).len() as u64;
        assert_eq!(
            held.get(&index.to_string()),
            Some(&size),
            "loop file {index}"
        );
    }

    // A git commit, and the snapshot right after it with no fsync in between.
    let repo = w.join("repo");
    let cloned = Command::new("git")
        .args(["clone", "-q", "--no-hardlinks"])
        .arg(&source)
        .arg(&repo)
        .status()
        .unwrap();
    assert!(cloned.success());
    fs::write(repo.join("committed.txt"), "in the snapshot").unwrap();
    git(&repo, &["add", "committed.txt"]);
    git(&repo, &["commit", "-q", "-m", "snapshot right after this"]);
    let after_commit = snapshot("committed");
    let committed_head = git(&repo, &["rev-parse", "HEAD"]);
    fs::write(repo.join("later.txt"), "after the snapshot").unwrap();
    git(&repo, &["add", "later.txt"]);
    git(&repo, &["commit", "-q", "-m", "after the snapshot"]);

    // A shared writer's data in a file it still has open is in the snapshot too.
    let second = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    assert_eq!(server.status()["writers"].as_u64(), Some(2));
    let mut open = File::create(second.path().join("open.txt")).unwrap();
    open.write_all(b"written, still open, never synced")
        .unwrap();
    let shared = snapshot("shared");
    let view = serde_json::json!({ "new_disk": "shared-view", "from_snapshot": "shared" });
    assert!(server.post_json("/v1/disks/main/branches", &view).is_some());
    assert_eq!(
        server.api("GET", "/v1/disks/shared-view/file", Some("/open.txt")),
        Some(b"written, still open, never synced".to_vec())
    );
    drop(open);

    // Restoring the snapshot taken right after the commit gives a whole repository.
    let restored = server.api("POST", "/v1/disks/main/snapshots/committed/restore", None);
    assert!(restored.is_some());
    for root in [&w, &second.path()] {
        let repo = root.join("repo");
        eventually("the restore", SEEN_WITHIN, || {
            !repo.join("later.txt").exists()
        });
        assert_eq!(git(&repo, &["rev-parse", "HEAD"]), committed_head);
        assert_eq!(git(&repo, &["status", "--porcelain"]), "");
        git(&repo, &["fsck", "--strict"]);
    }
    let (writer_clean, writer_printed) = writer.stop();
    let (second_clean, second_printed) = second.stop();
    assert!(writer_clean, "{writer_printed}");
    assert!(second_clean, "{second_printed}");
    let (idle, busy) = (p50(idle), p50(busy));
    assert!(idle < Duration::from_secs(1) && busy < Duration::from_secs(2));
    eprintln!(
        "snapshot p50 over 20: idle holder {idle:?}, busy holder {busy:?}; right after git \
         commit {after_commit:?}; with a shared writer {shared:?}; the busy snapshot held all \
         {} loop files closed before it was asked for",
        closed.len()
    );
}

/// A frozen holder of the whole lease is passed over. When it wakes up, what it kept back is
/// dropped and listed, it turns read-only, and from then on every fsync and directory fsync
/// answers EIO, as does closing a file whose changes were dropped. A write to a file that was open
/// before fails its close too, though a child process closed its copy first.
#[test]
fn stopped_holder_loses_its_lease_and_says_what_was_lost() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let first = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let a = first.path();
    let mut kept = File::create(a.join("kept.txt")).unwrap();
    kept.write_all(b"this was fsynced").unwrap();
    kept.sync_all().unwrap();
    drop(kept);
    let mut late = Command::new("python3")
        .args(["-c", WRITES_LATE])
        .arg(a.join("kept.txt"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut opened = [0; 5];
    late.stdout
        .as_mut()
        .unwrap()
        .read_exact(&mut opened)
        .unwrap();

    // Freeze the holder right after changes it has not shipped. Try again when its tick was
    // faster than the freeze.
    let mut round = 0;
    let (lost, close_held, held) = loop {
        round += 1;
        let lost = format!("lost-{round}");
        fs::create_dir(a.join(&lost)).unwrap();
        fs::write(a.join(&lost).join("note.txt"), "never shipped").unwrap();
        let (close_held, held) = hold_open(a.join(&lost).join("held.txt"), "held open");
        first.signal(libc::SIGSTOP);
        std::thread::sleep(Duration::from_millis(300));
        let shipped = server
            .api(
                "GET",
                "/v1/disks/main/file",
                Some(&format!("/{lost}/note.txt")),
            )
            .is_some();
        if !shipped {
            break (lost, close_held, held);
        }
        assert!(round < 5, "the changes were shipped every time");
        first.signal(libc::SIGCONT);
        close_held.send(()).unwrap();
        held.join().unwrap();
    };

    // The next writer is let in after the grace and changes the tree.
    let asked = Instant::now();
    let second = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let waited = asked.elapsed();
    let mut made = File::create(second.path().join("from-second.txt")).unwrap();
    made.write_all(b"made while the first was frozen").unwrap();
    made.sync_all().unwrap();
    drop(made);

    // The holder wakes up: what it kept back is refused, listed and gone, and it is read-only.
    first.signal(libc::SIGCONT);
    let noticed = eventually(
        "the first mount to follow the server",
        Duration::from_secs(5),
        || {
            read(a.join("from-second.txt")) == "made while the first was frozen"
                && !a.join(&lost).exists()
        },
    );
    assert_eq!(
        fs::write(a.join("more.txt"), "x").unwrap_err().kind(),
        ErrorKind::ReadOnlyFilesystem
    );
    // The kernel would answer a write to it before the mount hears of it.
    let append = OpenOptions::new().append(true).open(a.join("kept.txt"));
    assert_eq!(append.unwrap_err().kind(), ErrorKind::ReadOnlyFilesystem);
    assert_eq!(read(a.join("kept.txt")), "this was fsynced");
    for _ in 0..2 {
        let root = File::open(&a).and_then(|root| root.sync_all());
        let kept = File::open(a.join("kept.txt")).and_then(|kept| kept.sync_all());
        assert_eq!(
            (errno(root), errno(kept)),
            (Some(libc::EIO), Some(libc::EIO))
        );
    }
    close_held.send(()).unwrap();
    assert_eq!(held.join().unwrap(), Some(libc::EIO));
    let late = late.wait_with_output().unwrap();
    assert_eq!(late.stdout, b"closed: 30\n");
    fs::write(
        second.path().join("later.txt"),
        "the reader keeps following",
    )
    .unwrap();
    eventually(
        "a later change on the first mount",
        Duration::from_secs(3),
        || read(a.join("later.txt")) == "the reader keeps following",
    );
    let (first_clean, first_printed) = first.stop();
    assert!(!first_clean, "{first_printed}");
    for line in [
        "LEASE LOST".to_string(),
        format!("file-system: lost: create /{lost}\n"),
        format!("file-system: lost: create /{lost}/note.txt\n"),
        format!("file-system: lost: 13 bytes at offset 0 of /{lost}/note.txt\n"),
    ] {
        assert!(
            first_printed.contains(&line),
            "no {line:?} in: {first_printed}"
        );
    }
    let (second_clean, second_printed) = second.stop();
    assert!(second_clean, "{second_printed}");
    let mut on_server = BTreeMap::new();
    server.digest("", &mut on_server);
    let paths: Vec<&str> = on_server.keys().map(String::as_str).collect();
    assert_eq!(paths, vec!["/from-second.txt", "/kept.txt", "/later.txt"]);
    let said: Vec<&str> = first_printed
        .lines()
        .filter(|line| line.contains("LEASE LOST") || line.contains("lost:"))
        .collect();
    eprintln!(
        "frozen holder: the next writer was let in after {waited:?}; {noticed:?} after it woke up the \
         first mount showed the server's tree and was read-only. It printed:\n{}",
        said.join("\n")
    );
}

/// The kernel hands a file's time to the mount by itself, as root, once it wrote the file's bytes back
/// in the background, and never again.
#[test]
fn a_time_the_kernel_sends_in_the_background_reaches_the_other_mount() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let first = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let a = first.path();
    for index in 0..5 {
        let mut file = File::create(a.join(format!("{index}.bin"))).unwrap();
        std::thread::sleep(Duration::from_millis(20));
        file.write_all(&[7u8; 300_000]).unwrap();
        assert_eq!(unsafe { libc::syncfs(file.as_raw_fd()) }, 0);
    }
    let second = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    agree(&a, &second.path(), SEEN_WITHIN);
    let (clean, printed) = first.stop();
    assert!(clean, "{printed}");
}

/// A time set without opening the file is kept back for up to a second. What another mount does to the
/// file meanwhile does not undo it, unless that is a later write.
#[test]
fn a_time_kept_back_outlives_what_another_mount_does_to_the_file() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let first = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let second = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let (a, b) = (first.path(), second.path());
    for index in 0..10 {
        fs::write(a.join(format!("{index}.txt")), "made by a").unwrap();
    }
    agree(&a, &b, SEEN_WITHIN);
    let time = |root: &Path, name: &str| fs::metadata(root.join(name)).unwrap().mtime();
    for (mine, other) in [(&a, &b), (&b, &a)] {
        for index in 0..5 {
            let name = format!("{index}.txt");
            set_mtime(&mine.join(&name), 1_000_000 + index).unwrap();
            let mode = std::os::unix::fs::PermissionsExt::from_mode(0o600);
            fs::set_permissions(other.join(&name), mode).unwrap();
            assert_eq!(time(mine, &name), 1_000_000 + index);
        }
        for index in 5..10 {
            let name = format!("{index}.txt");
            set_mtime(&mine.join(&name), 1_000_000).unwrap();
            fs::write(other.join(&name), "written after that").unwrap();
        }
        std::thread::sleep(Duration::from_millis(1500));
        agree(&a, &b, SEEN_WITHIN);
        for index in 0..5 {
            assert_eq!(time(mine, &format!("{index}.txt")), 1_000_000 + index);
        }
        for index in 5..10 {
            assert_ne!(time(mine, &format!("{index}.txt")), 1_000_000);
        }
    }
}

/// With little room left a new file goes past the kernel's cache, and the kernel does not see that its
/// time moves.
#[test]
fn a_file_written_with_little_room_left_shows_one_time() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let first = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let limits = serde_json::json!({ "limits": { "bytes": 50 << 20 } });
    server.send_json("PUT", "/v1/disks/main", &limits).unwrap();
    std::thread::sleep(Duration::from_millis(1500));
    let a = first.path();
    let mut file = File::create(a.join("log")).unwrap();
    std::thread::sleep(Duration::from_millis(20));
    file.write_all(b"a line").unwrap();
    let reader = File::open(a.join("log")).unwrap();
    drop(file);
    let second = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let mut said = String::new();
    (&reader).read_to_string(&mut said).unwrap();
    assert_eq!(said, "a line");
    drop(reader);
    agree(&a, &second.path(), SEEN_WITHIN);
}

/// A file that went past the kernel's cache is opened again as its last descriptor closes: what is
/// opened then can be read, also after the kernel looked the name up again.
#[test]
fn a_file_opened_as_it_is_closed_can_be_read() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let mount = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let limits = serde_json::json!({ "limits": { "bytes": 50 << 20 } });
    server.send_json("PUT", "/v1/disks/main", &limits).unwrap();
    std::thread::sleep(Duration::from_millis(1500));
    for round in 0..1_000 {
        let at = mount.path().join(format!("file-{}", round % 20));
        fs::write(&at, b"a line").unwrap();
        let mut opened = File::open(&at).unwrap();
        std::thread::sleep(Duration::from_micros(300));
        fs::metadata(&at).unwrap();
        drop(File::open(&at).unwrap());
        let mut said = String::new();
        let read = opened.read_to_string(&mut said);
        assert_eq!((read.ok(), &said[..]), (Some(6), "a line"), "{round}");
    }
}

#[test]
fn two_writers_see_each_other() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let started = Instant::now();
    let first = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let alone = started.elapsed();
    let a = first.path();
    fs::create_dir(a.join("docs")).unwrap();
    fs::write(a.join("docs/one.txt"), "one, written by a").unwrap();
    fs::write(a.join("docs/two.txt"), "two, written by a").unwrap();
    fs::write(a.join("docs/big.bin"), vec![7u8; 3 << 20]).unwrap();

    // The second writer is let in once the first has shipped what it kept back.
    let started = Instant::now();
    let second = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let joined = started.elapsed();
    let b = second.path();
    assert_eq!(read(b.join("docs/one.txt")), "one, written by a");
    assert_eq!(
        fs::read(b.join("docs/big.bin")).unwrap(),
        vec![7u8; 3 << 20]
    );
    let status = server.status();
    assert_eq!(
        (status["lease_holder"].as_str(), status["writers"].as_u64()),
        (None, Some(2))
    );

    // New files, edits that change the size and edits that do not, in both directions.
    fs::write(a.join("docs/three.txt"), "three, written by a").unwrap();
    let created = eventually("a's new file on b", SEEN_WITHIN, || {
        read(b.join("docs/three.txt")) == "three, written by a"
    });
    assert_eq!(read(a.join("docs/one.txt")), "one, written by a");
    fs::write(b.join("docs/one.txt"), "one, rewritten by b and longer now").unwrap();
    let edited = eventually("b's edit on a", SEEN_WITHIN, || {
        read(a.join("docs/one.txt")) == "one, rewritten by b and longer now"
    });
    fs::write(b.join("docs/one.txt"), "one, rewritten by B AND LONGER NOW").unwrap();
    eventually("b's same-size edit on a", SEEN_WITHIN, || {
        read(a.join("docs/one.txt")) == "one, rewritten by B AND LONGER NOW"
    });
    fs::write(a.join("docs/one.txt"), "short").unwrap();
    eventually("a's shorter edit on b", SEEN_WITHIN, || {
        read(b.join("docs/one.txt")) == "short"
    });
    let mut append = OpenOptions::new()
        .append(true)
        .open(b.join("docs/two.txt"))
        .unwrap();
    append.write_all(b", appended by b").unwrap();
    drop(append);
    eventually("b's append on a", SEEN_WITHIN, || {
        read(a.join("docs/two.txt")) == "two, written by a, appended by b"
    });

    // Both make the same name at the same moment: exactly one of them gets it.
    let mut refused = 0;
    for round in 0..30 {
        let barrier = Barrier::new(2);
        let make = |root: &Path| {
            barrier.wait();
            let made = OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(root.join(format!("docs/race-{round}")));
            made.map(drop).map_err(|error| error.kind())
        };
        let (by_a, by_b) = std::thread::scope(|scope| {
            let by_a = scope.spawn(|| make(&a));
            let by_b = scope.spawn(|| make(&b));

            (by_a.join().unwrap(), by_b.join().unwrap())
        });
        assert!(
            matches!(
                (&by_a, &by_b),
                (Ok(()), Err(ErrorKind::AlreadyExists)) | (Err(ErrorKind::AlreadyExists), Ok(()))
            ),
            "round {round}: a got {by_a:?}, b got {by_b:?}"
        );
        refused += 1;
    }
    assert_eq!(
        fs::create_dir(b.join("docs")).unwrap_err().kind(),
        ErrorKind::AlreadyExists
    );

    // Rename and delete on one side show on the other, and the server's errors come through.
    fs::rename(a.join("docs/three.txt"), a.join("docs/moved.txt")).unwrap();
    let renamed = eventually("a's rename on b", SEEN_WITHIN, || {
        !b.join("docs/three.txt").exists()
            && read(b.join("docs/moved.txt")) == "three, written by a"
    });
    fs::remove_file(b.join("docs/moved.txt")).unwrap();
    let deleted = eventually("b's delete on a", SEEN_WITHIN, || {
        !a.join("docs/moved.txt").exists()
    });
    fs::create_dir(a.join("full")).unwrap();
    fs::write(a.join("full/inside"), "x").unwrap();
    eventually("a's directory on b", SEEN_WITHIN, || {
        b.join("full/inside").exists()
    });
    assert_eq!(
        fs::remove_dir(b.join("full")).unwrap_err().kind(),
        ErrorKind::DirectoryNotEmpty
    );
    fs::remove_file(a.join("full/inside")).unwrap();
    assert_eq!(
        fs::remove_file(b.join("full/inside")).unwrap_err().kind(),
        ErrorKind::NotFound
    );

    // A file open on a and deleted on b stays readable through the open handle, as on a local
    // filesystem: what a has read, and what it never read, which the server still keeps.
    let mut small = File::open(a.join("docs/two.txt")).unwrap();
    let mut before = String::new();
    small.read_to_string(&mut before).unwrap();
    fs::write(b.join("docs/unread.bin"), vec![9u8; 3 << 20]).unwrap();
    eventually("b's big file on a", SEEN_WITHIN, || {
        fs::metadata(a.join("docs/unread.bin")).is_ok_and(|meta| meta.len() == 3 << 20)
    });
    let mut big = File::open(a.join("docs/unread.bin")).unwrap();
    fs::remove_file(b.join("docs/two.txt")).unwrap();
    fs::remove_file(b.join("docs/unread.bin")).unwrap();
    eventually("b's deletes on a", SEEN_WITHIN, || {
        !a.join("docs/two.txt").exists() && !a.join("docs/unread.bin").exists()
    });
    let mut again = String::new();
    File::open(format!(
        "/proc/self/fd/{}",
        std::os::fd::AsRawFd::as_raw_fd(&small)
    ))
    .unwrap()
    .read_to_string(&mut again)
    .unwrap();
    assert_eq!(again, before);
    let mut unread = Vec::new();
    big.read_to_end(&mut unread).unwrap();
    assert!(
        unread == vec![9u8; 3 << 20],
        "the unread file came back other"
    );
    drop((small, big));

    // Links of both kinds, and a change of mode.
    std::os::unix::fs::symlink("one.txt", a.join("docs/soft")).unwrap();
    fs::hard_link(b.join("docs/one.txt"), b.join("docs/hard")).unwrap();
    fs::set_permissions(
        a.join("docs/one.txt"),
        std::os::unix::fs::PermissionsExt::from_mode(0o600),
    )
    .unwrap();
    eventually("links and mode on both", SEEN_WITHIN, || {
        let linked = |root: &Path| {
            fs::metadata(root.join("docs/hard")).is_ok_and(|meta| {
                std::os::unix::fs::MetadataExt::nlink(&meta) == 2
                    && std::os::unix::fs::MetadataExt::mode(&meta) & 0o777 == 0o600
            }) && read(root.join("docs/soft")) == "short"
        };

        linked(&a) && linked(&b)
    });

    // Both unmount: every mount saw the same disk, and it is what the server has.
    agree(&a, &b, SEEN_WITHIN);
    let seen = digest(&a);
    let (first_clean, first_printed) = first.stop();
    let (second_clean, second_printed) = second.stop();
    assert!(first_clean, "first client failed: {first_printed}");
    assert!(second_clean, "second client failed: {second_printed}");
    assert!(
        first_printed.contains("lease=whole") && first_printed.contains("lease is now shared"),
        "{first_printed}"
    );
    assert!(second_printed.contains("lease=shared"), "{second_printed}");
    let mut on_server = BTreeMap::new();
    server.digest("", &mut on_server);
    let on_server: BTreeMap<String, (u64, String)> = on_server
        .into_iter()
        .map(|(path, (_, size, hash))| (path, (size, hash)))
        .collect();
    assert_eq!(on_server, seen);
    eprintln!(
        "a lone mount came up in {alone:?}, the second writer in {joined:?}; seen on the other mount: \
         create {created:?}, edit {edited:?}, rename {renamed:?}, delete {deleted:?}; \
         {refused} of 30 same-name races ended with one EEXIST"
    );
}

#[test]
#[ignore]
fn two_writers_stress() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let first = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let second = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let (a, b) = (first.path(), second.path());
    let stop = AtomicBool::new(false);
    let (kept_by_a, kept_by_b) = std::thread::scope(|scope| {
        let by_a = scope.spawn(|| hammer(&a, "a", 0, &stop));
        let by_b = scope.spawn(|| hammer(&b, "b", 1_000_000, &stop));
        std::thread::sleep(STRESS);
        stop.store(true, Ordering::Relaxed);

        (by_a.join().unwrap(), by_b.join().unwrap())
    });
    let agreed = agree(&a, &b, Duration::from_secs(5));
    let (seen_by_a, seen_by_b) = (digest(&a), digest(&b));
    let (first_clean, first_printed) = first.stop();
    let (second_clean, second_printed) = second.stop();
    assert!(first_clean, "first client failed: {first_printed}");
    assert!(second_clean, "second client failed: {second_printed}");

    let mut on_server = BTreeMap::new();
    server.digest("", &mut on_server);
    let mut inodes: Vec<u64> = on_server.values().map(|(ino, _, _)| *ino).collect();
    inodes.sort_unstable();
    inodes.dedup();
    assert_eq!(
        inodes.len(),
        on_server.len(),
        "two files share an inode number"
    );
    for (path, body) in kept_by_a.iter().chain(&kept_by_b) {
        let stored = server.api("GET", "/v1/disks/main/file", Some(path));
        assert_eq!(
            stored.as_ref(),
            Some(body),
            "{path} is not what its writer left"
        );
    }
    let listed: BTreeMap<String, (u64, String)> = on_server
        .iter()
        .map(|(path, (_, size, hash))| (path.clone(), (*size, hash.clone())))
        .collect();
    assert_eq!(listed, seen_by_a, "the server differs from the first mount");
    assert_eq!(
        listed, seen_by_b,
        "the server differs from the second mount"
    );
    let contested = listed.keys().filter(|path| path.starts_with("/shared/"));
    eprintln!(
        "{STRESS:?} of two writers: {} files on the server, {} of them in the contested folder, \
         {} + {} files checked against what their writer left, mounts agreed {agreed:?} after the \
         last write, next inode {}",
        listed.len(),
        contested.count(),
        kept_by_a.len(),
        kept_by_b.len(),
        server.status()["next_ino"]
    );
    eprintln!(
        "first: {}",
        first_printed.lines().last().unwrap_or_default()
    );
    eprintln!(
        "second: {}",
        second_printed.lines().last().unwrap_or_default()
    );
}

#[test]
fn whole_lease_returns_when_the_second_writer_leaves() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let first = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let holder = server.status()["lease_holder"].as_str().map(str::to_string);
    let mut joins = Vec::new();
    for round in 0..3 {
        fs::write(first.path().join(format!("round-{round}")), "kept back").unwrap();
        let started = Instant::now();
        let second = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
        joins.push(started.elapsed());
        assert_eq!(
            read(second.path().join(format!("round-{round}"))),
            "kept back"
        );
        assert_eq!(server.status()["lease_holder"].as_str(), None);
        assert!(second.stop().0);
        if round < 2 {
            eventually("the whole lease", Duration::from_secs(15), || {
                server.status()["lease_holder"].as_str().map(str::to_string) == holder
            });
        }
    }
    let left = Instant::now();
    let back = eventually("the whole lease", Duration::from_secs(15), || {
        server.status()["lease_holder"].as_str().map(str::to_string) == holder
    });
    assert!(back > Duration::from_secs(8), "{back:?}");
    let (clean, printed) = first.stop();
    assert!(clean, "client failed: {printed}");
    assert_eq!(
        printed.matches("lease is now whole").count(),
        3,
        "{printed}"
    );
    let flushes: Vec<&str> = printed
        .lines()
        .filter_map(|line| line.split_once("flushed in "))
        .map(|(_, took)| took)
        .collect();
    eprintln!(
        "second writer mounts, three times: {joins:?} each from start to mounted; the holder flushed in \
         {flushes:?}; whole lease back {back:?} after the second writer left ({:?} measured from its stop)",
        left.elapsed()
    );
}

/// An operator takes the lease away from a holder that is stuck with changes it never shipped:
/// the API lists it, releases it, and the holder drops what it kept back, says so, and turns
/// read-only while the disk stays writable for others.
#[test]
fn admin_force_release_turns_holder_read_only() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let holder = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let a = holder.path();
    fs::write(a.join("kept.txt"), "shipped").unwrap();
    File::open(a.join("kept.txt")).unwrap().sync_all().unwrap();
    let clients: serde_json::Value =
        serde_json::from_slice(&server.api("GET", "/v1/disks/main/clients", None).unwrap())
            .unwrap();
    let client = clients["clients"][0]["client"]
        .as_str()
        .unwrap()
        .to_string();
    assert_eq!(clients["clients"][0]["lease"], "whole");

    // Freeze the holder right after a change it has not shipped. Again when its tick won.
    let mut round = 0;
    let stuck = loop {
        round += 1;
        let stuck = format!("stuck-{round}.txt");
        fs::write(a.join(&stuck), "never shipped").unwrap();
        holder.signal(libc::SIGSTOP);
        std::thread::sleep(Duration::from_millis(300));
        let shipped = server.api("GET", "/v1/disks/main/file", Some(&format!("/{stuck}")));
        if shipped.is_none() {
            break stuck;
        }
        assert!(round < 5, "the change was shipped every time");
        holder.signal(libc::SIGCONT);
    };
    let released = server.post_json(
        "/v1/disks/main/leases/release",
        &serde_json::json!({ "client": client }),
    );
    assert!(released.is_some());
    let leases: serde_json::Value =
        serde_json::from_slice(&server.api("GET", "/v1/disks/main/leases", None).unwrap()).unwrap();
    assert_eq!(leases["whole"], serde_json::Value::Null);
    assert_eq!(leases["writers"], serde_json::json!([]));
    holder.signal(libc::SIGCONT);
    eventually(
        "the holder to drop its change and turn read-only",
        Duration::from_secs(10),
        || {
            let refused = fs::write(a.join("more.txt"), "x");
            !a.join(&stuck).exists()
                && refused.is_err_and(|error| error.kind() == ErrorKind::ReadOnlyFilesystem)
        },
    );
    assert_eq!(read(a.join("kept.txt")), "shipped");
    let other = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    fs::write(other.path().join("after.txt"), "the disk stays writable").unwrap();
    File::open(other.path().join("after.txt"))
        .unwrap()
        .sync_all()
        .unwrap();
    assert!(other.stop().0);
    let (clean, printed) = holder.stop();
    assert!(
        !clean,
        "a mount that dropped changes exits non-zero: {printed}"
    );
    assert!(
        printed.contains("LEASE LOST") && printed.contains(&format!("create /{stuck}")),
        "{printed}"
    );
}

/// fcntl `command` (F_SETLK, F_SETLKW or their F_OFD_ forms) on `file` of `typ` on bytes
/// `start..start + len`. The errno on failure.
fn set_lock(file: &File, typ: i32, start: i64, len: i64, command: i32) -> Result<(), i32> {
    let mut lock: libc::flock = unsafe { std::mem::zeroed() };
    lock.l_type = typ as i16;
    lock.l_whence = libc::SEEK_SET as i16;
    lock.l_start = start;
    lock.l_len = len;
    match unsafe { libc::fcntl(file.as_raw_fd(), command, &lock) } {
        0 => Ok(()),
        _ => Err(std::io::Error::last_os_error().raw_os_error().unwrap_or(0)),
    }
}

/// fcntl F_GETLK on `file`: the type and pid of the lock in the way of a write lock on
/// `start..start + len`.
fn lock_in_the_way(file: &File, start: i64, len: i64) -> (i32, i32) {
    let mut lock: libc::flock = unsafe { std::mem::zeroed() };
    lock.l_type = libc::F_WRLCK as i16;
    lock.l_whence = libc::SEEK_SET as i16;
    lock.l_start = start;
    lock.l_len = len;
    assert_eq!(
        unsafe { libc::fcntl(file.as_raw_fd(), libc::F_GETLK, &mut lock) },
        0
    );

    (i32::from(lock.l_type), lock.l_pid)
}

/// fcntl and flock locks taken on one mount exclude those of another: a conflicting lock is
/// refused, F_GETLK shows it, a waiting lock gets it once it goes, a close gives locks up (a
/// flock as the kernel releases the file, just after the close), and the locks of a mount that
/// dies go within the grace.
#[test]
fn fcntl_lock_excludes_across_mounts() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let first = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let second = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    fs::write(first.path().join("db"), "data").unwrap();
    eventually("the file on b", SEEN_WITHIN, || {
        second.path().join("db").exists()
    });
    let open = |mount: &Mount| {
        let path = mount.path().join("db");
        OpenOptions::new()
            .read(true)
            .write(true)
            .open(path)
            .unwrap()
    };
    let (on_a, on_b) = (open(&first), open(&second));

    set_lock(&on_a, libc::F_WRLCK, 0, 10, libc::F_SETLK).unwrap();
    assert_eq!(
        set_lock(&on_b, libc::F_WRLCK, 5, 1, libc::F_SETLK),
        Err(libc::EAGAIN)
    );
    assert_eq!(
        set_lock(&on_b, libc::F_RDLCK, 9, 5, libc::F_SETLK),
        Err(libc::EAGAIN)
    );
    assert_eq!(lock_in_the_way(&on_b, 0, 1), (libc::F_WRLCK, 0));
    set_lock(&on_b, libc::F_RDLCK, 20, 10, libc::F_SETLK).unwrap();
    let waited = std::thread::scope(|scope| {
        let waiting = scope.spawn(|| {
            let started = Instant::now();
            set_lock(&on_b, libc::F_WRLCK, 0, 10, libc::F_SETLKW).unwrap();
            started.elapsed()
        });
        std::thread::sleep(Duration::from_millis(300));
        assert!(!waiting.is_finished(), "the waiting lock did not wait");
        set_lock(&on_a, libc::F_UNLCK, 0, 10, libc::F_SETLK).unwrap();

        waiting.join().unwrap()
    });
    assert!(waited < Duration::from_secs(2), "{waited:?}");
    assert_eq!(
        set_lock(&on_a, libc::F_RDLCK, 0, 1, libc::F_SETLK),
        Err(libc::EAGAIN)
    );
    drop(on_b);
    set_lock(&on_a, libc::F_WRLCK, 0, 0, libc::F_SETLK).unwrap();
    set_lock(&on_a, libc::F_UNLCK, 0, 0, libc::F_SETLK).unwrap();

    let flocked = open(&first);
    assert_eq!(
        unsafe { libc::flock(flocked.as_raw_fd(), libc::LOCK_EX) },
        0
    );
    let other = open(&second);
    let try_flock =
        |file: &File| unsafe { libc::flock(file.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) };
    assert_eq!(try_flock(&other), -1);
    drop(flocked);
    eventually("the flock to go with its file", SEEN_WITHIN, || {
        try_flock(&other) == 0
    });
    drop(other);

    eventually("the flock on b to go", SEEN_WITHIN, || {
        set_lock(&on_a, libc::F_WRLCK, 0, 0, libc::F_SETLK).is_ok()
    });
    let on_b = open(&second);
    assert_eq!(
        set_lock(&on_b, libc::F_WRLCK, 0, 1, libc::F_SETLK),
        Err(libc::EAGAIN)
    );
    first.kill();
    drop(on_a);
    let freed = eventually(
        "the dead mount's lock to go",
        Duration::from_secs(15),
        || set_lock(&on_b, libc::F_WRLCK, 0, 1, libc::F_SETLK).is_ok(),
    );
    eprintln!("a dead mount's lock went after {freed:?} (grace 5 s)");
    drop(on_b);
    assert!(second.stop().0);
}

/// A python3 process that takes an OFD write lock on bytes 0..10 of `path` with F_OFD_SETLKW,
/// prints `locked` once it has it and with `alarm` raises out of the wait after a second.
fn ofd_waiter(path: &Path, alarm: bool) -> std::process::Child {
    let code = r#"
import fcntl, os, signal, struct, sys
class Interrupted(Exception): pass
def interrupted(*_): raise Interrupted()
signal.signal(signal.SIGALRM, interrupted)
fd = os.open(sys.argv[1], os.O_RDWR)
if sys.argv[2] == "alarm": signal.alarm(1)
try:
    fcntl.fcntl(fd, fcntl.F_OFD_SETLKW, struct.pack("hhqqi4x", fcntl.F_WRLCK, 0, 0, 10, 0))
    print("locked", flush=True)
except Interrupted:
    print("interrupted", flush=True)
"#;
    let mode = if alarm { "alarm" } else { "wait" };
    Command::new("python3")
        .args(["-I", "-c", code])
        .arg(path)
        .arg(mode)
        .stdout(std::process::Stdio::piped())
        .spawn()
        .unwrap()
}

/// 200 times: locks `path` on one descriptor, writes, closes it and takes the lock on another at
/// once. In a process of its own, as a child another test starts here would hold a copy of the
/// closed descriptor, and so its lock, until it runs its program.
fn ofd_close_rounds(path: &Path) -> std::process::Output {
    let code = r#"
import fcntl, os, struct, sys
def lock(fd, kind): fcntl.fcntl(fd, fcntl.F_OFD_SETLK, struct.pack("hhqqi4x", kind, 0, 0, 10, 0))
one = os.open(sys.argv[1], os.O_RDWR)
for turn in range(200):
    closing = os.open(sys.argv[1], os.O_RDWR)
    lock(closing, fcntl.F_WRLCK)
    os.pwrite(closing, b"written under the lock", 0)
    os.close(closing)
    try: lock(one, fcntl.F_WRLCK)
    except BlockingIOError: sys.exit(f"round {turn}: the lock of a closed descriptor is in the way")
    lock(one, fcntl.F_UNLCK)
"#;

    Command::new("python3")
        .args(["-I", "-c", code])
        .arg(path)
        .output()
        .unwrap()
}

/// Waits up to `limit` for `child` to exit and answers how long it took, None when it did not.
fn exited_within(child: &mut std::process::Child, limit: Duration) -> Option<Duration> {
    let started = Instant::now();
    while started.elapsed() < limit {
        if child.try_wait().unwrap().is_some() {
            return Some(started.elapsed());
        }
        std::thread::sleep(Duration::from_millis(10));
    }

    None
}

/// Open file description (OFD) locks, as xfstests generic/478 takes them: two descriptors of
/// one mount and descriptors of two mounts exclude each other, a waiting F_OFD_SETLKW gets the
/// lock once it goes, a close gives the lock up before the mount answers the next lock call,
/// and a waiter that is killed or interrupted ends at once and never takes the lock later.
#[test]
fn ofd_locks_wait_and_a_killed_waiter_ends() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let first = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let second = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    fs::write(first.path().join("ofd"), "data").unwrap();
    eventually("the file on b", SEEN_WITHIN, || {
        second.path().join("ofd").exists()
    });
    let open = |mount: &Mount| {
        let path = mount.path().join("ofd");
        OpenOptions::new()
            .read(true)
            .write(true)
            .open(path)
            .unwrap()
    };
    let (one, two) = (open(&first), open(&first));
    set_lock(&one, libc::F_WRLCK, 0, 10, libc::F_OFD_SETLK).unwrap();
    assert_eq!(
        set_lock(&two, libc::F_WRLCK, 5, 1, libc::F_OFD_SETLK),
        Err(libc::EAGAIN)
    );
    let waited = std::thread::scope(|scope| {
        let waiting = scope.spawn(|| {
            let started = Instant::now();
            set_lock(&two, libc::F_WRLCK, 0, 10, libc::F_OFD_SETLKW).unwrap();
            started.elapsed()
        });
        std::thread::sleep(Duration::from_millis(300));
        assert!(!waiting.is_finished(), "the waiting OFD lock did not wait");
        set_lock(&one, libc::F_UNLCK, 0, 10, libc::F_OFD_SETLK).unwrap();

        waiting.join().unwrap()
    });
    assert!(waited < Duration::from_secs(2), "{waited:?}");

    set_lock(&two, libc::F_UNLCK, 0, 10, libc::F_OFD_SETLK).unwrap();
    let on_b = open(&second);
    set_lock(&on_b, libc::F_WRLCK, 0, 10, libc::F_OFD_SETLK).unwrap();

    let path = first.path().join("ofd");
    let mut killed = ofd_waiter(&path, false);
    std::thread::sleep(Duration::from_millis(500));
    assert!(
        killed.try_wait().unwrap().is_none(),
        "the OFD waiter did not wait"
    );
    killed.kill().unwrap();
    let died = exited_within(&mut killed, Duration::from_secs(2));
    let mut interrupted = ofd_waiter(&path, true);
    let ended = exited_within(&mut interrupted, Duration::from_secs(3));
    if died.is_none() || ended.is_none() {
        first.kill();
        panic!("an OFD waiter did not end: killed {died:?}, interrupted {ended:?}");
    }
    eprintln!("a killed OFD waiter ended in {died:?}, an interrupted one in {ended:?} (alarm 1 s)");
    set_lock(&on_b, libc::F_UNLCK, 0, 10, libc::F_OFD_SETLK).unwrap();
    let (killed, interrupted) = (killed.wait_with_output(), interrupted.wait_with_output());
    let printed = String::from_utf8(interrupted.unwrap().stdout).unwrap();
    assert_eq!(printed, "interrupted\n");
    assert!(killed.unwrap().stdout.is_empty());
    std::thread::sleep(Duration::from_millis(300));
    let fresh = open(&second);
    assert_eq!(lock_in_the_way(&fresh, 0, 10).0, libc::F_UNLCK);

    drop(two);
    let rounds = ofd_close_rounds(&path);
    assert!(rounds.status.success(), "{rounds:?}");
    let closing = open(&first);
    set_lock(&closing, libc::F_WRLCK, 0, 10, libc::F_OFD_SETLK).unwrap();
    drop(closing);
    eventually("a closed descriptor's OFD lock to go", SEEN_WITHIN, || {
        set_lock(&on_b, libc::F_WRLCK, 0, 10, libc::F_OFD_SETLK).is_ok()
    });
    drop((on_b, fresh, one));
    assert!(first.stop().0);
    assert!(second.stop().0);
}

/// Runs `code` in python3 with sqlite3 and `args` in `sys.argv[1:]`; panics on failure, answers
/// what it printed.
fn sqlite(code: &str, args: &[&str]) -> String {
    let output = Command::new("python3")
        .args(["-I", "-c", code])
        .args(args)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{args:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );

    String::from_utf8(output.stdout).unwrap()
}

const SQLITE_WRITER: &str = r#"
import sqlite3, sys
path, who, rows = sys.argv[1], sys.argv[2], int(sys.argv[3])
con = sqlite3.connect(path, timeout=120, isolation_level=None)
con.execute("pragma synchronous=full")
for n in range(rows):
    con.execute("begin immediate")
    con.execute("insert into t values (?, ?)", (who, n))
    con.execute("commit")
con.close()
"#;

const SQLITE_CHECK: &str = r#"
import sqlite3, sys
con = sqlite3.connect(sys.argv[1], timeout=120)
print(con.execute("pragma integrity_check").fetchone()[0], con.execute("select count(*), count(distinct who || n) from t").fetchone())
"#;

/// Three mounts write one SQLite database at the same time in rollback-journal mode (journal
/// deleted or truncated): every committed row is there and `integrity_check` says ok on every
/// mount. SQLite's own fcntl locks, held across mounts by the server, keep the writers in
/// turn. Mounts that write one file together run without the kernel's writeback cache, as for
/// appends. WAL keeps its index in shared memory, which mounts do not share: WAL is for one
/// mount at a time (`sqlite_wal_survives_remount_on_other_mount`).
#[test]
fn sqlite_on_three_mounts_at_once() {
    const ROWS: usize = 40;
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let flags = ["--no-writeback-cache"];
    let mounts: Vec<Mount> = (0..3)
        .map(|_| Mount::start(&server.mounts, &server.token(), &flags).unwrap())
        .collect();
    for mode in ["delete", "truncate"] {
        let db = format!("{mode}.db");
        let first = mounts[0].path().join(&db);
        let setup = format!(
            "import sqlite3, sys\ncon = sqlite3.connect(sys.argv[1])\n\
             con.execute('pragma journal_mode={mode}')\n\
             con.execute('create table t (who text, n integer)')\ncon.commit()"
        );
        sqlite(&setup, &[first.to_str().unwrap()]);
        for mount in &mounts {
            eventually("the database on every mount", SEEN_WITHIN, || {
                mount.path().join(&db).exists()
            });
        }
        let started = Instant::now();
        std::thread::scope(|scope| {
            for (index, mount) in mounts.iter().enumerate() {
                let path = mount.path().join(&db);
                let who = format!("m{index}");
                scope.spawn(move || {
                    let rows = ROWS.to_string();
                    sqlite(SQLITE_WRITER, &[path.to_str().unwrap(), &who, &rows])
                });
            }
        });
        let took = started.elapsed();
        let want = format!("ok ({0}, {0})\n", 3 * ROWS);
        for mount in &mounts {
            let path = mount.path().join(&db);
            assert_eq!(
                sqlite(SQLITE_CHECK, &[path.to_str().unwrap()]),
                want,
                "{mode}"
            );
        }
        eprintln!(
            "sqlite journal_mode={mode}: {} transactions from three mounts in {took:?}, \
             integrity ok",
            3 * ROWS
        );
    }
    for mount in mounts {
        assert!(mount.stop().0);
    }
}

/// A WAL database left with frames not checkpointed by a writer that died opens on another
/// mount after the first unmounted: SQLite recovers the WAL and every committed row is there.
#[test]
fn sqlite_wal_survives_remount_on_other_mount() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let first = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let db = first.path().join("state.db");
    let writer = r#"
import os, sqlite3, sys
con = sqlite3.connect(sys.argv[1], isolation_level=None)
con.execute("pragma journal_mode=wal")
con.execute("pragma wal_autocheckpoint=0")
con.execute("create table t (n integer)")
for n in range(100):
    con.execute("insert into t values (?)", (n,))
assert os.path.getsize(sys.argv[1] + "-wal") > 0
os._exit(0)
"#;
    sqlite(writer, &[db.to_str().unwrap()]);
    assert!(first.stop().0);
    let second = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let db = second.path().join("state.db");
    let check = r#"
import sqlite3, sys
con = sqlite3.connect(sys.argv[1])
print(con.execute("pragma integrity_check").fetchone()[0], con.execute("select count(*) from t").fetchone()[0])
"#;
    assert_eq!(sqlite(check, &[db.to_str().unwrap()]), "ok 100\n");
    assert!(second.stop().0);
}

/// What `file-system status <mountpoint>` answers, as JSON.
fn mount_status(mountpoint: &Path) -> serde_json::Value {
    let output = Command::new(env!("CARGO_BIN_EXE_file-system"))
        .arg("status")
        .arg(mountpoint)
        .output()
        .unwrap();
    assert!(output.status.success(), "file-system status failed");

    serde_json::from_slice(&output.stdout).unwrap()
}

/// Runs a `file-system mount` that must fail to start, and returns what it printed.
fn mount_refused(server: &Server, extra: &[&str]) -> String {
    let dir = tempfile::tempdir().unwrap();
    fs::create_dir(dir.path().join("mnt")).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_file-system"))
        .args(["mount", "--server", &server.mounts, "--cache-dir"])
        .arg(dir.path().join("cache"))
        .args(extra)
        .arg(dir.path().join("mnt"))
        .env("FILE_SYSTEM_TOKEN", server.token())
        .output()
        .unwrap();
    assert!(!output.status.success(), "the mount started");

    String::from_utf8_lossy(&output.stderr).into_owned()
}

/// A mount with `--exclusive` holds the disk alone: a writable mount made then joins read-only
/// and says why, an API write and a second exclusive mount are refused, and readers see what
/// it writes. Once it is gone others write again, and an exclusive mount is refused while
/// they do.
#[test]
fn exclusive_mount_makes_others_read_only() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let holder = Mount::start(&server.mounts, &server.token(), &["--exclusive"]).unwrap();
    let other = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let (a, b) = (holder.path(), other.path());
    let leases: serde_json::Value = serde_json::from_slice(
        &server
            .api("GET", "/v1/disks/main/delegations", None)
            .unwrap(),
    )
    .unwrap();
    assert!(leases["exclusive"].is_string(), "{leases}");
    let status = mount_status(&b);
    assert_eq!(status["read_only"], true, "{status}");
    let reason = status["read_only_reason"].as_str().unwrap();
    assert!(reason.contains("exclusively"), "{reason}");
    let refused = fs::write(b.join("from-b.txt"), "no").unwrap_err();
    assert_eq!(refused.raw_os_error(), Some(libc::EROFS));
    assert!(!server.put("/from-api.txt", b"no"));
    let printed = mount_refused(&server, &["--exclusive"]);
    assert!(printed.contains("exclusively"), "{printed}");

    let mut file = File::create(a.join("from-a.txt")).unwrap();
    file.write_all(b"written alone").unwrap();
    file.sync_all().unwrap();
    drop(file);
    eventually("the exclusive mount's file on b", SEEN_WITHIN, || {
        fs::read(b.join("from-a.txt")).is_ok_and(|bytes| bytes == b"written alone")
    });
    assert!(holder.stop().0);
    drop(other);

    let writer = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    fs::write(writer.path().join("after.txt"), "shared again").unwrap();
    assert!(server.put("/from-api.txt", b"yes"));
    let printed = mount_refused(&server, &["--exclusive"]);
    assert!(printed.contains("--force"), "{printed}");
}

/// `--exclusive --force` takes the disk from the mount that holds it while that one is frozen
/// with a change it never shipped: the new mount writes, and the old one, thawed, says it lost
/// the change, turns read-only and answers EIO to every fsync.
#[test]
fn force_takes_over_and_old_holder_gets_eio() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let old = Mount::start(&server.mounts, &server.token(), &["--exclusive"]).unwrap();
    let root = old.path();
    let mut round = 0;
    loop {
        round += 1;
        let name = format!("stuck-{round}.txt");
        fs::write(root.join(&name), "never shipped").unwrap();
        old.signal(libc::SIGSTOP);
        std::thread::sleep(Duration::from_millis(300));
        if server.read(&format!("/{name}")).is_none() {
            break;
        }
        assert!(round < 5, "the change was shipped every time");
        old.signal(libc::SIGCONT);
    }
    let new = Mount::start(&server.mounts, &server.token(), &["--exclusive", "--force"]).unwrap();
    let mut taken = File::create(new.path().join("taken.txt")).unwrap();
    taken.write_all(b"the new holder").unwrap();
    taken.sync_all().unwrap();
    drop(taken);
    old.signal(libc::SIGCONT);
    let status = eventually_status(&root, |status| status["lost"] == true);
    assert_eq!(status["read_only"], true, "{status}");
    let failed = File::open(&root).unwrap().sync_all().unwrap_err();
    assert_eq!(failed.raw_os_error(), Some(libc::EIO));
    assert_eq!(server.read("/taken.txt"), Some(b"the new holder".to_vec()));
    assert_eq!(server.read(&format!("/stuck-{round}.txt")), None);
    let leases: serde_json::Value =
        serde_json::from_slice(&server.api("GET", "/v1/disks/main/leases", None).unwrap()).unwrap();
    assert_eq!(leases["writers"].as_array().unwrap().len(), 1, "{leases}");
    assert!(new.stop().0);
}

/// The status of a mount once `done` holds for it, within 10 s.
fn eventually_status(
    mountpoint: &Path,
    done: impl Fn(&serde_json::Value) -> bool,
) -> serde_json::Value {
    let deadline = Instant::now() + Duration::from_secs(10);
    loop {
        let status = mount_status(mountpoint);
        if done(&status) {
            return status;
        }
        assert!(Instant::now() < deadline, "{status}");
        std::thread::sleep(Duration::from_millis(50));
    }
}

/// An operator takes a delegation back: `GET /v1/disks/main/delegations` lists it with its
/// path, `DELETE` with that path has the holder ship what it made inside and give it up, and
/// the files are on the server and the other mount at once.
#[test]
fn admin_releases_a_delegation() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let holder = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let other = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let (a, b) = (holder.path(), other.path());
    fs::create_dir(a.join("work")).unwrap();
    let listed = || -> serde_json::Value {
        let body = server
            .api("GET", "/v1/disks/main/delegations", None)
            .unwrap();
        serde_json::from_slice(&body).unwrap()
    };
    let delegations = listed()["delegations"].clone();
    assert_eq!(delegations.as_array().unwrap().len(), 1, "{delegations}");
    assert_eq!(delegations[0]["path"], "/work");
    for index in 0..20 {
        fs::write(
            a.join(format!("work/part-{index}")),
            format!("part {index}"),
        )
        .unwrap();
    }
    let released = server.api("DELETE", "/v1/disks/main/delegations", Some("/work"));
    assert_eq!(released, Some(Vec::new()));
    assert_eq!(listed()["delegations"], serde_json::json!([]));
    for index in 0..20 {
        let path = format!("/work/part-{index}");
        assert_eq!(
            server.read(&path),
            Some(format!("part {index}").into_bytes())
        );
    }
    eventually("the parts on b", SEEN_WITHIN, || {
        b.join("work/part-19").exists()
    });
    assert_eq!(
        server.api("DELETE", "/v1/disks/main/delegations", Some("/work")),
        None
    );
    fs::write(b.join("work/from-b.txt"), "b writes there now").unwrap();
    assert_eq!(mount_status(&a)["read_only"], false);
}
