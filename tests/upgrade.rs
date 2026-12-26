//! Mounts and servers of two protocol revisions, with a real binary of the older one: neither hangs
//! nor goes on answering ok, and both say in words what to do.
//! `BYEOL_OLD=<path> cargo test --test upgrade -- --ignored`, with a byeol built from d9721e3 (0.1.0,
//! protocol 1) or 5afac81 (0.2.0, protocol 2).
//! Needs /dev/fuse, curl, and fusermount3 when not run as root.

use std::fs;
use std::net::TcpListener;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

const NEW: &str = env!("CARGO_BIN_EXE_byeol");
const SECRET: &str = "a-secret-for-the-upgrade-tests-32-bytes";

/// One data dir and the addresses its servers listen on, one after the other.
struct Site {
    admin: String,
    dir: tempfile::TempDir,
    mounts: String,
    server: Option<Child>,
}

struct Mounted {
    at: PathBuf,
    child: Child,
    log: PathBuf,
}

impl Site {
    fn new() -> Site {
        let free = || {
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            listener.local_addr().unwrap().to_string()
        };

        Site {
            admin: free(),
            dir: tempfile::tempdir().unwrap(),
            mounts: free(),
            server: None,
        }
    }

    fn command(&self, binary: &Path) -> Command {
        let mut command = Command::new(binary);
        command
            .env("BYEOL_TOKEN_SECRET", SECRET)
            .env("BYEOL_ADMIN_SECRET", SECRET);

        command
    }

    /// What the admin API answers to a GET, an error too.
    fn ask(&self, path: &str) -> String {
        let mut curl = self.api("GET", path);
        let answer = curl.arg("--no-fail").stdout(Stdio::piped()).output();

        String::from_utf8(answer.unwrap().stdout).unwrap()
    }

    /// `start`, and waits until the disk is there.
    fn serve(&mut self, binary: &Path) {
        self.start(binary);
        wait("the server", || {
            self.api("PUT", "?mode=511").status().unwrap().success()
        });
    }

    /// Ends the server there is and starts `binary` in its place.
    fn start(&mut self, binary: &Path) {
        self.stop();
        let mut command = self.command(binary);
        command.args(["serve", "--listen", &self.mounts, "--admin", &self.admin]);
        command.arg("--data-dir").arg(self.dir.path().join("data"));
        let store = format!("file://{}", self.dir.path().join("store").display());
        let command = command.args(["--store", &store]);
        self.server = Some(command.stderr(Stdio::null()).spawn().unwrap());
    }

    /// A call of the admin API on the disk, not started yet.
    fn api(&self, method: &str, path: &str) -> Command {
        let mut curl = Command::new("curl");
        curl.args(["-sf", "-X", method, "-H"])
            .arg(format!("Authorization: Bearer {SECRET}"))
            .arg(format!("http://{}/v1/disks/main{path}", self.admin))
            .stdout(Stdio::null());

        curl
    }

    fn stop(&mut self) {
        if let Some(mut server) = self.server.take() {
            let _ = (server.kill(), server.wait());
        }
    }

    /// Starts a mount with `binary` and waits until it shows or has ended.
    fn mount(&self, binary: &Path, name: &str) -> Mounted {
        let token = self
            .command(binary)
            .args(["token", "main", "3600"])
            .output();
        let token = String::from_utf8(token.unwrap().stdout).unwrap();
        let (at, log) = (
            self.dir.path().join(name),
            self.dir.path().join(format!("{name}.log")),
        );
        fs::create_dir(&at).unwrap();
        let mut command = Command::new(binary);
        command
            .env("BYEOL_TOKEN", token.trim())
            .args(["mount", "--server", &self.mounts, "--no-writeback-cache"])
            .arg("--cache-dir")
            .arg(self.dir.path().join(format!("{name}.cache")))
            .arg(&at)
            .stderr(fs::File::create(&log).unwrap());
        let mut mounted = Mounted {
            at: at,
            child: command.spawn().unwrap(),
            log: log,
        };
        let deadline = Instant::now() + Duration::from_secs(20);
        while !mounted.shows() && mounted.child.try_wait().unwrap().is_none() {
            assert!(Instant::now() < deadline, "{}", mounted.said());
            std::thread::sleep(Duration::from_millis(10));
        }

        mounted
    }
}

impl Drop for Site {
    fn drop(&mut self) {
        self.stop();
    }
}

impl Mounted {
    fn said(&self) -> String {
        fs::read_to_string(&self.log).unwrap()
    }

    fn shows(&self) -> bool {
        let mounts = fs::read_to_string("/proc/self/mounts").unwrap();

        mounts.contains(&format!(" {} ", self.at.display()))
    }
}

impl Drop for Mounted {
    fn drop(&mut self) {
        let _ = (self.child.kill(), self.child.wait());
        let mut unmount = Command::new("fusermount3");
        let _ = unmount.arg("-uzq").arg(&self.at).status();
    }
}

fn old() -> PathBuf {
    std::env::var("BYEOL_OLD").expect("BYEOL_OLD").into()
}

fn wait(what: &str, done: impl Fn() -> bool) {
    let deadline = Instant::now() + Duration::from_secs(30);
    while !done() {
        assert!(Instant::now() < deadline, "waited in vain for {what}");
        std::thread::sleep(Duration::from_millis(20));
    }
}

/// Writes one more file per try until the mount refuses one or has ended; false when it still takes
/// them after `most`.
fn stops_saying_ok(mount: &Mounted, most: Duration) -> bool {
    let deadline = Instant::now() + most;
    let mut tries = 0;
    while Instant::now() < deadline {
        tries += 1;
        if !mount.shows() || fs::write(mount.at.join(format!("late-{tries}")), b"late").is_err() {
            return true;
        }
        std::thread::sleep(Duration::from_millis(100));
    }

    false
}

/// A mount that lives through an upgrade of its server answers no program ok any more: one of protocol 1
/// names what it could not save and ends or is read-only, one of protocol 2 keeps it. The new server says that it cannot
/// open the disk of the old one and leaves it as it is: put back, the old one still has what was saved,
/// and gets what was kept.
#[test]
#[ignore = "needs BYEOL_OLD"]
fn an_old_mount_ends_when_its_server_is_upgraded() {
    let mut site = Site::new();
    site.serve(&old());
    let mount = site.mount(&old(), "old");
    fs::write(mount.at.join("saved"), b"saved").unwrap();
    fs::File::open(mount.at.join("saved"))
        .unwrap()
        .sync_all()
        .unwrap();
    site.stop();
    fs::write(mount.at.join("held"), b"held").unwrap();
    site.start(Path::new(NEW));
    assert!(
        stops_saying_ok(&mount, Duration::from_secs(20)),
        "{}",
        mount.said()
    );
    let said = mount.said();
    assert!(said.contains("mount again with byeol"), "{said}");
    let named = said.contains("lost: create /held");
    let refused = site.ask("");
    assert!(
        refused.contains("written by another version of byeol"),
        "{refused}"
    );
    site.serve(&old());
    assert_eq!(site.ask("/file?path=/saved"), "saved");
    if !named {
        wait("the held file", || site.ask("/file?path=/held") == "held");
    }
}

/// A mount and a server of two revisions do not start with each other, and say why at once.
#[test]
#[ignore = "needs BYEOL_OLD"]
fn two_revisions_do_not_start_with_each_other() {
    let mut site = Site::new();
    site.serve(&old());
    let new = site.mount(Path::new(NEW), "new");
    assert!(!new.shows());
    assert!(new.said().contains("upgrade the server"), "{}", new.said());
    site.serve(Path::new(NEW));
    let older = site.mount(&old(), "old");
    assert!(!older.shows());
    assert!(
        older.said().contains("mount again with byeol"),
        "{}",
        older.said()
    );
}

/// A new mount whose server was put back to the old one refuses programs in words and keeps what it
/// holds until the server is the new one again.
#[test]
#[ignore = "needs BYEOL_OLD"]
fn a_new_mount_waits_for_its_server_to_come_back() {
    let mut site = Site::new();
    site.serve(Path::new(NEW));
    let mount = site.mount(Path::new(NEW), "new");
    fs::write(mount.at.join("saved"), b"saved").unwrap();
    fs::File::open(mount.at.join("saved"))
        .unwrap()
        .sync_all()
        .unwrap();
    site.stop();
    fs::write(mount.at.join("held"), b"held").unwrap();
    // On files of its own: what the old one makes of a newer one's is not the question.
    let path = |name: &str| site.dir.path().join(name);
    let kept = [("data", "data.new"), ("store", "store.new")].map(|(a, b)| (path(a), path(b)));
    for (files, aside) in &kept {
        fs::rename(files, aside).unwrap();
    }
    site.serve(&old());
    assert!(
        stops_saying_ok(&mount, Duration::from_secs(20)),
        "{}",
        mount.said()
    );
    assert!(
        mount.said().contains("upgrade the server"),
        "{}",
        mount.said()
    );
    site.stop();
    for (files, aside) in &kept {
        fs::remove_dir_all(files).unwrap();
        fs::rename(aside, files).unwrap();
    }
    site.serve(Path::new(NEW));
    wait("the held file", || {
        let mut read = site.api("GET", "/file?path=/held");
        read.stdout(Stdio::piped());

        read.output().unwrap().stdout == b"held"
    });
}
