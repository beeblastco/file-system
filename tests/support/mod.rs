//! Shared by the client tests: a running `file-system serve`, a running `file-system mount` and a
//! listing of what a mount shows.

#![allow(dead_code)]

use file_system::proto::{Audience, Claims, mint_token, unix_now, unix_now_ms};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, Read, Write};
use std::net::{Shutdown, TcpListener, TcpStream};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, Instant};

pub const ADMIN_SECRET: &str = "admin-secret-for-client-tests-32-bytes";
/// How many files `Server::digest_of` reads at once.
const DIGEST_THREADS: usize = 16;
const TOKEN_SECRET: &str = "token-secret-for-client-tests-32-bytes";
/// How often `Mount::unmount` tries, 50 ms apart, before it unmounts lazily.
const UNMOUNT_TRIES: usize = 200;

/// One running `file-system mount`. Dropping it unmounts, so a failed test leaves nothing behind.
pub struct Mount {
    child: Option<Child>,
    /// Holds `mnt` and `cache`.
    dir: tempfile::TempDir,
}

/// Forwards TCP to the server until it is cut, and again once it is joined.
pub struct Proxy {
    pub address: String,
    cut: Arc<AtomicBool>,
    /// How long each piece waits before it goes on.
    delay: Arc<Mutex<Duration>>,
    streams: Arc<Mutex<Vec<TcpStream>>>,
}

/// A running `file-system serve` on a file store with one disk `main` that anyone may write.
pub struct Server {
    pub admin: String,
    pub cert: Option<PathBuf>,
    child: Mutex<Child>,
    command: Command,
    /// Servers that wait to be started by `crash`.
    spares: Mutex<Vec<Child>>,
    dir: tempfile::TempDir,
    pub mounts: String,
}

impl Mount {
    /// SIGKILL, no flush and no goodbye, then takes the dead mount point away.
    pub fn kill(mut self) {
        if let Some(mut child) = self.child.take() {
            let _ = child.kill();
            let _ = child.wait();
        }
        let _ = Command::new("fusermount3")
            .arg("-uz")
            .arg(self.path())
            .status();
    }

    pub fn start(server: &str, token: &str, extra: &[&str]) -> Option<Mount> {
        Mount::launch(server, Some(token), extra)
    }

    /// Starts a mount that reads its token from `token_file` instead of FILE_SYSTEM_TOKEN.
    pub fn start_with_token_file(server: &str, token_file: &Path, extra: &[&str]) -> Option<Mount> {
        let mut args = vec!["--token-file", token_file.to_str().unwrap()];
        args.extend_from_slice(extra);

        Mount::launch(server, None, &args)
    }

    pub fn path(&self) -> PathBuf {
        self.dir.path().join("mnt")
    }

    /// The process id of the client.
    pub fn pid(&self) -> u32 {
        self.child.as_ref().map_or(0, Child::id)
    }

    /// Sends a signal to the client process, such as SIGSTOP to freeze it.
    pub fn signal(&self, signal: i32) {
        if let Some(child) = &self.child {
            unsafe { libc::kill(child.id() as i32, signal) };
        }
    }

    /// Unmounts and returns whether the client exited 0, and what it printed.
    pub fn stop(mut self) -> (bool, String) {
        self.unmount()
    }

    /// Spawns `file-system mount` with FILE_SYSTEM_TOKEN set to `token`, or unset, and waits until
    /// it is up.
    fn launch(server: &str, token: Option<&str>, extra: &[&str]) -> Option<Mount> {
        if !Path::new("/dev/fuse").exists() {
            eprintln!("skipped: no /dev/fuse");
            return None;
        }
        let dir = tempfile::tempdir().unwrap();
        fs::create_dir_all(dir.path().join("mnt")).unwrap();
        let mut command = Command::new(env!("CARGO_BIN_EXE_file-system"));
        command
            .args(["mount", "--server", server, "--cache-dir"])
            .arg(dir.path().join("cache"))
            .args(extra)
            .arg(dir.path().join("mnt"))
            .env_remove("FILE_SYSTEM_TOKEN")
            .stderr(Stdio::piped());
        if let Some(token) = token {
            command.env("FILE_SYSTEM_TOKEN", token);
        }
        let child = command.spawn().unwrap();
        let mount = Mount {
            child: Some(child),
            dir: dir,
        };
        let root_device = fs::metadata(mount.dir.path()).unwrap().dev();
        let deadline = Instant::now() + Duration::from_secs(120);
        while fs::metadata(mount.path())
            .map(|meta| meta.dev())
            .unwrap_or(root_device)
            == root_device
        {
            assert!(Instant::now() < deadline, "the mount did not come up");
            std::thread::sleep(Duration::from_millis(2));
        }

        Some(mount)
    }

    /// Unmounts, trying again while the mount is busy for a moment, as when another test's
    /// child process has not closed the files it inherited yet; lazily after `UNMOUNT_TRIES`.
    fn unmount(&mut self) -> (bool, String) {
        let Some(mut child) = self.child.take() else {
            return (false, String::new());
        };
        let fusermount = |flag: &str| {
            let status = Command::new("fusermount3")
                .arg(flag)
                .arg(self.path())
                .stderr(Stdio::null())
                .status();

            status.is_ok_and(|status| status.success())
        };
        let unmounted = (0..UNMOUNT_TRIES).any(|_| {
            let done = fusermount("-u");
            if !done {
                std::thread::sleep(Duration::from_millis(50));
            }

            done
        });
        if !unmounted {
            fusermount("-uz");
        }
        let mut printed = String::new();
        if let Some(mut stderr) = child.stderr.take() {
            let _ = stderr.read_to_string(&mut printed);
        }
        let status = child.wait().unwrap();

        (status.success(), printed)
    }
}

impl Proxy {
    pub fn start(upstream: String) -> Proxy {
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
                let Ok(server) = TcpStream::connect(&upstream) else {
                    continue;
                };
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

    pub fn cut(&self) {
        let mut open = self.streams.lock().unwrap();
        self.cut.store(true, Ordering::SeqCst);
        for stream in open.drain(..) {
            let _ = stream.shutdown(Shutdown::Both);
        }
    }

    pub fn join(&self) {
        self.cut.store(false, Ordering::SeqCst);
    }

    pub fn slow(&self, delay: Duration) {
        *self.delay.lock().unwrap() = delay;
    }
}

impl Server {
    /// With `tls` the server gets a self-signed certificate for `localhost`.
    pub fn start(tls: bool) -> Server {
        Server::start_with(tls, None)
    }

    /// `start` with a test hook that the server fails at.
    pub fn start_with(tls: bool, fault: Option<&str>) -> Server {
        let dir = tempfile::tempdir().unwrap();
        let (cert, key) = (dir.path().join("cert.pem"), dir.path().join("key.pem"));
        let (mounts, admin) = (free_address(), free_address());
        let mut command = Command::new(env!("CARGO_BIN_EXE_file-system"));
        command
            .args([
                "serve",
                "--listen",
                &mounts,
                "--admin",
                &admin,
                "--data-dir",
            ])
            .arg(dir.path().join("data"))
            .args([
                "--store",
                &format!("file://{}", dir.path().join("store").display()),
            ])
            .env("FILE_SYSTEM_TOKEN_SECRET", TOKEN_SECRET)
            .env("FILE_SYSTEM_ADMIN_SECRET", ADMIN_SECRET)
            .envs(fault.map(|fault| ("FILE_SYSTEM_FAULT", fault)))
            .stdout(Stdio::null())
            .stderr(Stdio::null());
        if tls {
            let made = Command::new("openssl")
                .args([
                    "req",
                    "-x509",
                    "-newkey",
                    "rsa:2048",
                    "-nodes",
                    "-days",
                    "1",
                    "-subj",
                    "/CN=localhost",
                ])
                .args([
                    "-addext",
                    "subjectAltName=DNS:localhost",
                    "-addext",
                    "basicConstraints=critical,CA:FALSE",
                ])
                .arg("-keyout")
                .arg(&key)
                .arg("-out")
                .arg(&cert)
                .stderr(Stdio::null())
                .status()
                .unwrap();
            assert!(made.success(), "openssl could not make a certificate");
            command
                .arg("--tls-cert")
                .arg(&cert)
                .arg("--tls-key")
                .arg(&key);
        }
        let server = Server {
            admin: admin,
            cert: tls.then_some(cert),
            child: Mutex::new(command.spawn().unwrap()),
            command: command,
            spares: Mutex::default(),
            dir: dir,
            mounts: mounts,
        };
        let deadline = Instant::now() + Duration::from_secs(30);
        while server.api("PUT", "/v1/disks/main?mode=511", None).is_none() {
            // Another test's connection may have taken a port since it was picked.
            if let Some(ended) = server.child.lock().unwrap().try_wait().unwrap() {
                eprintln!("the server ended ({ended}) before it answered, starting another");
                return Server::start_with(tls, fault);
            }
            assert!(
                Instant::now() < deadline,
                "the server runs and does not answer"
            );
            std::thread::sleep(Duration::from_millis(50));
        }

        server
    }

    /// Makes ready for `count` calls of `crash`. A process with files open on a mount cannot start
    /// another one while the server is away: closing them there waits for the server.
    pub fn may_crash(&self, count: usize) {
        let spare = |_| {
            Command::new("sh")
                .args(["-c", "read -r go && exec \"$0\" \"$@\""])
                .arg(self.command.get_program())
                .args(self.command.get_args())
                .env("FILE_SYSTEM_TOKEN_SECRET", TOKEN_SECRET)
                .env("FILE_SYSTEM_ADMIN_SECRET", ADMIN_SECRET)
                .stdin(Stdio::piped())
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .spawn()
                .unwrap()
        };
        self.spares.lock().unwrap().extend((0..count).map(spare));
    }

    /// SIGKILL and, after `gone`, the same server again.
    pub fn crash(&self, gone: Duration) {
        self.crash_while(|| std::thread::sleep(gone));
    }

    /// `crash`, with `gone` done while the server is away.
    pub fn crash_while(&self, gone: impl FnOnce()) {
        let mut child = self.child.lock().unwrap_or_else(PoisonError::into_inner);
        let _ = (child.kill(), child.wait());
        gone();
        let start = || {
            let mut spares = self.spares.lock().unwrap_or_else(PoisonError::into_inner);
            let mut spare = spares.pop().expect("a spare server");
            spare.stdin.take().unwrap().write_all(b"go\n").unwrap();

            spare
        };
        *child = start();
        let deadline = Instant::now() + Duration::from_secs(30);
        for address in [&self.admin, &self.mounts] {
            while TcpStream::connect(address).is_err() {
                assert!(Instant::now() < deadline, "the server did not come back");
                std::thread::sleep(Duration::from_millis(5));
                // Another process had taken its port meanwhile.
                if child.try_wait().unwrap().is_some() {
                    std::thread::sleep(Duration::from_millis(500));
                    *child = start();
                }
            }
        }
    }

    /// Copies the server's log and store as they are at this moment, for `lose_power`.
    pub fn copy_folders(&self) {
        let child = self.child.lock().unwrap_or_else(PoisonError::into_inner);
        let signal = |signal| unsafe { libc::kill(child.id() as i32, signal) };
        signal(libc::SIGSTOP);
        let stopped = || {
            let threads = fs::read_dir(format!("/proc/{}/task", child.id())).unwrap();
            let mut states = threads.flatten().filter_map(|thread| {
                let stat = fs::read_to_string(thread.path().join("stat")).ok()?;

                Some(stat.rsplit(')').next()?.trim_start().starts_with('T'))
            });

            states.all(|stopped| stopped)
        };
        while !stopped() {
            std::thread::sleep(Duration::from_millis(1));
        }
        for (folder, copy) in self.folders() {
            let _ = fs::remove_dir_all(&copy);
            copy_folder(&folder, &copy);
        }
        signal(libc::SIGCONT);
    }

    /// SIGKILL and the same server again, without what it did since `copy_folders`: nobody had asked to
    /// have that on its disk. Starts no other program meanwhile, as `may_crash` says.
    pub fn lose_power(&self) {
        self.crash_while(|| {
            for (folder, copy) in self.folders() {
                fs::remove_dir_all(&folder).unwrap();
                fs::rename(copy, folder).unwrap();
            }
        });
    }

    /// SIGKILL, and a server on another machine takes the store over with a data dir of its own. Called
    /// again, that one ends and the first comes back with its own.
    pub fn change_machine(&self) {
        self.crash_while(|| {
            let [here, there, between] =
                ["data", "data-there", "data-between"].map(|name| self.dir.path().join(name));
            let _ = fs::create_dir(&there);
            fs::rename(&here, &between).unwrap();
            fs::rename(&there, &here).unwrap();
            fs::rename(&between, &there).unwrap();
        });
    }

    /// Where the server keeps its log and its store, and where the copies go.
    fn folders(&self) -> [(PathBuf, PathBuf); 2] {
        let at = |name: &str| self.dir.path().join(name);

        ["data", "store"].map(|name| (at(name), at(&format!("{name}-copy"))))
    }

    /// Calls the admin API with curl. `file` goes in the query as `path`. `None` when the call
    /// fails or the status is an error.
    pub fn api(&self, method: &str, path: &str, file: Option<&str>) -> Option<Vec<u8>> {
        let scheme = if self.cert.is_some() { "https" } else { "http" };
        let mut command = Command::new("curl");
        command.args([
            "-sf",
            "-X",
            method,
            "-H",
            &format!("Authorization: Bearer {ADMIN_SECRET}"),
        ]);
        if let Some(cert) = &self.cert {
            command.arg("--cacert").arg(cert);
        }
        if let Some(file) = file {
            command.args(["-G", "--data-urlencode", &format!("path={file}")]);
        }
        let output = command
            .arg(format!("{scheme}://{}{path}", self.admin))
            .output()
            .unwrap();

        output.status.success().then_some(output.stdout)
    }

    /// Every file on disk `main` under `dir` with its inode number, size and sha256, read
    /// through the file API.
    pub fn digest(&self, dir: &str, found: &mut BTreeMap<String, (u64, u64, String)>) {
        self.digest_of("main", dir, found);
    }

    /// `digest` of any disk. Files are read several at a time.
    pub fn digest_of(
        &self,
        disk: &str,
        dir: &str,
        found: &mut BTreeMap<String, (u64, u64, String)>,
    ) {
        let mut files = Vec::new();
        self.list_files(disk, dir, &mut files);
        let chunk = files.len().div_ceil(DIGEST_THREADS).max(1);
        std::thread::scope(|scope| {
            let readers: Vec<_> = files
                .chunks(chunk)
                .map(|part| {
                    scope.spawn(move || {
                        let read = part.iter().map(|(path, ino)| {
                            let file = format!("/v1/disks/{disk}/file");
                            let body = self.api("GET", &file, Some(path)).unwrap_or_default();
                            let hash = Sha256::digest(&body)
                                .iter()
                                .map(|byte| format!("{byte:02x}"))
                                .collect();
                            (path.clone(), (*ino, body.len() as u64, hash))
                        });
                        read.collect::<Vec<_>>()
                    })
                })
                .collect();
            for reader in readers {
                found.extend(reader.join().unwrap());
            }
        });
    }

    /// Every file path on the disk under `dir`, from the file listing API.
    pub fn files(&self, dir: &str, found: &mut BTreeSet<String>) {
        let listing = self.api(
            "GET",
            "/v1/disks/main/files",
            Some(if dir.is_empty() { "/" } else { dir }),
        );
        let listing: serde_json::Value = serde_json::from_slice(&listing.unwrap()).unwrap();
        for entry in listing["files"].as_array().unwrap() {
            let path = format!("{dir}/{}", entry["name"].as_str().unwrap());
            match entry["kind"].as_str().unwrap() {
                "dir" => self.files(&path, found),
                "file" => drop(found.insert(path)),
                _ => {}
            }
        }
    }

    /// Sends a JSON body to the admin API. `None` when the call fails or the status is an error.
    pub fn post_json(&self, path: &str, body: &serde_json::Value) -> Option<Vec<u8>> {
        self.send_json("POST", path, body)
    }

    /// An admin call with a JSON body. None when the server refused.
    pub fn send_json(&self, method: &str, path: &str, body: &serde_json::Value) -> Option<Vec<u8>> {
        let output = Command::new("curl")
            .args([
                "-sf",
                "-X",
                method,
                "-H",
                "Content-Type: application/json",
                "-H",
            ])
            .arg(format!("Authorization: Bearer {ADMIN_SECRET}"))
            .args(["--data-binary", &body.to_string()])
            .arg(format!("http://{}{path}", self.admin))
            .output()
            .unwrap();

        output.status.success().then_some(output.stdout)
    }

    /// Appends to a file through the file API. False when the server refused.
    pub fn append(&self, file: &str, body: &[u8]) -> bool {
        self.send_file("POST", &format!("{file}&append=1"), body)
    }

    /// Writes a whole file through the file API. False when the server refused.
    pub fn put(&self, file: &str, body: &[u8]) -> bool {
        self.send_file("PUT", file, body)
    }

    /// Reads a file of disk `main` through the file API from this process, so a read can follow
    /// a close within a millisecond, which a curl process cannot. `None` when the call fails.
    pub fn read(&self, file: &str) -> Option<Vec<u8>> {
        let response = ureq::get(&format!("http://{}/v1/disks/main/file", self.admin))
            .set("Authorization", &format!("Bearer {ADMIN_SECRET}"))
            .query("path", file)
            .call()
            .ok()?;
        let mut body = Vec::new();
        response.into_reader().read_to_end(&mut body).ok()?;

        Some(body)
    }

    /// A token that may only read.
    pub fn read_token(&self) -> String {
        self.mint(false, unix_now() + 600)
    }

    /// The status of the disk: `lease_holder`, `writers`, `head_seq` and so on.
    pub fn status(&self) -> serde_json::Value {
        serde_json::from_slice(&self.api("GET", "/v1/disks/main", None).unwrap()).unwrap()
    }

    pub fn token(&self) -> String {
        self.mint(true, unix_now() + 600)
    }

    /// A token that may write and expires at `exp`, in Unix seconds.
    pub fn token_until(&self, exp: u64) -> String {
        self.mint(true, exp)
    }

    /// Every file path under `dir` of a disk with its inode number, from the listing API.
    fn list_files(&self, disk: &str, dir: &str, files: &mut Vec<(String, u64)>) {
        let listing = self.api(
            "GET",
            &format!("/v1/disks/{disk}/files"),
            Some(if dir.is_empty() { "/" } else { dir }),
        );
        let listing: serde_json::Value = serde_json::from_slice(&listing.unwrap()).unwrap();
        for entry in listing["files"].as_array().unwrap() {
            let path = format!("{dir}/{}", entry["name"].as_str().unwrap());
            match entry["kind"].as_str().unwrap() {
                "dir" => self.list_files(disk, &path, files),
                "file" => files.push((path, entry["ino"].as_u64().unwrap())),
                _ => {}
            }
        }
    }

    fn mint(&self, write: bool, exp: u64) -> String {
        self.mint_at(write, exp, None)
    }

    /// A token that may write, for session `sub`, that expires at `exp`.
    pub fn token_for(&self, sub: &str, exp: u64) -> String {
        mint_token(
            TOKEN_SECRET.as_bytes(),
            &Claims {
                aud: Audience::Mount,
                disk: "main".to_string(),
                exp: exp,
                iat_ms: unix_now_ms(),
                write: true,
                sub: Some(sub.to_string()),
                root: None,
                once: false,
                anywhere: false,
            },
        )
    }

    /// A token that may write, confined to the directory `root` of the disk.
    pub fn token_at(&self, root: &str) -> String {
        self.mint_at(true, unix_now() + 600, Some(root))
    }

    fn mint_at(&self, write: bool, exp: u64, root: Option<&str>) -> String {
        mint_token(
            TOKEN_SECRET.as_bytes(),
            &Claims {
                aud: Audience::Mount,
                disk: "main".to_string(),
                exp: exp,
                iat_ms: unix_now_ms(),
                write: write,
                sub: None,
                root: root.map(str::to_string),
                once: false,
                anywhere: false,
            },
        )
    }

    /// Sends `body` to the file API of disk `main`; `query` is the path and any flags after it.
    /// From this process, as a new one could not start while a mount with open files is cut off.
    fn send_file(&self, method: &str, query: &str, body: &[u8]) -> bool {
        let url = format!("http://{}/v1/disks/main/file?path={query}", self.admin);
        let request = ureq::request(method, &url);
        let request = request.set("Authorization", &format!("Bearer {ADMIN_SECRET}"));

        request.send_bytes(body).is_ok()
    }
}

impl Drop for Server {
    fn drop(&mut self) {
        let child = self.child.get_mut().unwrap_or_else(PoisonError::into_inner);
        let _ = (child.kill(), child.wait());
        let spares = self.spares.get_mut();
        for spare in spares.unwrap_or_else(PoisonError::into_inner) {
            let _ = (spare.kill(), spare.wait());
        }
    }
}

impl Drop for Mount {
    fn drop(&mut self) {
        let (_, printed) = self.unmount();
        if std::thread::panicking() {
            println!("the mount said:\n{printed}");
        }
    }
}

/// Every file under `root` with its size and sha256, keyed like `Server::digest`.
pub fn digest(root: &Path) -> BTreeMap<String, (u64, String)> {
    let mut found = BTreeMap::new();
    for line in manifest(root).lines().filter(|line| line.starts_with("f ")) {
        let fields: Vec<&str> = line.splitn(7, ' ').collect();
        let path = fields[6].trim_start_matches('.').to_string();
        found.insert(path, (fields[3].parse().unwrap(), fields[5].to_string()));
    }

    found
}

/// One line per path, sorted: `d <mode> <path>`,
/// `f <mode> <nlink> <size> <mtime_ns> <sha256> <path>`, `l <target> <path>`, and
/// `o <mode> <path>` for a FIFO or a socket.
pub fn manifest(root: &Path) -> String {
    try_manifest(root).unwrap()
}

/// Sets the modification time by name: closing an opened file would send it at once.
pub fn set_mtime(path: &Path, seconds: i64) -> io::Result<()> {
    let name = std::ffi::CString::new(path.as_os_str().as_encoded_bytes()).unwrap();
    let at = libc::timespec {
        tv_sec: seconds,
        tv_nsec: 0,
    };

    match unsafe { libc::utimensat(libc::AT_FDCWD, name.as_ptr(), [at, at].as_ptr(), 0) } {
        0 => Ok(()),
        _ => Err(io::Error::last_os_error()),
    }
}

/// `manifest` for a mount that other writers are changing: a path that goes away while the
/// tree is walked is an error here, and the caller walks again.
pub fn try_manifest(root: &Path) -> io::Result<String> {
    let mut lines = Vec::new();
    walk(root, ".", &mut lines)?;
    lines.sort();

    Ok(lines.join("\n") + "\n")
}

fn walk(path: &Path, shown: &str, lines: &mut Vec<String>) -> io::Result<()> {
    let meta = fs::symlink_metadata(path)?;
    let mode = meta.mode() & 0o7777;
    if meta.is_dir() {
        lines.push(format!("d {mode:o} {shown}"));
        for entry in fs::read_dir(path)? {
            let name = entry?.file_name();
            walk(
                &path.join(&name),
                &format!("{shown}/{}", name.to_string_lossy()),
                lines,
            )?;
        }
    } else if meta.is_symlink() {
        lines.push(format!(
            "l {} {shown}",
            fs::read_link(path)?.to_string_lossy()
        ));
    } else if !meta.is_file() {
        lines.push(format!("o {mode:o} {shown}"));
    } else {
        let hash: String = Sha256::digest(fs::read(path)?)
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect();
        let mtime_ns = meta.mtime() * 1_000_000_000 + meta.mtime_nsec();
        lines.push(format!(
            "f {mode:o} {} {} {mtime_ns} {hash} {shown}",
            meta.nlink(),
            meta.len()
        ));
    }

    Ok(())
}

/// An address nobody listens on. The ports come in blocks of 100, each held by a listener on its first
/// one, so no two processes give out the same, and lie below those the kernel gives to outgoing
/// connections: a server that is started again finds its port free.
fn free_address() -> String {
    static BLOCK: Mutex<Option<(TcpListener, u16)>> = Mutex::new(None);
    let mut block = BLOCK.lock().unwrap_or_else(PoisonError::into_inner);
    loop {
        if let Some((guard, used)) = block.as_mut().filter(|(_, used)| *used < 99) {
            *used += 1;
            let port = guard.local_addr().unwrap().port() + *used;
            if TcpListener::bind(("127.0.0.1", port)).is_ok() {
                return format!("localhost:{port}");
            }
            continue;
        }
        let start = std::process::id() as u16 % 200;
        let mut starts = (0..200).map(|at| 10_000 + (start + at) % 200 * 100);
        let guard = starts.find_map(|port| TcpListener::bind(("127.0.0.1", port)).ok());
        // The servers in the last block may still run.
        std::mem::forget(block.replace((guard.expect("a free block of ports"), 0)));
    }
}

fn copy_folder(from: &Path, to: &Path) {
    fs::create_dir_all(to).unwrap();
    for entry in fs::read_dir(from).unwrap().flatten() {
        let (at, copy) = (entry.path(), to.join(entry.file_name()));
        match entry.file_type().unwrap().is_dir() {
            true => copy_folder(&at, &copy),
            false => drop(fs::copy(at, copy).unwrap()),
        }
    }
}
