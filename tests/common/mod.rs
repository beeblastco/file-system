//! Test side of the server: starts the real binary and speaks the wire protocol and admin API.
#![allow(dead_code)]

pub mod s3;

use file_system::proto::{
    Audience, Changed, Claims, Greeting, Ino, Kind, Lease, Node, Op, Opened, Request, Response,
    mint_token, read_frame, unix_now, unix_now_ms, write_frame,
};
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::PathBuf;
use std::process::{Child, Command, Stdio};
use std::sync::{Mutex, PoisonError};
use std::time::{Duration, Instant};

/// How often a server is started on new ports when one it was given was taken meanwhile.
const PORT_TRIES: usize = 5;
pub const ADMIN_SECRET: &str = "admin-secret-for-tests-at-least-32-bytes";
pub const TOKEN_SECRET: &str = "token-secret-for-tests-at-least-32-bytes";

/// A mount client connection.
pub struct Client {
    pub lease: Lease,
    pub next_ino: Ino,
    pub head_seq: u64,
    pub last_commit: u64,
    pub opened: Opened,
    stream: TcpStream,
}

/// A notification connection, as a mount opens it next to its own.
pub struct Watcher {
    stream: TcpStream,
}

/// A running `file-system serve` with its own data dir. Killed on drop.
pub struct Harness {
    pub data_dir: PathBuf,
    pub store: String,
    admin: String,
    child: Child,
    env: Vec<(String, String)>,
    /// The flags of the next start.
    pub extra: Vec<String>,
    mounts: String,
    _scratch: tempfile::TempDir,
}

impl Client {
    pub fn bye(mut self) {
        write_frame(&mut self.stream, &Request::Bye).unwrap();
    }

    /// Commits with the next commit id.
    #[track_caller]
    pub fn commit(&mut self, ops: Vec<Op>, durable: bool) -> u64 {
        self.last_commit += 1;

        self.commit_as(self.last_commit, ops, durable)
    }

    /// Commits with a chosen commit id, to act out a resend.
    #[track_caller]
    pub fn commit_as(&mut self, id: u64, ops: Vec<Op>, durable: bool) -> u64 {
        match self.request(&Request::Commit {
            id: id,
            seen: self.head_seq,
            ops: ops,
            durable: durable,
        }) {
            Response::Committed { seq, .. } => seq,
            other => panic!("commit refused: {other:?}"),
        }
    }

    /// Commits one `Create` that leaves the inode number to the server and returns that number.
    pub fn commit_create(&mut self, parent: Ino, name: &str, kind: Kind) -> Ino {
        self.last_commit += 1;
        match self.request(&Request::Commit {
            id: self.last_commit,
            seen: self.head_seq,
            ops: vec![create(parent, name, 0, kind)],
            durable: false,
        }) {
            Response::Committed { created, .. } => created[0],
            other => panic!("commit refused: {other:?}"),
        }
    }

    /// Has the server set inode numbers aside, and returns the range. Waits for the next mark.
    pub fn numbers(&mut self) -> (Ino, Ino) {
        let deadline = Instant::now() + Duration::from_secs(20);
        self.last_commit += 1;
        loop {
            match self.request(&Request::Commit {
                id: self.last_commit,
                seen: self.head_seq,
                ops: vec![Op::Numbers],
                durable: false,
            }) {
                Response::Committed {
                    seq,
                    inos: Some(range),
                    ..
                } => {
                    self.head_seq = seq;
                    return range;
                }
                Response::Error {
                    code: libc::EAGAIN, ..
                } if Instant::now() < deadline => std::thread::sleep(Duration::from_millis(5)),
                other => panic!("{other:?}"),
            }
        }
    }

    pub fn commit_error(&mut self, ops: Vec<Op>) -> i32 {
        match self.request(&Request::Commit {
            id: self.last_commit + 1,
            seen: self.head_seq,
            ops: ops,
            durable: false,
        }) {
            Response::Error { code, .. } => code,
            other => panic!("commit was not refused: {other:?}"),
        }
    }

    /// Pulls what others changed after `since`. Returns the lease, the recall flag and the
    /// changes; None for the changes means "reload the tree".
    pub fn pull(&mut self, since: u64, release: bool) -> (Lease, bool, Option<Vec<Changed>>) {
        match self.request(&Request::Pull {
            since: since,
            release: release,
            flushed: 0,
            released: Vec::new(),
            holding: Vec::new(),
            rules: Vec::new(),
        }) {
            Response::Pulled {
                head_seq,
                lease,
                recall,
                changes,
                ..
            } => {
                self.head_seq = head_seq;
                (lease, recall, changes)
            }
            other => panic!("pull refused: {other:?}"),
        }
    }

    /// Answers the flush a snapshot asks for, the way a mount does: pulls until it is asked,
    /// then says it has committed everything.
    pub fn answer_flush(&mut self) {
        let pull = |flushed| Request::Pull {
            since: 0,
            release: false,
            flushed: flushed,
            released: Vec::new(),
            holding: Vec::new(),
            rules: Vec::new(),
        };
        loop {
            match self.request(&pull(0)) {
                Response::Pulled {
                    flush: Some(flush), ..
                } => {
                    self.request(&pull(flush));
                    return;
                }
                Response::Pulled { .. } => std::thread::sleep(Duration::from_millis(10)),
                other => panic!("pull refused: {other:?}"),
            }
        }
    }

    /// Answers a recall of delegations the way a mount does: pulls until some are recalled,
    /// then releases them. Returns them.
    pub fn answer_recall(&mut self) -> Vec<Ino> {
        let pull = |since, released| Request::Pull {
            since: since,
            release: false,
            flushed: 0,
            released: released,
            holding: Vec::new(),
            rules: Vec::new(),
        };
        loop {
            match self.request(&pull(self.head_seq, Vec::new())) {
                Response::Pulled { recalled, .. } if !recalled.is_empty() => {
                    match self.request(&pull(self.head_seq, recalled.clone())) {
                        Response::Pulled { head_seq, .. } => self.head_seq = head_seq,
                        other => panic!("pull refused: {other:?}"),
                    }
                    return recalled;
                }
                Response::Pulled { .. } => std::thread::sleep(Duration::from_millis(10)),
                other => panic!("pull refused: {other:?}"),
            }
        }
    }

    /// Waits for a frame without asking anything. None once the server closed the connection.
    pub fn listen(&mut self) -> Option<Response> {
        read_frame(&mut self.stream).ok()
    }

    pub fn read(&mut self, ino: Ino, offset: u64, len: u32) -> Vec<u8> {
        match self.request(&Request::Read {
            ino: ino,
            offset: offset,
            len: len,
        }) {
            Response::Data { data } => data,
            other => panic!("read refused: {other:?}"),
        }
    }

    pub fn request(&mut self, request: &Request) -> Response {
        write_frame(&mut self.stream, request).unwrap();

        read_frame(&mut self.stream).unwrap()
    }

    /// Sends an already framed request, for measurements that must not pay for building it.
    pub fn send(&mut self, frame: &[u8]) -> Response {
        self.stream.write_all(frame).unwrap();

        read_frame(&mut self.stream).unwrap()
    }

    /// Like `request`, but None once the server closed the connection.
    pub fn try_request(&mut self, request: &Request) -> Option<Response> {
        write_frame(&mut self.stream, request).ok()?;

        read_frame(&mut self.stream).ok()
    }

    pub fn tree(&mut self) -> Vec<Node> {
        match self.request(&Request::Tree) {
            Response::Tree { nodes, .. } => nodes,
            other => panic!("tree refused: {other:?}"),
        }
    }
}

impl Watcher {
    /// The next frame from the server. None once it closed the connection.
    pub fn listen(&mut self) -> Option<Response> {
        read_frame(&mut self.stream).ok()
    }

    /// Reads `Notify` frames until one matches `wanted`, and returns its `head_seq`.
    pub fn until(&mut self, wanted: bool) -> u64 {
        loop {
            match self.listen() {
                Some(Response::Notify {
                    head_seq,
                    wanted: now,
                }) if now == wanted => return head_seq,
                Some(Response::Notify { .. }) => {}
                other => panic!("expected Notify, got {other:?}"),
            }
        }
    }
}

impl Drop for Harness {
    fn drop(&mut self) {
        self.kill();
    }
}

impl Harness {
    /// The memory the server process has in use, in bytes.
    pub fn rss_bytes(&self) -> u64 {
        self.memory("VmRSS:")
    }

    /// The most memory it had in use since it started, in bytes.
    pub fn peak_bytes(&self) -> u64 {
        self.memory("VmHWM:")
    }

    fn memory(&self, field: &str) -> u64 {
        let status = std::fs::read_to_string(format!("/proc/{}/status", self.child.id())).unwrap();
        let line = status.lines().find(|line| line.starts_with(field));
        let kib = line.unwrap().split_whitespace().nth(1).unwrap();

        kib.parse::<u64>().unwrap() * 1024
    }

    pub fn admin_address(&self) -> String {
        self.admin.clone()
    }

    pub fn mounts_address(&self) -> String {
        self.mounts.clone()
    }

    /// Asks the admin API for something and hangs up before it answers.
    pub fn ask_and_hang_up(&self, method: &str, path: &str, body: &serde_json::Value) {
        let body = body.to_string();
        let mut stream = TcpStream::connect(&self.admin).unwrap();
        write!(
            stream,
            "{method} {path} HTTP/1.1\r\nHost: test\r\nAuthorization: Bearer {ADMIN_SECRET}\r\n\
             Content-Type: application/json\r\nContent-Length: {}\r\n\r\n{body}",
            body.len()
        )
        .unwrap();
        std::thread::sleep(std::time::Duration::from_millis(500));
    }

    /// Connects and says hello. Err holds the errno the server answered.
    pub fn connect(&self, token: &str, client_id: &str) -> Result<Client, i32> {
        self.connect_at(token, client_id, None)
    }

    /// Connects the way a mount does: `resume_at` is set by one that comes back as the holder
    /// of the whole lease.
    pub fn connect_at(
        &self,
        token: &str,
        client_id: &str,
        resume_at: Option<u64>,
    ) -> Result<Client, i32> {
        self.connect_after(token, client_id, resume_at, 0)
    }

    /// `connect_at` for a mount that last heard of `run`.
    pub fn connect_after(
        &self,
        token: &str,
        client_id: &str,
        resume_at: Option<u64>,
        run: Ino,
    ) -> Result<Client, i32> {
        let mut stream = self.raw();
        write_frame(
            &mut stream,
            &Greeting::new(&Request::Hello {
                token: token.to_string(),
                client_id: client_id.to_string(),
                identity: None,
                resume_at: resume_at,
                delegated: Vec::new(),
                mode: file_system::proto::WriteMode::Auto,
                rules: Vec::new(),
                run: run,
            }),
        )
        .unwrap();
        match read_frame(&mut stream).unwrap() {
            Response::Welcome {
                lease,
                next_ino,
                head_seq,
                last_commit,
                opened,
                ..
            } => Ok(Client {
                opened: opened,
                lease: lease,
                next_ino: next_ino,
                head_seq: head_seq,
                last_commit: last_commit,
                stream: stream,
            }),
            Response::Error { code, .. } => Err(code),
            other => panic!("unexpected hello answer: {other:?}"),
        }
    }

    /// One admin API call. Returns the status and the body.
    pub fn http(
        &self,
        method: &str,
        path: &str,
        body: Option<&[u8]>,
        headers: &[(&str, &str)],
    ) -> (u16, Vec<u8>) {
        let mut request = ureq::request(method, &format!("http://{}{path}", self.admin))
            .set("Authorization", &format!("Bearer {ADMIN_SECRET}"));
        for (name, value) in headers {
            request = request.set(name, value);
        }
        let response = match body {
            Some(body) => request.send_bytes(body),
            None => request.call(),
        };
        let response = match response {
            Ok(response) => response,
            Err(ureq::Error::Status(_, response)) => response,
            Err(error) => panic!("{method} {path}: {error}"),
        };
        let status = response.status();
        let mut bytes = Vec::new();
        response.into_reader().read_to_end(&mut bytes).unwrap();

        (status, bytes)
    }

    pub fn json(
        &self,
        method: &str,
        path: &str,
        body: Option<serde_json::Value>,
    ) -> (u16, serde_json::Value) {
        let body = body.map(|body| body.to_string().into_bytes());
        let (status, bytes) = self.http(
            method,
            path,
            body.as_deref(),
            &[("Content-Type", "application/json")],
        );

        (
            status,
            serde_json::from_slice(&bytes).unwrap_or(serde_json::Value::Null),
        )
    }

    /// True once the server process has ended.
    pub fn exited(&mut self) -> bool {
        self.child.try_wait().unwrap().is_some()
    }

    /// SIGKILL, no goodbye.
    pub fn kill(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }

    pub fn raw(&self) -> TcpStream {
        let stream = TcpStream::connect(&self.mounts).unwrap();
        stream.set_nodelay(true).unwrap();

        stream
    }

    /// Opens a notification connection with `Watch`.
    pub fn watch(&self, token: &str, client_id: &str) -> Watcher {
        let mut stream = self.raw();
        let request = Request::Watch {
            token: token.to_string(),
            client_id: client_id.to_string(),
        };
        write_frame(&mut stream, &Greeting::new(&request)).unwrap();

        Watcher { stream: stream }
    }

    /// Starts the server again with other extra flags and no extra environment, after `kill`.
    pub fn restart_with(&mut self, extra: &[&str]) {
        self.extra = extra.iter().map(|arg| arg.to_string()).collect();
        self.env.clear();
        self.restart();
    }

    /// Starts the server again with other environment variables, such as `FILE_SYSTEM_FAULT`, and
    /// the same flags, after `kill`.
    pub fn restart_with_env(&mut self, env: &[(&str, &str)]) {
        self.env = env
            .iter()
            .map(|(name, value)| (name.to_string(), value.to_string()))
            .collect();
        self.restart();
    }

    /// Starts the server again on the same data dir and store, killing it first when it runs.
    pub fn restart(&mut self) {
        self.restart_child();
        assert!(self.wait_ready(), "server did not come up");
    }

    /// Starts a server. The store is `FILE_SYSTEM_TEST_STORE` plus a random suffix when set, a
    /// local directory otherwise.
    pub fn start(extra: &[&str]) -> Harness {
        Harness::start_with_env(extra, &[])
    }

    /// Starts a server with extra environment variables, such as `FILE_SYSTEM_FAULT`.
    pub fn start_with_env(extra: &[&str], env: &[(&str, &str)]) -> Harness {
        let scratch = tempfile::tempdir().unwrap();
        let unique = scratch
            .path()
            .file_name()
            .unwrap()
            .to_string_lossy()
            .trim_start_matches('.')
            .to_lowercase();
        let store = match std::env::var("FILE_SYSTEM_TEST_STORE") {
            Ok(base) => format!("{}/{unique}", base.trim_end_matches('/')),
            Err(_) => format!("file://{}", scratch.path().join("store").display()),
        };
        Harness::start_in(scratch, &store, extra, env).expect("server did not come up")
    }

    /// Starts a server with `extra` flags, or None when it ended before it was up, such as when
    /// a port in `extra` was taken after it was picked.
    pub fn try_start(extra: &[&str]) -> Option<Harness> {
        let scratch = tempfile::tempdir().unwrap();
        let store = format!("file://{}", scratch.path().join("store").display());

        Harness::start_in(scratch, &store, extra, &[])
    }

    /// Starts a server on `store` with extra flags and environment variables.
    pub fn start_at(store: &str, extra: &[&str], env: &[(&str, &str)]) -> Harness {
        Harness::start_in(tempfile::tempdir().unwrap(), store, extra, env)
            .expect("server did not come up")
    }

    /// Starts a server, picking its mount and admin ports again when one was taken in the
    /// meantime. None when it still ends before it is up.
    fn start_in(
        scratch: tempfile::TempDir,
        store: &str,
        extra: &[&str],
        env: &[(&str, &str)],
    ) -> Option<Harness> {
        let store = store.to_string();
        let (mounts, admin) = (free_address(), free_address());
        let data_dir = scratch.path().join("data");
        let extra: Vec<String> = extra.iter().map(|arg| arg.to_string()).collect();
        let env: Vec<(String, String)> = env
            .iter()
            .map(|(name, value)| (name.to_string(), value.to_string()))
            .collect();
        let child = spawn(&mounts, &admin, &data_dir, &store, &extra, &env);
        let mut harness = Harness {
            data_dir: data_dir,
            store: store,
            admin: admin,
            child: child,
            env: env,
            extra: extra,
            mounts: mounts,
            _scratch: scratch,
        };
        for _ in 0..PORT_TRIES {
            if harness.wait_ready() {
                return Some(harness);
            }
            (harness.mounts, harness.admin) = (free_address(), free_address());
            harness.restart_child();
        }

        None
    }

    fn restart_child(&mut self) {
        self.kill();
        self.child = spawn(
            &self.mounts,
            &self.admin,
            &self.data_dir,
            &self.store,
            &self.extra,
            &self.env,
        );
    }

    pub fn token(&self, disk: &str, write: bool) -> String {
        self.mint(disk, write, None)
    }

    /// A token that may write, confined to the directory `root` of the disk.
    pub fn token_at(&self, disk: &str, root: &str) -> String {
        self.mint(disk, true, Some(root.to_string()))
    }

    fn mint(&self, disk: &str, write: bool, root: Option<String>) -> String {
        mint_token(
            TOKEN_SECRET.as_bytes(),
            &Claims {
                aud: Audience::Mount,
                disk: disk.to_string(),
                exp: unix_now() + 600,
                iat_ms: unix_now_ms(),
                write: write,
                sub: None,
                root: root,
                once: false,
                anywhere: false,
            },
        )
    }

    /// Waits until the store holds everything `disk` was asked to keep.
    pub fn wait_uploaded(&self, disk: &str) {
        let deadline = Instant::now() + Duration::from_secs(60);
        loop {
            let (_, status) = self.json("GET", &format!("/v1/disks/{disk}"), None);
            if status["in_store"] == true {
                return;
            }
            assert!(
                Instant::now() < deadline,
                "disk {disk} never finished uploading: {status}"
            );
            std::thread::sleep(Duration::from_millis(50));
        }
    }

    /// True once the server answers; false when it ended first.
    fn wait_ready(&mut self) -> bool {
        let deadline = Instant::now() + Duration::from_secs(20);
        while ureq::get(&format!("http://{}/healthz", self.admin))
            .call()
            .is_err()
        {
            if self.exited() {
                return false;
            }
            assert!(Instant::now() < deadline, "server did not come up");
            std::thread::sleep(Duration::from_millis(20));
        }

        true
    }
}

pub fn create(parent: Ino, name: &str, ino: Ino, kind: Kind) -> Op {
    Op::Create {
        parent: parent,
        name: name.as_bytes().to_vec(),
        ino: ino,
        kind: kind,
        mode: 0o644,
        uid: 1000,
        gid: 1000,
        target: (kind == Kind::Symlink).then(|| b"docs/readme".to_vec()),
        mtime_ns: 42,
    }
}

pub fn find(nodes: &[Node], ino: Ino) -> Option<&Node> {
    nodes.iter().find(|node| node.attr.ino == ino)
}

pub fn rename(parent: Ino, name: &str, new_parent: Ino, new_name: &str) -> Op {
    Op::Rename {
        parent: parent,
        name: name.as_bytes().to_vec(),
        new_parent: new_parent,
        new_name: new_name.as_bytes().to_vec(),
    }
}

pub fn write(ino: Ino, offset: u64, data: &[u8]) -> Op {
    Op::Write {
        ino: ino,
        offset: offset,
        data: data.to_vec(),
    }
}

/// An address nobody listens on. The ports come in blocks of 100, each held by a listener on its first
/// one, so no two processes give out the same, and lie below those the kernel gives to outgoing
/// connections: a server that is started again finds its port free.
pub fn free_address() -> String {
    static BLOCK: Mutex<Option<(TcpListener, u16)>> = Mutex::new(None);
    let mut block = BLOCK.lock().unwrap_or_else(PoisonError::into_inner);
    loop {
        if let Some((guard, used)) = block.as_mut().filter(|(_, used)| *used < 99) {
            *used += 1;
            let port = guard.local_addr().unwrap().port() + *used;
            if TcpListener::bind(("127.0.0.1", port)).is_ok() {
                return format!("127.0.0.1:{port}");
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

fn spawn(
    mounts: &str,
    admin: &str,
    data_dir: &std::path::Path,
    store: &str,
    extra: &[String],
    env: &[(String, String)],
) -> Child {
    Command::new(env!("CARGO_BIN_EXE_file-system"))
        .args([
            "serve",
            "--listen",
            mounts,
            "--admin",
            admin,
            "--store",
            store,
            "--data-dir",
        ])
        .arg(data_dir)
        .arg("--allow-file-plain")
        .args(extra)
        .envs(env.iter().map(|(name, value)| (name, value)))
        .env("FILE_SYSTEM_TOKEN_SECRET", TOKEN_SECRET)
        .env("FILE_SYSTEM_ADMIN_SECRET", ADMIN_SECRET)
        .stdout(Stdio::null())
        .spawn()
        .unwrap()
}
