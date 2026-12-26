//! The security batch: one test per rule where the test proves something.

mod common;

use common::{ADMIN_SECRET, TOKEN_SECRET};
use file_system::proto::REVOKED_FOR_GOOD;
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

/// Starts `file-system serve` with `args` on top of fresh stores, and returns it.
fn serve(args: &[&str], dir: &tempfile::TempDir) -> Child {
    Command::new(env!("CARGO_BIN_EXE_file-system"))
        .arg("serve")
        .args(args)
        .arg("--data-dir")
        .arg(dir.path().join("data"))
        .arg("--store")
        .arg(format!("file://{}", dir.path().join("store").display()))
        .env("FILE_SYSTEM_TOKEN_SECRET", TOKEN_SECRET)
        .env("FILE_SYSTEM_ADMIN_SECRET", ADMIN_SECRET)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap()
}

/// Waits up to five seconds for `child` to exit. None while it still runs.
fn exited(child: &mut Child) -> Option<std::process::ExitStatus> {
    let until = Instant::now() + Duration::from_secs(5);
    while Instant::now() < until {
        if let Some(status) = child.try_wait().unwrap() {
            return Some(status);
        }
        std::thread::sleep(Duration::from_millis(50));
    }

    None
}

/// 1: a bind other hosts can reach needs TLS or `--insecure`; loopback needs neither.
#[test]
fn plaintext_beyond_loopback_needs_insecure() {
    let dir = tempfile::tempdir().unwrap();
    let mut open = serve(&["--listen", "0.0.0.0:0", "--admin", "127.0.0.1:0"], &dir);
    let status = exited(&mut open).expect("serve should refuse a plaintext 0.0.0.0 bind");
    assert!(!status.success());
    let mut stderr = String::new();
    std::io::Read::read_to_string(&mut open.stderr.take().unwrap(), &mut stderr).unwrap();
    assert!(stderr.contains("--insecure"), "{stderr}");

    let mut allowed = serve(
        &[
            "--listen",
            "0.0.0.0:0",
            "--admin",
            "127.0.0.1:0",
            "--insecure",
        ],
        &dir,
    );
    assert!(exited(&mut allowed).is_none(), "--insecure lets it serve");
    let _ = allowed.kill();
    let mut local = serve(&["--listen", "127.0.0.1:0", "--admin", "127.0.0.1:0"], &dir);
    assert!(exited(&mut local).is_none(), "loopback needs no TLS");
    let _ = local.kill();
}

/// A server started by these tests, with the addresses it printed.
struct Running {
    admin: String,
    child: Child,
    /// What the server wrote to stderr so far.
    log: std::sync::Arc<std::sync::Mutex<String>>,
    _dir: tempfile::TempDir,
    mounts: String,
}

impl Drop for Running {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

impl Running {
    /// Starts a loopback server with `args` and waits for its addresses.
    fn start(args: &[&str]) -> Running {
        let dir = tempfile::tempdir().unwrap();
        let mut all = vec!["--listen", "127.0.0.1:0", "--admin", "127.0.0.1:0"];
        all.extend_from_slice(args);
        let mut child = serve(&all, &dir);
        let mut out = std::io::BufReader::new(child.stdout.take().unwrap());
        let mut line = String::new();
        std::io::BufRead::read_line(&mut out, &mut line).unwrap();
        let words: Vec<&str> = line.split_whitespace().collect();
        let mounts = words[words.iter().position(|w| *w == "on").unwrap() + 1].to_string();
        let admin = words.last().unwrap().to_string();
        let log = std::sync::Arc::new(std::sync::Mutex::new(String::new()));
        let (stderr, kept) = (child.stderr.take().unwrap(), log.clone());
        std::thread::spawn(move || {
            for line in
                std::io::BufRead::lines(std::io::BufReader::new(stderr)).map_while(Result::ok)
            {
                kept.lock().unwrap().push_str(&format!("{line}\n"));
            }
        });

        Running {
            admin: admin,
            child: child,
            log: log,
            _dir: dir,
            mounts: mounts,
        }
    }

    fn http(
        &self,
        method: &str,
        path: &str,
        body: Option<serde_json::Value>,
    ) -> (u16, serde_json::Value) {
        let request = ureq::request(method, &format!("http://{}{path}", self.admin))
            .set("Authorization", &format!("Bearer {ADMIN_SECRET}"));
        let response = match body {
            Some(body) => request
                .set("Content-Type", "application/json")
                .send_string(&body.to_string()),
            None => request.call(),
        };
        let response = match response {
            Ok(response) => response,
            Err(ureq::Error::Status(_, response)) => response,
            Err(error) => panic!("{method} {path}: {error}"),
        };
        let status = response.status();

        let text = response.into_string().unwrap_or_default();

        (
            status,
            serde_json::from_str(&text).unwrap_or(serde_json::Value::Null),
        )
    }

    /// Memory the server process has asked for, in KiB, touched or not.
    fn vm_kib(&self) -> u64 {
        let status = std::fs::read_to_string(format!("/proc/{}/status", self.child.id())).unwrap();
        let line = status
            .lines()
            .find(|line| line.starts_with("VmSize:"))
            .unwrap();

        line.split_whitespace().nth(1).unwrap().parse().unwrap()
    }
}

fn token(disk: &str, write: bool) -> String {
    let now = file_system::proto::unix_now();
    let claims = file_system::proto::Claims {
        aud: file_system::proto::Audience::Mount,
        disk: disk.to_string(),
        exp: now + 600,
        iat_ms: file_system::proto::unix_now_ms(),
        write: write,
        sub: None,
        root: None,
        once: false,
        anywhere: false,
    };

    file_system::proto::mint_token(TOKEN_SECRET.as_bytes(), &claims)
}

/// Says Hello on a new connection. The answer and the stream.
fn hello(
    mounts: &str,
    token: &str,
    client_id: &str,
) -> (file_system::proto::Response, std::net::TcpStream) {
    let mut stream = std::net::TcpStream::connect(mounts).unwrap();
    stream
        .set_read_timeout(Some(Duration::from_secs(10)))
        .unwrap();
    let hello = file_system::proto::Request::Hello {
        token: token.to_string(),
        client_id: client_id.to_string(),
        identity: None,
        resume_at: None,
        delegated: Vec::new(),
        mode: file_system::proto::WriteMode::Auto,
        rules: Vec::new(),
        run: 0,
    };
    file_system::proto::write_frame(&mut stream, &file_system::proto::Greeting::new(&hello))
        .unwrap();
    let answer = file_system::proto::read_frame(&mut stream).unwrap();

    (answer, stream)
}

/// True when the server closed `stream` within two seconds.
fn closed(stream: &mut std::net::TcpStream) -> bool {
    use std::io::{ErrorKind, Read};
    stream
        .set_read_timeout(Some(Duration::from_secs(2)))
        .unwrap();
    let mut byte = [0u8; 1];
    match stream.read(&mut byte) {
        Ok(0) => true,
        Ok(_) => false,
        Err(error) => !matches!(error.kind(), ErrorKind::WouldBlock | ErrorKind::TimedOut),
    }
}

/// 2: after Hello a frame larger than a commit is refused before it is read, and a declared
/// length reserves no memory until its bytes arrive.
#[test]
fn request_frames_are_capped_and_buffers_grow_with_bytes() {
    use std::io::Write;
    let server = Running::start(&[]);
    assert_eq!(server.http("PUT", "/v1/disks/big", None).0, 201);
    let (_, mut stream) = hello(&server.mounts, &token("big", true), "m");
    let declared = (file_system::proto::MAX_COMMIT_BYTES + (2 << 20)) as u32;
    stream.write_all(&declared.to_le_bytes()).unwrap();
    match file_system::proto::read_frame::<file_system::proto::Response>(&mut stream).unwrap() {
        file_system::proto::Response::Error { code, .. } => assert_eq!(code, libc::EPROTO),
        other => panic!("{other:?}"),
    }

    let before = server.vm_kib();
    let mut stalled = Vec::new();
    for n in 0..40 {
        let (_, mut stream) = hello(&server.mounts, &token("big", false), &format!("r{n}"));
        let declared = file_system::proto::MAX_COMMIT_BYTES as u32;
        stream.write_all(&declared.to_le_bytes()).unwrap();
        stream.write_all(&[0u8; 16]).unwrap();
        stalled.push(stream);
    }
    std::thread::sleep(Duration::from_millis(500));
    let grown = server.vm_kib().saturating_sub(before);
    assert!(
        grown < 512 * 1024,
        "40 declared 64 MiB frames grew the server by {grown} KiB"
    );
}

/// 2: connections are capped per disk and in all; handshakes in all and per peer; a silent
/// connection is closed after the idle time.
#[test]
fn connections_are_capped_and_idle_ones_closed() {
    let server = Running::start(&[
        "--max-disk-connections",
        "2",
        "--max-connections",
        "6",
        "--max-handshakes-per-ip",
        "2",
        "--idle-secs",
        "2",
    ]);
    assert_eq!(server.http("PUT", "/v1/disks/cap", None).0, 201);
    let reader = token("cap", false);
    let (_, first) = hello(&server.mounts, &reader, "a");
    let (_, second) = hello(&server.mounts, &reader, "b");
    match hello(&server.mounts, &reader, "c").0 {
        file_system::proto::Response::Error { code, .. } => assert_eq!(code, libc::EBUSY),
        other => panic!("a third connection to the disk got in: {other:?}"),
    }
    drop(first);
    std::thread::sleep(Duration::from_millis(200));
    let (welcome, third) = hello(&server.mounts, &reader, "d");
    assert!(
        matches!(welcome, file_system::proto::Response::Welcome { .. }),
        "{welcome:?}"
    );

    let silent_one = std::net::TcpStream::connect(&server.mounts).unwrap();
    let silent_two = std::net::TcpStream::connect(&server.mounts).unwrap();
    let mut over = std::net::TcpStream::connect(&server.mounts).unwrap();
    assert!(
        closed(&mut over),
        "a third handshake from one peer was let in"
    );
    drop((silent_one, silent_two));
    std::thread::sleep(Duration::from_millis(200));

    let mut quiet = third;
    std::thread::sleep(Duration::from_secs(3));
    assert!(
        closed(&mut quiet),
        "a silent connection outlived --idle-secs"
    );
    drop(second);
}

/// 2: the server keeps at most `--max-connections`.
#[test]
fn connections_are_capped_in_all() {
    let server = Running::start(&["--max-connections", "2"]);
    let one = std::net::TcpStream::connect(&server.mounts).unwrap();
    let two = std::net::TcpStream::connect(&server.mounts).unwrap();
    std::thread::sleep(Duration::from_millis(200));
    let mut three = std::net::TcpStream::connect(&server.mounts).unwrap();
    assert!(closed(&mut three), "a third connection was let in");
    drop((one, two));
}

/// 3: a disk's byte and inode limits refuse a commit that would grow it past them, with 507 on
/// the file API and EDQUOT on a mount; a commit that shrinks it still goes through; the limits
/// are in the status, take a re-send, and survive a restart.
#[test]
fn quotas_refuse_growth_past_the_limit() {
    use file_system::proto::{Kind, ROOT_INO};
    let mut server = common::Harness::start(&[]);
    let limits = serde_json::json!({ "limits": { "bytes": 10, "inodes": 4 } });
    let made = server.json("PUT", "/v1/disks/q", Some(limits));
    assert_eq!(
        (made.0, &made.1["limits"]),
        (201, &serde_json::json!({ "bytes": 10, "inodes": 4 }))
    );
    let put = |server: &common::Harness, path: &str, body: &[u8]| {
        server
            .http(
                "PUT",
                &format!("/v1/disks/q/file?path={path}"),
                Some(body),
                &[],
            )
            .0
    };
    assert_eq!(put(&server, "/a", b"12345678"), 200);
    assert_eq!(put(&server, "/b", b"12345"), 507);
    assert_eq!(
        put(&server, "/a", b"123"),
        200,
        "a commit that shrinks the disk goes through"
    );
    assert_eq!(put(&server, "/b", b"1"), 200);
    assert_eq!(put(&server, "/c", b"1"), 200);
    assert_eq!(
        put(&server, "/d", b""),
        507,
        "a fifth inode is over the limit"
    );
    let mut mount = server.connect(&server.token("q", true), "m").unwrap();
    assert_eq!(
        mount.commit_error(vec![common::create(ROOT_INO, "e", 0, Kind::File)]),
        libc::EDQUOT
    );
    let a = server.json("GET", "/v1/disks/q/files?path=/", None).1["files"][0]["ino"]
        .as_u64()
        .unwrap();
    assert_eq!(
        mount.commit_error(vec![common::write(a, 0, b"0123456789")]),
        libc::EDQUOT
    );
    mount.bye();
    let raised = serde_json::json!({ "limits": { "bytes": 100 } });
    assert_eq!(server.json("PUT", "/v1/disks/q", Some(raised)).0, 200);
    assert_eq!(put(&server, "/d", b"more room now"), 200);
    let status = server.json("GET", "/v1/disks/q", None).1;
    assert_eq!(
        (status["bytes"].as_u64(), &status["limits"]),
        (
            Some(18),
            &serde_json::json!({ "bytes": 100, "inodes": null })
        )
    );
    server.kill();
    server.restart();
    assert_eq!(
        server.json("GET", "/v1/disks/q", None).1["limits"]["bytes"],
        100
    );
}

/// 3: below the free-space floor of the data dir no commit is taken (507), reads still work.
#[test]
fn free_space_floor_refuses_commits() {
    let server = common::Harness::start(&["--min-free-bytes", "18000000000000000000"]);
    assert_eq!(server.json("PUT", "/v1/disks/full", None).0, 201);
    let put = server.http("PUT", "/v1/disks/full/file?path=/a", Some(b"x"), &[]);
    assert_eq!(put.0, 507, "{}", String::from_utf8_lossy(&put.1));
    assert_eq!(
        server.json("GET", "/v1/disks/full/files?path=/", None).0,
        200
    );
}

/// 4: a plain disk takes no more data once its bucket is `--plain-backlog-bytes` behind, while
/// other disks go on; once uploads catch up, it takes data again.
#[test]
fn plain_backlog_is_capped_per_disk() {
    let buckets = tempfile::tempdir().unwrap();
    let server = common::Harness::start(&[
        "--plain-backlog-bytes",
        "100",
        "--plain-quiet-secs",
        "2",
        "--plain-relist-secs",
        "2",
    ]);
    for disk in ["slow", "other"] {
        let store = format!("file://{}", buckets.path().join(disk).display());
        let plain = serde_json::json!({ "plain": { "store": store } });
        assert_eq!(
            server
                .json("PUT", &format!("/v1/disks/{disk}"), Some(plain))
                .0,
            201
        );
    }
    let put = |disk: &str, path: &str| {
        let body = [b'x'; 60];
        server
            .http(
                "PUT",
                &format!("/v1/disks/{disk}/file?path={path}"),
                Some(&body),
                &[],
            )
            .0
    };
    assert_eq!(put("slow", "/a"), 200);
    assert_eq!(
        put("slow", "/b"),
        507,
        "a second 60 bytes is past the 100 byte backlog"
    );
    assert_eq!(put("other", "/a"), 200, "another disk is not held back");
    let started = Instant::now();
    while put("slow", "/b") != 200 {
        assert!(
            started.elapsed() < Duration::from_secs(20),
            "uploads never caught up"
        );
        std::thread::sleep(Duration::from_millis(250));
    }
    assert!(buckets.path().join("slow/a").exists());
}

/// 5: a disk nothing uses closes after `--disk-idle-secs`, and the next request opens it
/// again with everything it held.
#[test]
fn idle_disks_close_and_reopen() {
    let server = Running::start(&["--disk-idle-secs", "1", "--upload-delay-ms", "50"]);
    assert_eq!(server.http("PUT", "/v1/disks/sleepy", None).0, 201);
    let put = ureq::put(&format!(
        "http://{}/v1/disks/sleepy/file?path=/a",
        server.admin
    ))
    .set("Authorization", &format!("Bearer {ADMIN_SECRET}"))
    .send_bytes(b"kept");
    assert_eq!(put.unwrap().status(), 200);
    let started = Instant::now();
    while !server
        .log
        .lock()
        .unwrap()
        .contains("disk sleepy: closed while idle")
    {
        assert!(
            started.elapsed() < Duration::from_secs(15),
            "{}",
            server.log.lock().unwrap()
        );
        std::thread::sleep(Duration::from_millis(100));
    }
    let read = ureq::get(&format!(
        "http://{}/v1/disks/sleepy/file?path=/a",
        server.admin
    ))
    .set("Authorization", &format!("Bearer {ADMIN_SECRET}"))
    .call()
    .unwrap()
    .into_string()
    .unwrap();
    assert_eq!(read, "kept");
    let (welcome, _) = hello(&server.mounts, &token("sleepy", true), "m");
    assert!(
        matches!(
            welcome,
            file_system::proto::Response::Welcome { head_seq: 1, .. }
        ),
        "{welcome:?}"
    );
}

fn session_token(disk: &str, sub: &str) -> String {
    let now = file_system::proto::unix_now();
    let claims = file_system::proto::Claims {
        aud: file_system::proto::Audience::Mount,
        disk: disk.to_string(),
        exp: now + 600,
        iat_ms: file_system::proto::unix_now_ms(),
        write: true,
        sub: Some(sub.to_string()),
        root: None,
        once: false,
        anywhere: false,
    };

    file_system::proto::mint_token(TOKEN_SECRET.as_bytes(), &claims)
}

/// 6: revoking a session cuts its new connections at once and its live ones within the grace,
/// leaves other sessions alone, and holds after a restart; one session's client id is not
/// another's, so a token cannot take over another session's resend state.
#[test]
fn sessions_are_revoked_and_kept_apart() {
    use file_system::proto::Response;
    let mut server = common::Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/ses", None).0, 201);
    let (one, two) = (session_token("ses", "sbx-1"), session_token("ses", "sbx-2"));
    let mut first = server.connect(&one, "same-id").unwrap();
    first.commit(
        vec![common::create(
            file_system::proto::ROOT_INO,
            "f",
            0,
            file_system::proto::Kind::File,
        )],
        true,
    );
    first.bye();
    let other = server.connect(&two, "same-id").unwrap();
    assert_eq!(
        other.last_commit, 0,
        "another session does not see this session's commits"
    );
    let mut live = server.connect(&one, "same-id").unwrap();
    assert_eq!(live.last_commit, 1);
    let bad = session_token("ses", "has/slash");
    assert_eq!(server.connect(&bad, "x").err(), Some(libc::EINVAL));

    let revoked = server.json(
        "POST",
        "/v1/disks/ses/revoke",
        Some(serde_json::json!({ "sub": "sbx-1" })),
    );
    assert_eq!(revoked.0, 200);
    assert_eq!(server.connect(&one, "again").err(), Some(REVOKED_FOR_GOOD));
    assert!(
        server.connect(&two, "again").is_ok(),
        "another session goes on"
    );
    std::thread::sleep(Duration::from_secs(6));
    match live.try_request(&file_system::proto::Request::Tree) {
        Some(Response::Error { code, .. }) => assert_eq!(code, libc::EKEYEXPIRED),
        None => {}
        Some(other) => panic!("a revoked session's connection answered {other:?}"),
    }
    drop(other);
    server.kill();
    server.restart();
    assert_eq!(server.connect(&one, "after").err(), Some(REVOKED_FOR_GOOD));
    assert!(server.connect(&two, "after").is_ok());
}

/// A token that lives longer than `--max-token-life` is refused; the disk status shows what it
/// revokes; a session stays revoked while a token of it may live, one stamped ahead too. A create
/// asked again leaves the list out of its answer.
#[test]
fn token_life_is_capped_and_revocations_outlast_every_token() {
    let claims = |seconds: u64| {
        let now = file_system::proto::unix_now();
        file_system::proto::Claims {
            aud: file_system::proto::Audience::Mount,
            disk: "life".to_string(),
            exp: now + seconds,
            iat_ms: file_system::proto::unix_now_ms(),
            write: false,
            sub: Some("sbx-old".to_string()),
            root: None,
            once: false,
            anywhere: false,
        }
    };
    let life =
        |seconds: u64| file_system::proto::mint_token(TOKEN_SECRET.as_bytes(), &claims(seconds));
    let server = common::Harness::start(&["--max-token-life", "2"]);
    assert_eq!(server.json("PUT", "/v1/disks/life", None).0, 201);
    assert_eq!(server.connect(&life(3), "long").err(), Some(libc::EACCES));
    let old = life(2);
    assert!(server.connect(&old, "short").is_ok());

    let revoke = |sub: &str| {
        let body = Some(serde_json::json!({ "sub": sub }));
        assert_eq!(server.json("POST", "/v1/disks/life/revoke", body).0, 200);
    };
    let subs = || {
        let status = server.json("GET", "/v1/disks/life", None).1;
        assert_eq!(status["revoked"]["before"], 0, "{status}");
        let listed = status["revoked"]["subs"].as_array().unwrap().iter();
        listed
            .map(|sub| sub.as_str().unwrap().to_string())
            .collect::<Vec<_>>()
    };
    revoke("sbx-old");
    revoke("s3-key");
    assert_eq!(subs(), ["s3-key", "sbx-old"]);
    assert_eq!(server.connect(&old, "again").err(), Some(REVOKED_FOR_GOOD));
    // A token may be stamped up to 60 s ahead, so it outlives its revocation by that much more.
    std::thread::sleep(Duration::from_secs(8));
    revoke("sbx-mid");
    assert_eq!(subs(), ["s3-key", "sbx-mid", "sbx-old"]);
    let mut ahead = claims(2);
    ahead.iat_ms += 40_000;
    ahead.exp += 40;
    let ahead = file_system::proto::mint_token(TOKEN_SECRET.as_bytes(), &ahead);
    assert_eq!(
        server.connect(&ahead, "ahead").err(),
        Some(REVOKED_FOR_GOOD)
    );
    let (status, again) = server.json("PUT", "/v1/disks/life", None);
    assert_eq!((status, again.get("revoked")), (200, None), "{again}");
    assert!(
        server.connect(&old, "late").is_err(),
        "the token issued before it expired"
    );
}

/// `file-system revoke-self` with a mount token ends that token's session, without the admin
/// secret, and no other; again is fine; a token without a session cannot use it.
#[test]
fn a_token_revokes_its_own_session_only() {
    let server = common::Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/ses", None).0, 201);
    let (one, two) = (session_token("ses", "sbx-1"), session_token("ses", "sbx-2"));
    let revoke_self = |token: &str| {
        let output = Command::new(env!("CARGO_BIN_EXE_file-system"))
            .args(["revoke-self", "--server", &server.mounts_address()])
            .env("FILE_SYSTEM_TOKEN", token)
            .output()
            .unwrap();
        let printed = String::from_utf8_lossy(&output.stdout).into_owned();
        let complained = String::from_utf8_lossy(&output.stderr).into_owned();

        (output.status.success(), printed + &complained)
    };
    let (done, printed) = revoke_self(&one);
    assert!(done, "{printed}");
    assert!(printed.contains(r#"{"revoked":"sbx-1"}"#), "{printed}");
    assert_eq!(server.connect(&one, "after").err(), Some(REVOKED_FOR_GOOD));
    assert!(
        server.connect(&two, "after").is_ok(),
        "another session goes on"
    );
    let status = server.json("GET", "/v1/disks/ses", None).1;
    assert_eq!(status["revoked"]["subs"], serde_json::json!(["sbx-1"]));
    assert!(
        revoke_self(&one).0,
        "a session revoked already answers the same"
    );
    let (done, printed) = revoke_self(&token("ses", true));
    assert!(!done && printed.contains("names no session"), "{printed}");
    assert!(server.connect(&two, "still").is_ok());
}

/// 7: once a checkpoint holds a client's last commit and the client has been gone for
/// `--evict-after-secs`, its commit ids are forgotten; a client still connected is kept.
#[test]
fn gone_clients_are_forgotten_after_a_checkpoint() {
    use file_system::proto::{Kind, ROOT_INO};
    let server = common::Harness::start(&[
        "--checkpoint-secs",
        "1",
        "--upload-delay-ms",
        "50",
        "--evict-after-secs",
        "1",
    ]);
    assert_eq!(server.json("PUT", "/v1/disks/ev", None).0, 201);
    let writer = server.token("ev", true);
    let mut gone = server.connect(&writer, "gone").unwrap();
    gone.commit(vec![common::create(ROOT_INO, "g", 0, Kind::File)], true);
    gone.bye();
    let mut stay = server.connect(&writer, "stay").unwrap();
    stay.commit(vec![common::create(ROOT_INO, "s", 0, Kind::File)], true);
    let started = Instant::now();
    let mut n = 0;
    loop {
        std::thread::sleep(Duration::from_millis(700));
        n += 1;
        stay.commit(
            vec![common::create(ROOT_INO, &format!("t{n}"), 0, Kind::File)],
            true,
        );
        let back = server.connect(&writer, "gone").unwrap();
        if back.last_commit == 0 {
            break;
        }
        back.bye();
        assert!(
            started.elapsed() < Duration::from_secs(20),
            "the gone client was never forgotten"
        );
    }
    stay.bye();
    let stay_back = server.connect(&writer, "stay").unwrap();
    assert!(
        stay_back.last_commit > 0,
        "a client connected through the checkpoint is kept"
    );
}

/// Starts a loopback server with these secrets. The child and the stdout line with addresses.
fn serve_with_secrets(dir: &tempfile::TempDir, secrets: &[(&str, &str)]) -> (Child, String) {
    let mut child = Command::new(env!("CARGO_BIN_EXE_file-system"))
        .args([
            "serve",
            "--listen",
            "127.0.0.1:0",
            "--admin",
            "127.0.0.1:0",
            "--data-dir",
        ])
        .arg(dir.path().join("data"))
        .arg("--store")
        .arg(format!("file://{}", dir.path().join("store").display()))
        .env_remove("FILE_SYSTEM_TOKEN_SECRET_PREVIOUS")
        .envs(secrets.iter().copied())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut line = String::new();
    let mut out = std::io::BufReader::new(child.stdout.take().unwrap());
    let _ = std::io::BufRead::read_line(&mut out, &mut line);

    (child, line)
}

/// 8: secrets are at least 32 bytes; a token names the secret that signed it, and a server
/// takes tokens of its current and previous secret and no other; the process is not dumpable
/// and makes no core dumps.
#[test]
fn secrets_rotate_by_key_id() {
    use std::os::unix::fs::MetadataExt;
    let (current, previous, old) = ("c".repeat(32), "p".repeat(32), "o".repeat(32));
    let dir = tempfile::tempdir().unwrap();
    let (mut short, _) = serve_with_secrets(
        &dir,
        &[
            ("FILE_SYSTEM_TOKEN_SECRET", &"s".repeat(31)),
            ("FILE_SYSTEM_ADMIN_SECRET", ADMIN_SECRET),
        ],
    );
    assert!(
        !exited(&mut short)
            .expect("a 31 byte secret must be refused")
            .success()
    );

    let (mut child, line) = serve_with_secrets(
        &dir,
        &[
            ("FILE_SYSTEM_TOKEN_SECRET", &current),
            ("FILE_SYSTEM_TOKEN_SECRET_PREVIOUS", &previous),
            ("FILE_SYSTEM_ADMIN_SECRET", ADMIN_SECRET),
        ],
    );
    let words: Vec<&str> = line.split_whitespace().collect();
    let mounts = words[words.iter().position(|w| *w == "on").unwrap() + 1].to_string();
    let admin = words.last().unwrap().to_string();
    let made = ureq::put(&format!("http://{admin}/v1/disks/rot"))
        .set("Authorization", &format!("Bearer {ADMIN_SECRET}"))
        .call();
    assert_eq!(made.unwrap().status(), 201);
    let mint = |secret: &str| {
        let now = file_system::proto::unix_now();
        let claims = file_system::proto::Claims {
            aud: file_system::proto::Audience::Mount,
            disk: "rot".to_string(),
            exp: now + 600,
            iat_ms: file_system::proto::unix_now_ms(),
            write: false,
            sub: None,
            root: None,
            once: false,
            anywhere: false,
        };
        file_system::proto::mint_token(secret.as_bytes(), &claims)
    };
    let kid = file_system::proto::kid(current.as_bytes());
    assert!(mint(&current).starts_with(&format!("v2.{kid}.")));
    let welcomed = |secret: &str| {
        matches!(
            hello(&mounts, &mint(secret), "m").0,
            file_system::proto::Response::Welcome { .. }
        )
    };
    assert!(welcomed(&current) && welcomed(&previous));
    assert!(!welcomed(&old));

    let proc_dir = format!("/proc/{}", child.id());
    if unsafe { libc::geteuid() } != 0 {
        assert_eq!(
            std::fs::metadata(format!("{proc_dir}/environ"))
                .unwrap()
                .uid(),
            0,
            "the server is dumpable"
        );
    }
    let limits = std::fs::read_to_string(format!("{proc_dir}/limits")).unwrap();
    let core = limits
        .lines()
        .find(|line| line.starts_with("Max core file size"))
        .unwrap();
    assert_eq!(core.split_whitespace().nth(4), Some("0"), "{core}");
    let _ = child.kill();
    let _ = child.wait();
}

/// 9: a plain disk takes a `file://` bucket only with `--allow-file-plain`, and reaches no
/// loopback, private or link-local endpoint, by address or by name, without
/// `--allow-private-endpoints`.
#[test]
fn plain_buckets_reach_public_endpoints_only() {
    let buckets = tempfile::tempdir().unwrap();
    let credentials = serde_json::json!({ "access_key_id": "test-key-id", "secret_access_key": "test-secret-key" });
    let s3 = |endpoint: &str| {
        serde_json::json!({ "plain": {
            "store": "s3://bucket/p", "region": "us-east-1", "endpoint": endpoint, "credentials": credentials,
        } })
    };
    let file =
        serde_json::json!({ "plain": { "store": format!("file://{}", buckets.path().display()) } });

    let strict = Running::start(&[]);
    let (status, body) = strict.http("PUT", "/v1/disks/f", Some(file.clone()));
    assert!(
        status >= 400 && body.to_string().contains("--allow-file-plain"),
        "{status} {body}"
    );
    for (disk, endpoint) in [
        ("loop", "http://127.0.0.1:9"),
        ("meta", "http://169.254.169.254"),
        ("ula", "http://[fd00::1]:9"),
        ("named", "http://localhost:9"),
    ] {
        let (status, body) = strict.http("PUT", &format!("/v1/disks/{disk}"), Some(s3(endpoint)));
        assert!(
            status >= 400 && body.to_string().contains("--allow-private-endpoints"),
            "{endpoint}: {status} {body}"
        );
    }

    let open = Running::start(&["--allow-file-plain", "--allow-private-endpoints"]);
    assert_eq!(open.http("PUT", "/v1/disks/f", Some(file)).0, 201);
    let (status, body) = open.http("PUT", "/v1/disks/named", Some(s3("http://localhost:9")));
    assert!(
        !body.to_string().contains("--allow-private-endpoints"),
        "{status} {body}"
    );
}

/// 9b: no field of a bucket moves its requests to another host. The region ends up in the host of
/// AWS's own endpoint, where `x@<address>/` would make that address the host.
#[test]
fn no_bucket_field_names_another_host() {
    let near = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    near.set_nonblocking(true).unwrap();
    let port = near.local_addr().unwrap().port();
    let region = format!("x@127.0.0.1:{port}/v1/disks?");
    let keys = serde_json::json!({ "access_key_id": "id", "secret_access_key": "secret",
        "account_key": "a2V5", "service_account_key": "{}" });
    let bucket = |store: &str, region: Option<&str>| serde_json::json!({ "store": store, "region": region, "credentials": keys });
    let strict = Running::start(&[]);
    for (index, config) in [
        bucket("s3://bucket/p", Some(&region)),
        bucket("s3://bucket/p", Some("")),
        bucket("s3://bucket/p", Some("EU-West-1")),
        bucket("s3://bucket/p", Some(&"a".repeat(33))),
        bucket("s3://b!cket/p", Some("eu-west-1")),
        bucket("s3://..bucket/p", Some("eu-west-1")),
        bucket("gs://b!cket/p", None),
        bucket("az://acc.ount/container/p", None),
        bucket("az://account/cont!ainer/p", None),
    ]
    .into_iter()
    .enumerate()
    {
        for kind in ["plain", "import"] {
            let mut body = serde_json::json!({});
            body[kind] = config.clone();
            let (status, said) = strict.http("PUT", &format!("/v1/disks/d{index}"), Some(body));
            assert_eq!(status, 400, "{kind} {config}: {said}");
            assert!(near.accept().is_err(), "{kind} {config} reached this host");
        }
    }
}

/// 11: built without the `faults` feature, the binary holds no `FILE_SYSTEM_FAULT` hook to set.
#[test]
#[cfg_attr(feature = "faults", ignore = "the faults feature builds the hooks in")]
fn binary_without_faults_has_no_hooks() {
    let binary = std::fs::read(env!("CARGO_BIN_EXE_file-system")).unwrap();
    assert!(
        !binary
            .windows(11)
            .any(|window| window == b"FILE_SYSTEM_FAULT")
    );
}

/// 12: a delete moves the disk to the trash: its tokens are cut, live connections included, it
/// no longer opens or takes its id again, and it comes back whole with `undelete`, after a
/// restart too. `?purge=1` deletes it at once, and `--trash-days` purges it unasked.
#[test]
fn deleted_disks_go_to_the_trash() {
    let mut server = common::Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/bin", None).0, 201);
    let put = server.http(
        "PUT",
        "/v1/disks/bin/file?path=/kept",
        Some(b"still here"),
        &[],
    );
    assert_eq!(put.0, 200);
    let (welcome, mut live) = hello(&server.mounts_address(), &token("bin", true), "live");
    assert!(matches!(
        welcome,
        file_system::proto::Response::Welcome { .. }
    ));

    assert_eq!(server.json("DELETE", "/v1/disks/bin", None).0, 204);
    let started = Instant::now();
    while !closed(&mut live) {
        assert!(
            started.elapsed() < Duration::from_secs(10),
            "the live connection was not cut"
        );
    }
    assert_eq!(server.json("GET", "/v1/disks/bin", None).0, 404);
    let listed = server.json("GET", "/v1/disks", None).1;
    assert!(listed["trash"]["bin"]["deleted_at"].is_u64(), "{listed}");
    assert!(
        !listed["disks"]
            .as_array()
            .unwrap()
            .contains(&serde_json::json!("bin"))
    );
    let refused = hello(&server.mounts_address(), &token("bin", true), "late").0;
    // Not `DISK_GONE`: a mount waits for the undelete.
    assert!(
        matches!(
            refused,
            file_system::proto::Response::Error {
                code: file_system::proto::DISK_TRASHED,
                ..
            }
        ),
        "{refused:?}"
    );
    assert_eq!(server.json("PUT", "/v1/disks/bin", None).0, 409);

    server.kill();
    server.restart();
    assert_eq!(
        server.json("GET", "/v1/disks/bin", None).0,
        404,
        "the trash outlives a restart"
    );
    assert_eq!(server.json("POST", "/v1/disks/bin/undelete", None).0, 204);
    let read = server.http("GET", "/v1/disks/bin/file?path=/kept", None, &[]);
    assert_eq!(read, (200, b"still here".to_vec()));
    std::thread::sleep(Duration::from_millis(1100));
    let welcome = hello(&server.mounts_address(), &token("bin", false), "next").0;
    assert!(
        matches!(welcome, file_system::proto::Response::Welcome { .. }),
        "{welcome:?}"
    );

    assert_eq!(server.json("DELETE", "/v1/disks/bin?purge=1", None).0, 204);
    let listed = server.json("GET", "/v1/disks", None).1;
    assert!(listed["trash"].as_object().unwrap().is_empty(), "{listed}");
    assert_eq!(
        server.json("PUT", "/v1/disks/bin", None).0,
        201,
        "a purged id is free again"
    );

    let soon = common::Harness::start(&["--trash-days", "0"]);
    assert_eq!(soon.json("PUT", "/v1/disks/gone", None).0, 201);
    assert_eq!(soon.json("DELETE", "/v1/disks/gone", None).0, 204);
    let started = Instant::now();
    while soon.json("GET", "/v1/disks", None).1["trash"]
        .as_object()
        .is_some_and(|trash| !trash.is_empty())
    {
        assert!(
            started.elapsed() < Duration::from_secs(10),
            "the trash was never purged"
        );
        std::thread::sleep(Duration::from_millis(200));
    }
    assert_eq!(soon.json("PUT", "/v1/disks/gone", None).0, 201);
}

/// 13: `/metrics` on the admin port needs the admin secret and gives the server's and each
/// open disk's numbers, with no label but the disk id.
#[test]
fn metrics_cover_the_server_and_each_disk() {
    let server = common::Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/m", None).0, 201);
    let put = server.http("PUT", "/v1/disks/m/file?path=/a", Some(b"12345"), &[]);
    assert_eq!(put.0, 200);
    let (_welcome, _live) = hello(&server.mounts_address(), &token("m", true), "w");
    let unauthorized = ureq::get(&format!("http://{}/metrics", server.admin_address())).call();
    assert!(matches!(unauthorized, Err(ureq::Error::Status(401, _))));

    let (status, body) = server.http("GET", "/metrics", None, &[]);
    let text = String::from_utf8(body).unwrap();
    assert_eq!(status, 200, "{text}");
    let value = |name: &str| -> f64 {
        let line = text
            .lines()
            .find(|line| line.split_whitespace().next() == Some(name))
            .unwrap_or_else(|| panic!("no {name} in\n{text}"));
        line.split_whitespace().nth(1).unwrap().parse().unwrap()
    };
    assert_eq!(value("file_system_connections"), 1.0);
    assert!(value("file_system_open_disks") >= 1.0);
    assert!(value("file_system_data_dir_free_bytes") > 0.0);
    assert_eq!(value("file_system_disk_bytes{disk=\"m\"}"), 5.0);
    assert_eq!(value("file_system_disk_inodes{disk=\"m\"}"), 2.0);
    assert_eq!(value("file_system_disk_writers{disk=\"m\"}"), 1.0);
    assert_eq!(value("file_system_disk_connections{disk=\"m\"}"), 1.0);
    assert!(value("file_system_disk_commits_total{disk=\"m\"}") >= 1.0);
    assert!(value("file_system_disk_fsync_seconds_count{disk=\"m\"}") >= 1.0);
    value("file_system_disk_upload_backlog_records{disk=\"m\"}");
    for line in text.lines().filter(|line| !line.starts_with('#')) {
        let labels = line
            .split_once('{')
            .map_or("", |(_, rest)| rest.split('}').next().unwrap());
        for label in labels.split(',').filter(|label| !label.is_empty()) {
            assert!(
                label.starts_with("disk=") || label.starts_with("le="),
                "{line}"
            );
        }
    }
}
