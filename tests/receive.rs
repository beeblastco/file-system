//! The memory requests may take while they arrive (`--max-receive-bytes`) and answers until they
//! are sent (`--max-send-bytes`): one disk's flood of
//! large requests stays under it and leaves room for the other disks, whoever waits for room is
//! not taken for dead, and an edit that waits for a mount leaves that mount room to answer.

mod common;

use common::{ADMIN_SECRET, Harness, create, write};
use file_system::proto::{
    Greeting, Kind, MAX_COMMIT_BYTES, Op, ROOT_INO, Request, Response, read_frame, write_frame,
};
use std::io::{Read, Write};
use std::net::TcpStream;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

/// The least the server takes: a disk's mounts then have room for one frame of the largest size,
/// and so have its uploads.
const LEAST: &str = "272629760";
/// The least `--max-send-bytes`.
const LEAST_SENT: &str = "67108864";
const MIB: usize = 1 << 20;

/// A frame that commits `len` bytes to inode `ino`.
fn frame(ino: u64, len: usize) -> Vec<u8> {
    let mut frame = Vec::new();
    let commit = Request::Commit {
        id: 1,
        seen: u64::MAX,
        ops: vec![write(ino, 0, &vec![7u8; len])],
        durable: false,
    };
    write_frame(&mut frame, &commit).unwrap();

    frame
}

/// Says Hello as a reader of `disk`, whose commits are taken in and then refused.
fn reader(server: &Harness, disk: &str, client_id: &str) -> TcpStream {
    let mut stream = server.raw();
    let hello = Request::Hello {
        token: server.token(disk, false),
        client_id: client_id.to_string(),
        identity: None,
        resume_at: None,
        delegated: Vec::new(),
        mode: file_system::proto::WriteMode::Auto,
        rules: Vec::new(),
        run: 0,
    };
    write_frame(&mut stream, &Greeting::new(&hello)).unwrap();
    let welcome = read_frame::<Response>(&mut stream).unwrap();
    assert!(matches!(welcome, Response::Welcome { .. }), "{welcome:?}");

    stream
}

/// Starts an upload of `len` bytes to `/slow` of `disk` and sends all but the last byte.
fn slow_upload(server: &Harness, disk: &str, len: usize) -> TcpStream {
    let mut stream = TcpStream::connect(server.admin_address()).unwrap();
    let head = format!(
        "PUT /v1/disks/{disk}/file?path=/slow HTTP/1.1\r\nhost: file-system\r\n\
         authorization: Bearer {ADMIN_SECRET}\r\ncontent-length: {len}\r\n\r\n"
    );
    stream.write_all(head.as_bytes()).unwrap();
    stream.write_all(&vec![1u8; len - 1]).unwrap();

    stream
}

/// PUTs `len` bytes and returns the status, how long it took and the `Retry-After` answered.
fn put(server: &Harness, path: &str, len: usize) -> (u16, Duration, Option<String>) {
    let started = Instant::now();
    let url = format!("http://{}{path}", server.admin_address());
    let sent = ureq::put(&url)
        .set("Authorization", &format!("Bearer {ADMIN_SECRET}"))
        .send_bytes(&vec![2u8; len]);
    let answer = match sent {
        Ok(answer) | Err(ureq::Error::Status(_, answer)) => answer,
        Err(error) => panic!("PUT {path}: {error}"),
    };
    let retry_after = answer.header("retry-after").map(str::to_string);

    (answer.status(), started.elapsed(), retry_after)
}

fn make(server: &Harness, disk: &str) {
    assert_eq!(
        server.json("PUT", &format!("/v1/disks/{disk}"), None).0,
        201
    );
}

/// Waits until `/metrics` says that `name` is at least `least`.
fn wait_metric(server: &Harness, name: &str, least: u64) {
    let deadline = Instant::now() + Duration::from_secs(20);
    loop {
        let text = String::from_utf8(server.http("GET", "/metrics", None, &[]).1).unwrap();
        let line = text.lines().find(|line| line.starts_with(name));
        let value = line.and_then(|line| line.rsplit(' ').next()?.parse::<u64>().ok());
        if value.is_some_and(|value| value >= least) {
            return;
        }
        assert!(Instant::now() < deadline, "{name} stayed at {value:?}");
        std::thread::sleep(Duration::from_millis(20));
    }
}

#[test]
fn a_flood_on_one_disk_stays_under_the_budget_and_leaves_room_for_others() {
    let server = Harness::start(&["--max-receive-bytes", LEAST]);
    make(&server, "flood");
    make(&server, "calm");
    let mut calm = server.connect(&server.token("calm", true), "m").unwrap();
    let file = calm.commit_create(ROOT_INO, "f", Kind::File);
    let before = server.rss_bytes();
    let large = frame(ROOT_INO, MAX_COMMIT_BYTES - MIB);
    let seen = AtomicBool::new(false);
    let (grown, slowest) = std::thread::scope(|scope| {
        for n in 0..12 {
            let (server, large, seen) = (&server, &large, &seen);
            scope.spawn(move || {
                let mut stream = reader(server, "flood", &format!("r{n}"));
                let (most, last) = large.split_at(large.len() - 1);
                stream.write_all(most).unwrap();
                while !seen.load(Ordering::Relaxed) {
                    std::thread::sleep(Duration::from_millis(10));
                }
                stream.write_all(last).unwrap();
                match read_frame(&mut stream).unwrap() {
                    Response::Error { code, .. } => assert_eq!(code, libc::EROFS),
                    other => panic!("{other:?}"),
                }
            });
        }
        std::thread::sleep(Duration::from_secs(2));
        let mut slowest = Duration::ZERO;
        for n in 0..50 {
            let len = if n % 10 == 0 { MIB } else { 4096 };
            let started = Instant::now();
            calm.commit(vec![write(file, 0, &vec![3u8; len])], true);
            slowest = slowest.max(started.elapsed());
        }
        let grown = server.rss_bytes().saturating_sub(before);
        seen.store(true, Ordering::Relaxed);

        (grown, slowest)
    });
    assert!(
        grown < 150 * MIB as u64,
        "a flood on one disk took {} MiB",
        grown / MIB as u64
    );
    assert!(
        slowest < Duration::from_secs(2),
        "a commit to another disk took {slowest:?}"
    );
    std::thread::sleep(Duration::from_millis(300));
    let kept = server.rss_bytes().saturating_sub(before);
    assert!(
        kept < 100 * MIB as u64,
        "idle connections keep {} MiB",
        kept / MIB as u64
    );
}

/// A mount whose commit waits for room keeps its place, though it is recalled meanwhile and says
/// nothing for longer than `--idle-secs` and the grace.
#[test]
fn a_mount_that_waits_for_room_is_not_taken_for_dead() {
    let server = Harness::start(&["--max-receive-bytes", LEAST, "--idle-secs", "3"]);
    make(&server, "d");
    let mut held = server.connect(&server.token("d", true), "held").unwrap();
    let file = held.commit_create(ROOT_INO, "f", Kind::File);
    let hog = std::thread::scope(|scope| {
        let mut hog = reader(&server, "d", "hog");
        let full = MAX_COMMIT_BYTES + MIB / 2;
        hog.write_all(&frame(file, full)[..full / 2]).unwrap();
        wait_metric(&server, "file_system_receiving_bytes", full as u64);
        let server = &server;
        let joined = scope.spawn(move || {
            std::thread::sleep(Duration::from_millis(500));
            server
                .connect(&server.token("d", true), "other")
                .map(|_| ())
        });
        let mut trickle = hog.try_clone().unwrap();
        let ends = Instant::now() + Duration::from_secs(9);
        scope.spawn(move || {
            while Instant::now() < ends {
                trickle.write_all(&[0u8; 64 << 10]).unwrap();
                std::thread::sleep(Duration::from_millis(250));
            }
            trickle.shutdown(std::net::Shutdown::Both).unwrap();
        });
        let started = Instant::now();
        held.commit(vec![write(file, 0, &vec![5u8; 2 * MIB])], true);
        assert!(
            started.elapsed() > Duration::from_secs(7),
            "it did not wait"
        );
        let (_, recalled, _) = held.pull(0, false);
        assert!(recalled, "the other mount asked for nothing");
        held.pull(0, true);
        assert_eq!(joined.join().unwrap(), Ok(()));

        hog
    });
    drop(hog);
    assert_eq!(held.read(file, 0, 4), [5u8; 4]);
}

/// A frame that has room and brings a byte now and then loses its connection, and the mount that
/// waited behind it, recalled meanwhile, commits and keeps its place.
#[test]
fn a_frame_that_makes_no_progress_gives_its_room_back() {
    let server = Harness::start(&["--max-receive-bytes", LEAST, "--idle-secs", "3"]);
    make(&server, "d");
    let mut held = server.connect(&server.token("d", true), "held").unwrap();
    let file = held.commit_create(ROOT_INO, "f", Kind::File);
    let mut hog = reader(&server, "d", "hog");
    let full = MAX_COMMIT_BYTES + MIB / 2;
    hog.write_all(&frame(file, full)[..full / 2]).unwrap();
    wait_metric(&server, "file_system_receiving_bytes", full as u64);
    let done = AtomicBool::new(false);
    std::thread::scope(|scope| {
        let (server, done) = (&server, &done);
        let trickle = scope.spawn(move || trickle(hog, done));
        let joined = scope.spawn(move || {
            std::thread::sleep(Duration::from_millis(500));
            server
                .connect(&server.token("d", true), "other")
                .map(|_| ())
        });
        let watchdog = scope.spawn(move || {
            let gives_up = Instant::now() + Duration::from_secs(20);
            while !done.load(Ordering::Relaxed) && Instant::now() < gives_up {
                std::thread::sleep(Duration::from_millis(50));
            }
            !done.swap(true, Ordering::Relaxed)
        });
        held.commit(vec![write(file, 0, &vec![5u8; 2 * MIB])], true);
        // Before `done`, which ends it: it may hear of its end a little after the commit.
        let cut = trickle.join().unwrap();
        done.store(true, Ordering::Relaxed);
        assert!(!watchdog.join().unwrap(), "the slow frame kept its room");
        assert!(cut, "the slow connection is still open");
        let (_, recalled, _) = held.pull(0, false);
        assert!(recalled, "the other mount asked for nothing");
        held.pull(0, true);
        assert_eq!(joined.join().unwrap(), Ok(()));
    });
    assert_eq!(held.read(file, 0, 4), [5u8; 4]);
}

/// The same for the body of an upload.
#[test]
fn an_upload_that_makes_no_progress_gives_its_room_back() {
    let server = Harness::start(&["--max-receive-bytes", LEAST, "--idle-secs", "3"]);
    make(&server, "d");
    let mut slow = slow_upload(&server, "d", MAX_COMMIT_BYTES);
    slow.set_read_timeout(Some(Duration::from_secs(10)))
        .unwrap();
    let mut answer = [0u8; 12];
    slow.read_exact(&mut answer)
        .expect("the slow upload is still open");
    assert_eq!(&answer, b"HTTP/1.1 408");
    let (status, _, _) = put(&server, "/v1/disks/d/file?path=/large", MAX_COMMIT_BYTES);
    assert_eq!(status, 200);
}

/// An upload that does not say how long it is takes room as its bytes arrive: one that sent little
/// leaves the disk's room to others, and what it sends is taken up to the usual limit.
#[test]
fn an_upload_of_unknown_length_takes_room_as_it_arrives() {
    let server = Harness::start(&["--max-receive-bytes", LEAST]);
    make(&server, "d");
    let chunk = |bytes: &[u8]| {
        let size = format!("{:x}\r\n", bytes.len());
        [size.as_bytes(), bytes, b"\r\n"].concat()
    };
    let start = |path: &str| {
        let mut stream = TcpStream::connect(server.admin_address()).unwrap();
        let head = format!(
            "PUT /v1/disks/d/file?path={path} HTTP/1.1\r\nhost: file-system\r\n\
             authorization: Bearer {ADMIN_SECRET}\r\ntransfer-encoding: chunked\r\n\r\n"
        );
        stream.write_all(head.as_bytes()).unwrap();
        stream
    };
    let status = |stream: &mut TcpStream| {
        let mut answer = [0u8; 12];
        stream.read_exact(&mut answer).unwrap();
        String::from_utf8_lossy(&answer[9..]).into_owned()
    };
    let mut small = start("/small");
    small.write_all(&chunk(&[1u8; 1000])).unwrap();
    std::thread::sleep(Duration::from_millis(300));
    let large = put(&server, "/v1/disks/d/file?path=/large", MAX_COMMIT_BYTES);
    assert_eq!(large.0, 200, "1,000 bytes took the room of the disk");

    let body: Vec<u8> = (0..5 * MIB).map(|at| (at % 251) as u8).collect();
    for part in body.chunks(100_000) {
        small.write_all(&chunk(part)).unwrap();
    }
    wait_metric(&server, "file_system_receiving_bytes", 5 * MIB as u64);
    let refused = put(&server, "/v1/disks/d/file?path=/large", MAX_COMMIT_BYTES);
    assert_eq!(refused.0, 503, "what arrived has no room");
    small.write_all(b"0\r\n\r\n").unwrap();
    assert_eq!(status(&mut small), "200");
    let (_, read) = server.http("GET", "/v1/disks/d/file?path=/small", None, &[]);
    assert!(read == [&[1u8; 1000][..], &body].concat());

    let mut over = start("/over");
    for _ in 0..=MAX_COMMIT_BYTES / MIB {
        over.write_all(&chunk(&vec![1u8; MIB])).unwrap();
    }
    assert_eq!(status(&mut over), "413");
}

/// Sends a byte now and then until `done`. True when the server ended the connection.
fn trickle(mut stream: TcpStream, done: &AtomicBool) -> bool {
    while stream.write_all(&[0u8]).is_ok() {
        if done.load(Ordering::Relaxed) {
            return false;
        }
        std::thread::sleep(Duration::from_millis(100));
    }

    true
}

/// An upload that finds no room waits a little and is told to come back; one to another disk goes
/// through, and so does the next one to the disk once there is room.
#[test]
fn an_upload_without_room_is_told_to_come_back() {
    let server = Harness::start(&["--max-receive-bytes", LEAST]);
    make(&server, "full");
    make(&server, "free");
    let mut slow = slow_upload(&server, "full", MAX_COMMIT_BYTES);
    let small = put(&server, "/v1/disks/full/file?path=/small", 64 << 10);
    assert_eq!(small.0, 200);
    assert!(small.1 < Duration::from_secs(2), "{small:?}");
    let (status, took, retry_after) = put(&server, "/v1/disks/full/file?path=/large", 2 * MIB);
    assert_eq!((status, retry_after.as_deref()), (503, Some("1")));
    assert!(took < Duration::from_secs(10), "{took:?}");
    let (status, _, _) = put(&server, "/v1/disks/full/file?path=/large", MAX_COMMIT_BYTES);
    assert_eq!(status, 503, "a body too large for the socket buffers");
    assert_eq!(put(&server, "/v1/disks/free/file?path=/a", 2 * MIB).0, 200);

    slow.write_all(&[1u8]).unwrap();
    let mut answer = [0u8; 12];
    slow.read_exact(&mut answer).unwrap();
    assert_eq!(&answer, b"HTTP/1.1 200");
    assert_eq!(
        put(&server, "/v1/disks/full/file?path=/large", 2 * MIB).0,
        200
    );
}

/// An upload with `if_version` holds its body while it waits for a mount to send what it holds.
/// The mount needs room for that, and first for an answer that waits behind readers that are
/// stuck: all of it goes through.
#[test]
fn an_edit_that_waits_for_a_mount_leaves_it_room() {
    let least = ["--max-receive-bytes", LEAST, "--max-send-bytes", LEAST_SENT];
    let server = Harness::start(&[&least[..], &["--idle-secs", "5"]].concat());
    make(&server, "d");
    let large = vec![7u8; 64 * MIB];
    let made = server.http("PUT", "/v1/disks/d/file?path=/large", Some(&large), &[]);
    assert_eq!(made.0, 200);
    let download = format!(
        "GET /v1/disks/d/file?path=/large HTTP/1.1\r\nhost: file-system\r\n\
         authorization: Bearer {ADMIN_SECRET}\r\n\r\n"
    );
    let made = server.http("PUT", "/v1/disks/d/file?path=/edited", Some(b"old"), &[]);
    let made: serde_json::Value = serde_json::from_slice(&made.1).unwrap();
    let version = made["version"].as_str().unwrap();
    let mut mount = server.connect(&server.token("d", true), "m").unwrap();
    let file = mount.commit_create(ROOT_INO, "held", Kind::File);
    let nodes = mount.tree();
    let large = nodes.iter().find(|node| node.attr.size == 64 * MIB as u64);
    let large = large.unwrap().attr.ino;
    let _stuck = std::array::from_fn::<_, 20, _>(|_| {
        let mut stuck = TcpStream::connect(server.admin_address()).unwrap();
        stuck.write_all(download.as_bytes()).unwrap();
        stuck
    });
    wait_metric(&server, "file_system_sending_bytes", 32 * MIB as u64);
    std::thread::scope(|scope| {
        let path = format!("/v1/disks/d/file?path=/edited&if_version={version}");
        let server = &server;
        let edit = scope.spawn(move || put(server, &path, MAX_COMMIT_BYTES));
        wait_metric(
            server,
            "file_system_receiving_bytes",
            MAX_COMMIT_BYTES as u64,
        );
        assert_eq!(mount.read(large, 0, 4 * MIB as u32).len(), 4 * MIB);
        mount.commit(
            vec![write(file, 0, &vec![6u8; MAX_COMMIT_BYTES - MIB])],
            true,
        );
        mount.pull(0, true);
        mount.answer_flush();
        let (status, took, _) = edit.join().unwrap();
        assert_eq!(status, 200);
        assert!(took < Duration::from_secs(40), "{took:?}");
    });
}

/// Sends what is not read: `asked` on 80 connections of `open`. Answers how much the server grew
/// and how long a read of another disk took meanwhile.
fn slow_readers(
    server: &Harness,
    open: impl Fn(usize) -> TcpStream,
    asked: &[u8],
) -> (u64, Duration, Vec<TcpStream>) {
    let before = server.rss_bytes();
    let stuck: Vec<TcpStream> = (0..80)
        .map(|n| {
            let mut stream = open(n);
            stream.write_all(asked).unwrap();
            stream
        })
        .collect();
    std::thread::sleep(Duration::from_secs(2));
    let grown = server.rss_bytes().saturating_sub(before);
    let started = Instant::now();
    let other = server.http("GET", "/v1/disks/calm/file?path=/f", None, &[]);
    assert_eq!((other.0, other.1.len()), (200, 3 * MIB));

    (grown, started.elapsed(), stuck)
}

/// Mounts that ask for a lot and read nothing hold little of the server's memory, keep no other
/// disk waiting, and lose their connection, so the next one gets its answer.
#[test]
fn mounts_that_do_not_read_their_answers_hold_little() {
    let server = Harness::start(&["--max-send-bytes", LEAST_SENT, "--idle-secs", "3"]);
    let read = |ino, offset| Request::Read {
        ino: ino,
        offset: offset,
        len: 4 * MIB as u32,
    };
    let ino = stuffed(&server);
    let mut asked = Vec::new();
    for n in 0..16 {
        write_frame(&mut asked, &read(ino, n * 4 * MIB as u64)).unwrap();
    }
    let open = |n| reader(&server, "slow", &format!("r{n}"));
    let (grown, took, stuck) = slow_readers(&server, open, &asked);
    assert!(grown < 100 * MIB as u64, "{} MiB", grown / MIB as u64);
    assert!(took < Duration::from_secs(1), "{took:?}");

    let mut good = reader(&server, "slow", "good");
    // A few of the 80 at a time have room, for the 3 s it takes to cut them.
    good.set_read_timeout(Some(Duration::from_secs(60)))
        .unwrap();
    write_frame(&mut good, &read(ino, 0)).unwrap();
    match read_frame(&mut good).expect("no answer behind readers that are stuck") {
        Response::Data { data } => assert_eq!(data.len(), 4 * MIB),
        other => panic!("{other:?}"),
    }
    let mut large = Vec::new();
    let too_much = Request::Read {
        ino: ino,
        offset: 0,
        len: 4 * MIB as u32 + 1,
    };
    write_frame(&mut large, &too_much).unwrap();
    good.write_all(&large).unwrap();
    match read_frame(&mut good).unwrap() {
        Response::Error { code, .. } => assert_eq!(code, libc::E2BIG),
        other => panic!("{other:?}"),
    }
    drop(stuck);
}

/// The same over the file API.
#[test]
fn downloads_that_are_not_read_hold_little() {
    let server = Harness::start(&["--max-send-bytes", LEAST_SENT, "--idle-secs", "3"]);
    stuffed(&server);
    let asked = format!(
        "GET /v1/disks/slow/file?path=/f HTTP/1.1\r\nhost: file-system\r\n\
         authorization: Bearer {ADMIN_SECRET}\r\n\r\n"
    );
    let open = |_| TcpStream::connect(server.admin_address()).unwrap();
    let (grown, took, stuck) = slow_readers(&server, open, asked.as_bytes());
    assert!(grown < 100 * MIB as u64, "{} MiB", grown / MIB as u64);
    assert!(took < Duration::from_secs(1), "{took:?}");
    let deadline = Instant::now() + Duration::from_secs(30);
    loop {
        let (status, body) = server.http("GET", "/v1/disks/slow/file?path=/f", None, &[]);
        if status == 200 {
            assert_eq!(body, vec![7u8; 64 * MIB]);
            break;
        }
        assert_eq!(status, 503);
        assert!(Instant::now() < deadline, "stuck readers keep their room");
    }
    drop(stuck);
}

/// Disk `slow` with a file of 64 MiB, whose inode it answers, and disk `calm` with one of 3 MiB.
fn stuffed(server: &Harness) -> u64 {
    make(server, "slow");
    make(server, "calm");
    let large = vec![7u8; 64 * MIB];
    let made = server.http("PUT", "/v1/disks/slow/file?path=/f", Some(&large), &[]);
    assert_eq!(made.0, 200);
    assert_eq!(put(server, "/v1/disks/calm/file?path=/f", 3 * MIB).0, 200);
    let listed = server.json("GET", "/v1/disks/slow/files?path=/", None).1;

    listed["files"][0]["ino"].as_u64().unwrap()
}

/// A commit of tiny operations takes many times its size on the wire once it is decoded: it is
/// turned away before that. The largest a mount sends is taken.
#[test]
fn a_commit_of_tiny_operations_is_charged_what_it_takes() {
    let server = Harness::start(&["--max-receive-bytes", LEAST]);
    make(&server, "d");
    let unlinks = |id, count| Request::Commit {
        id: id,
        seen: u64::MAX,
        ops: vec![
            Op::Unlink {
                parent: ROOT_INO,
                name: Vec::new(),
            };
            count
        ],
        durable: false,
    };
    let mut tiny = Vec::new();
    write_frame(&mut tiny, &unlinks(1, 800_000)).unwrap();
    let before = server.peak_bytes();
    std::thread::scope(|scope| {
        for n in 0..6 {
            let (server, tiny) = (&server, &tiny);
            scope.spawn(move || {
                let mut stream = reader(server, "d", &format!("r{n}"));
                let _ = stream.write_all(tiny);
                let _ = read_frame::<Response>(&mut stream);
            });
        }
    });
    let grown = server.peak_bytes().saturating_sub(before);
    assert!(
        grown < 150 * MIB as u64,
        "6 commits of {} MiB took {} MiB",
        tiny.len() / MIB,
        grown / MIB as u64
    );

    let mut mount = server.connect(&server.token("d", true), "m").unwrap();
    let names = (0..20_000).map(|n| {
        let name = format!("{n:0>255}");
        create(ROOT_INO, &name, n + 100, Kind::File)
    });
    mount.numbers();
    mount.commit(names.collect(), true);
}
