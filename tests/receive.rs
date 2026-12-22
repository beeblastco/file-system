//! The memory requests may take while they arrive (`--max-receive-bytes`): one disk's flood of
//! large requests stays under it and leaves room for the other disks, whoever waits for room is
//! not taken for dead, and an edit that waits for a mount leaves that mount room to answer.

mod common;

use byeol::proto::{Kind, MAX_COMMIT_BYTES, ROOT_INO, Request, Response, read_frame, write_frame};
use common::{ADMIN_SECRET, Harness, write};
use std::io::{Read, Write};
use std::net::TcpStream;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

/// The least the server takes: a disk's mounts then have room for one frame of the largest size,
/// and so have its uploads.
const LEAST: &str = "272629760";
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
        resume_at: None,
        delegated: Vec::new(),
        mode: byeol::proto::WriteMode::Auto,
    };
    write_frame(&mut stream, &hello).unwrap();
    let welcome = read_frame::<Response>(&mut stream).unwrap();
    assert!(matches!(welcome, Response::Welcome { .. }), "{welcome:?}");

    stream
}

/// Starts an upload of `len` bytes to `/slow` of `disk` and sends all but the last byte.
fn slow_upload(server: &Harness, disk: &str, len: usize) -> TcpStream {
    let mut stream = TcpStream::connect(server.admin_address()).unwrap();
    let head = format!(
        "PUT /v1/disks/{disk}/file?path=/slow HTTP/1.1\r\nhost: byeol\r\n\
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
        let full = byeol::proto::MAX_COMMIT_BYTES + MIB;
        hog.write_all(&(full as u32).to_le_bytes()).unwrap();
        hog.write_all(&vec![0u8; full / 2]).unwrap();
        wait_metric(&server, "byeol_receiving_bytes", full as u64);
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
                trickle.write_all(&[0u8]).unwrap();
                std::thread::sleep(Duration::from_millis(500));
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

/// An upload with `if_version` holds its body while it waits for a mount to send what it holds,
/// and the mount needs room for that: both go through.
#[test]
fn an_edit_that_waits_for_a_mount_leaves_it_room() {
    let server = Harness::start(&["--max-receive-bytes", LEAST]);
    make(&server, "d");
    let made = server.http("PUT", "/v1/disks/d/file?path=/edited", Some(b"old"), &[]);
    let made: serde_json::Value = serde_json::from_slice(&made.1).unwrap();
    let version = made["version"].as_str().unwrap();
    let mut mount = server.connect(&server.token("d", true), "m").unwrap();
    let file = mount.commit_create(ROOT_INO, "held", Kind::File);
    std::thread::scope(|scope| {
        let path = format!("/v1/disks/d/file?path=/edited&if_version={version}");
        let server = &server;
        let edit = scope.spawn(move || put(server, &path, MAX_COMMIT_BYTES));
        wait_metric(server, "byeol_receiving_bytes", MAX_COMMIT_BYTES as u64);
        std::thread::sleep(Duration::from_millis(500));
        mount.commit(
            vec![write(file, 0, &vec![6u8; MAX_COMMIT_BYTES - MIB])],
            true,
        );
        mount.pull(0, true);
        mount.answer_flush();
        let (status, took, _) = edit.join().unwrap();
        assert_eq!(status, 200);
        assert!(took < Duration::from_secs(20), "{took:?}");
    });
}
