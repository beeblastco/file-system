//! A store behind a slow line, and one that stands still in the middle of an upload. The `short-stall`
//! hook has the server give a request up after 5 s without progress, not 30.

mod common;

use common::s3::FakeS3;
use common::{Harness, write};
use file_system::proto::{Kind, ROOT_INO};
use serde_json::json;
use std::time::{Duration, Instant};

const STALL: Duration = Duration::from_secs(5);
const MIB: usize = 1 << 20;

/// A server whose store is `s3`, with a disk `main` that acknowledges as `ack` says.
fn start(s3: &FakeS3, ack: &str) -> Harness {
    let mut env = s3.env();
    env.push(("FILE_SYSTEM_FAULT", "short-stall".to_string()));
    let env: Vec<(&str, &str)> = env.iter().map(|(name, at)| (*name, at.as_str())).collect();
    let server = Harness::start_at("s3://bucket/disks", &["--upload-delay-ms", "1000"], &env);
    let made = server.json("PUT", "/v1/disks/main", Some(json!({ "ack": ack })));
    assert_eq!(made.0, 201, "{}", made.1);
    server.wait_uploaded("main");

    server
}

/// Writes `mib` MiB through a mount, which waits for none of it.
fn burst(server: &Harness, mib: usize) {
    let mut mount = server.connect(&server.token("main", true), "m").unwrap();
    let ino = mount.commit_create(ROOT_INO, "burst", Kind::File);
    for at in 0..mib {
        let data = vec![at as u8; MIB];
        mount.commit(vec![write(ino, (at * MIB) as u64, &data)], false);
    }
    mount.bye();
}

/// A small write that is answered when it is durable: the status, and what the server says.
fn save(server: &Harness, name: &str) -> (u16, String) {
    let path = format!("/v1/disks/main/file?path=/{name}");
    let (status, body) = server.http("PUT", &path, Some(b"x"), &[]);

    (status, String::from_utf8_lossy(&body).into_owned())
}

fn behind_secs(server: &Harness) -> u64 {
    let (_, status) = server.json("GET", "/v1/disks/main", None);

    status["store_behind_secs"].as_u64().unwrap()
}

/// 16 MiB go up in one segment, over a line of 1 and of 2.5 MB a second. That takes several times as long
/// as nothing may move, and a save behind them is answered once they and it are in the store.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs the faults feature")]
fn an_upload_that_moves_is_never_given_up() {
    let over = |rate: usize| {
        let s3 = FakeS3::start();
        let server = start(&s3, "store");
        s3.throttle(rate);
        burst(&server, 16);
        let began = Instant::now();
        let (status, answer) = save(&server, "after");
        let took = began.elapsed();
        println!("{rate} bytes/s: {status} after {took:.1?}");
        assert_eq!(status, 200, "{rate} bytes/s after {took:?}: {answer}");
        assert!(
            took > STALL,
            "{rate} bytes/s: only {took:?}, the line was not slow"
        );
        let segments = |request: &&common::s3::Recorded| {
            request.method == "PUT" && request.key.contains("/seg/")
        };
        let puts: Vec<String> = s3
            .requests()
            .iter()
            .filter(segments)
            .map(|put| put.key.clone())
            .collect();
        let mut once = puts.clone();
        once.dedup();
        assert_eq!(puts, once, "a segment went up twice");
        assert_eq!(behind_secs(&server), 0);
    };
    std::thread::scope(|scope| {
        scope.spawn(|| over(1_000_000));
        scope.spawn(|| over(2_500_000));
    });
}

/// The store stops in the middle of an upload. A save that waits for it fails and says why; one on a disk
/// that does not wait goes on. The status and the metrics show both, and once the store comes back it
/// gets everything.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs the faults feature")]
fn a_store_that_stands_still_is_named_and_catches_up() {
    let on = |ack: &str| {
        let s3 = FakeS3::start();
        let server = start(&s3, ack);
        assert_eq!(behind_secs(&server), 0);
        s3.stand_still(2 * MIB);
        burst(&server, 24);
        let began = Instant::now();
        let (status, answer) = save(&server, "waits");
        if ack == "store" {
            assert_eq!(status, 500, "{answer}");
            assert!(answer.contains("has taken nothing for 5 s"), "{answer}");
            let took = began.elapsed();
            assert!(took >= STALL && took < 3 * STALL, "{took:?}");
        } else {
            assert_eq!(status, 200, "{answer}");
            assert!(began.elapsed() < STALL);
        }
        while behind_secs(&server) < 7 {
            assert!(
                began.elapsed() < Duration::from_secs(30),
                "the status shows nothing"
            );
            std::thread::sleep(Duration::from_millis(100));
        }
        let metrics = server.http("GET", "/metrics", None, &[]).1;
        let metrics = String::from_utf8(metrics).unwrap();
        let name = "file_system_disk_store_behind_seconds{disk=\"main\"} ";
        let shown = metrics.lines().find_map(|line| line.strip_prefix(name));
        assert!(shown.unwrap().parse::<u64>().unwrap() >= 7, "{metrics}");

        s3.go_on();
        server.wait_uploaded("main");
        assert_eq!(behind_secs(&server), 0);
        assert_eq!(save(&server, "later").0, 200);
        for name in ["waits", "later"] {
            let path = format!("/v1/disks/main/file?path=/{name}");
            assert_eq!(server.http("GET", &path, None, &[]), (200, b"x".to_vec()));
        }
    };
    std::thread::scope(|scope| {
        scope.spawn(|| on("store"));
        scope.spawn(|| on("local"));
    });
}

/// A store that takes every upload whole and refuses it has taken nothing.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs the faults feature")]
fn a_store_that_refuses_at_the_end_has_taken_nothing() {
    let s3 = FakeS3::start();
    let server = start(&s3, "store");
    s3.refuse_puts(true);
    burst(&server, 8);
    let (status, answer) = save(&server, "waits");
    assert_eq!(status, 500, "{answer}");
    s3.refuse_puts(false);
    server.wait_uploaded("main");
    assert_eq!(save(&server, "later").0, 200);
}
