//! The fence of a disk: deletes, purges and undeletes that arrive late, twice, at the same time as others
//! or half, against the real server. `formal/FileSystem/Fence.lean` proves the rules; here they hold in
//! the code.

mod common;

use common::Harness;
use file_system::proto::{Audience, Claims, mint_token, unix_now, unix_now_ms};
use serde_json::{Value, json};
use std::time::{Duration, Instant};

const FILE: &str = "/v1/disks/d/file?path=/";

/// A request of the generated test as it was sent, which may arrive at any later time.
#[derive(Clone, Debug)]
struct Sent {
    fence: u64,
    act: Act,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Act {
    Delete,
    Purge,
    Undelete { before: u64 },
}

/// The workspace as whoever calls the server keeps it: see "The fence" in README.md.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Row {
    Live,
    Trash,
    Restoring,
    Purging,
}

fn delete(server: &Harness, query: &str) -> (u16, Value) {
    server.json("DELETE", &format!("/v1/disks/d?{query}"), None)
}

fn undelete(server: &Harness, query: &str) -> (u16, Value) {
    server.json("POST", &format!("/v1/disks/d/undelete?{query}"), None)
}

fn write(server: &Harness, name: &str) -> u16 {
    server
        .http("PUT", &format!("{FILE}{name}"), Some(name.as_bytes()), &[])
        .0
}

fn reads(server: &Harness, name: &str) -> bool {
    server.http("GET", &format!("{FILE}{name}"), None, &[]) == (200, name.as_bytes().to_vec())
}

/// A mount token for the disk, stamped `iat_ms`.
fn token(iat_ms: u64) -> String {
    let claims = Claims {
        aud: Audience::Mount,
        disk: "d".to_string(),
        exp: unix_now() + 600,
        iat_ms: iat_ms,
        write: false,
        sub: None,
        root: None,
        once: false,
        anywhere: false,
    };

    mint_token(common::TOKEN_SECRET.as_bytes(), &claims)
}

/// True when a mount with `token` gets in. It leaves again.
fn opens(server: &Harness, token: &str) -> bool {
    match server.connect(token, "m") {
        Ok(client) => {
            client.bye();
            true
        }
        Err(_) => false,
    }
}

/// Sends a request whose answer may never come, as the test hook ends the server.
fn cut_off(server: &mut Harness, method: &str, path: &str) {
    server.ask_and_hang_up(method, path, &json!({}));
    let started = Instant::now();
    while !server.exited() {
        assert!(started.elapsed() < Duration::from_secs(10), "{path}");
        std::thread::sleep(Duration::from_millis(20));
    }
}

/// What a request with a lower fence than the disk has gets: nothing changed, and the fence there is.
#[test]
fn a_late_delete_changes_nothing() {
    let mut server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/d", None).0, 201);
    assert_eq!(write(&server, "a"), 200);
    let deleted = unix_now_ms();
    assert_eq!(delete(&server, "fence=1").0, 204);
    assert_eq!(delete(&server, "fence=1").0, 204, "a retry");
    assert_eq!(delete(&server, "").0, 404, "by hand, as ever");
    let back = format!("fence=2&before={deleted}");
    assert_eq!(undelete(&server, &back).0, 204);
    assert_eq!(undelete(&server, &back).0, 204, "a retry");
    assert_eq!(write(&server, "b"), 200);
    let late = |server: &Harness, fence: u64| {
        for answer in [
            delete(server, "fence=1"),
            delete(server, "fence=1&purge=1"),
            undelete(server, "fence=1"),
        ] {
            assert_eq!(answer.0, 409, "{}", answer.1);
            assert_eq!(
                (&answer.1["code"], &answer.1["fence"]),
                (&json!("fenced"), &json!(fence))
            );
        }
        assert!(reads(server, "a") && reads(server, "b"));
    };
    late(&server, 2);
    server.wait_uploaded("d");
    server.kill();
    std::fs::remove_dir_all(&server.data_dir).unwrap();
    server.restart();
    late(&server, 2);
    let second = Harness::start_at(&server.store, &[], &[]);
    late(&second, 2);
    server.kill();
    assert_eq!(delete(&second, "").0, 204, "without a fence, as ever");
    assert_eq!(undelete(&second, "").0, 204);
    assert_eq!(undelete(&second, "").0, 404, "it is not in the trash");
    late(&second, 2);
    assert_eq!(delete(&second, "fence=3").0, 204);
    assert_eq!(delete(&second, "fence=2&purge=1").0, 409);
    assert_eq!(delete(&second, "fence=4&purge=1").0, 204);
    assert_eq!(undelete(&second, "fence=5").0, 404, "a purge is final");
}

/// An undelete of a disk that is live is no error: it takes the fence and ends the tokens up to `before`,
/// by the millisecond.
#[test]
fn an_undelete_of_a_live_disk_takes_the_fence() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/d", None).0, 201);
    std::thread::sleep(Duration::from_millis(5));
    let before = unix_now_ms();
    let (old, new) = (token(before), token(before + 1));
    assert!(opens(&server, &old));
    let seconds = undelete(&server, &format!("fence=1&before={}", before / 1000));
    assert_eq!(seconds.0, 400, "{}", seconds.1);
    assert_eq!(
        undelete(&server, &format!("fence=1&before={before}")).0,
        204
    );
    assert!(!opens(&server, &old) && opens(&server, &new));
    assert_eq!(delete(&server, "fence=0").0, 409);
    let status = server.json("GET", "/v1/disks/d", None).1;
    assert_eq!(status["tokens_from"], before + 1, "{status}");
}

/// Two servers have the disk: one checked a delete and has yet to write it down when the other brings the
/// disk back. The delete comes too late then. The `pause-fence` hook holds it for 2 s.
#[test]
fn a_check_and_its_change_are_one_step() {
    let s3 = common::s3::FakeS3::start();
    let env = s3.env();
    let mut env: Vec<(&str, &str)> = env.iter().map(|(name, at)| (*name, at.as_str())).collect();
    let second = Harness::start_at("s3://bucket/disks", &[], &env);
    assert_eq!(second.json("PUT", "/v1/disks/d", None).0, 201);
    assert_eq!(write(&second, "a"), 200);
    second.wait_uploaded("d");
    env.push(("FILE_SYSTEM_FAULT", "pause-fence"));
    let first = Harness::start_at("s3://bucket/disks", &[], &env);
    std::thread::scope(|scope| {
        let late = scope.spawn(|| delete(&first, "fence=1"));
        std::thread::sleep(Duration::from_secs(1));
        let restored = undelete(&second, &format!("fence=2&before={}", unix_now_ms()));
        assert_eq!(restored.0, 204, "{}", restored.1);
        let late = late.join().unwrap();
        assert_eq!((late.0, &late.1["fence"]), (409, &json!(2)), "{}", late.1);
    });
    let third = Harness::start_at("s3://bucket/disks", &[], &env[..env.len() - 1]);
    assert!(reads(&third, "a"));
}

/// The server ends between the two things that a delete and an undelete do: what it did is no harm, and
/// the request sent again does all of it.
#[test]
fn a_request_cut_off_half_way_is_finished_by_the_next() {
    let mut server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/d", None).0, 201);
    assert_eq!(write(&server, "a"), 200);
    let old = token(unix_now_ms());
    server.restart_with_env(&[("FILE_SYSTEM_FAULT", "crash-before-trash")]);
    cut_off(&mut server, "DELETE", "/v1/disks/d?fence=1");
    server.restart_with_env(&[]);
    assert!(reads(&server, "a") && !opens(&server, &old));
    assert_eq!(delete(&server, "fence=1").0, 204);
    let before = unix_now_ms();
    let back = format!("/v1/disks/d/undelete?fence=2&before={before}");
    server.restart_with_env(&[("FILE_SYSTEM_FAULT", "crash-before-undelete")]);
    cut_off(&mut server, "POST", &back);
    server.restart_with_env(&[]);
    assert!(!reads(&server, "a"), "still in the trash");
    assert_eq!(server.json("POST", &back, None).0, 204);
    assert!(reads(&server, "a") && !opens(&server, &token(before)));
    assert!(opens(&server, &token(unix_now_ms())));
}

/// A purge that stopped half way never gives back what is left, and is finished by the next one, also when
/// all that is left says that there was one.
#[test]
fn a_purge_cut_off_half_way_is_final() {
    for point in ["crash-mid-purge", "crash-before-purged"] {
        let mut server = Harness::start(&[]);
        assert_eq!(server.json("PUT", "/v1/disks/d", None).0, 201);
        assert_eq!(write(&server, "a"), 200);
        server.wait_uploaded("d");
        assert_eq!(delete(&server, "fence=1").0, 204);
        server.restart_with_env(&[("FILE_SYSTEM_FAULT", point)]);
        cut_off(&mut server, "DELETE", "/v1/disks/d?fence=2&purge=1");
        server.restart_with_env(&[]);
        for fence in [1, 3] {
            let back = undelete(&server, &format!("fence={fence}")).0;
            assert!([404, 409].contains(&back), "{point}: {back}");
        }
        assert!(!reads(&server, "a"));
        let again = delete(&server, "fence=2&purge=1").0;
        // The server may have finished it by itself by now.
        assert!([204, 404].contains(&again), "{point}: {again}");
        let made = server.json("PUT", "/v1/disks/d", None);
        assert_eq!(made.0, 201, "{point}: {}", made.1);
        assert!(!reads(&server, "a"));
        assert_eq!(delete(&server, "fence=0").0, 204, "a new disk");
    }
}

/// Deletes, restores, purges, uploads and mounts in random orders, with requests that arrive late, twice,
/// together or never, one paused between its check and its change, and a server that is killed. While the
/// workspace is live every upload that was confirmed is there, and no token from before its latest delete
/// gets in; once it is purged nothing comes back.
#[test]
fn random_orders_keep_a_live_workspace_whole() {
    std::thread::scope(|scope| {
        for seed in 0..6 {
            scope.spawn(move || random_order(seed));
        }
    });
}

fn random_order(seed: u64) {
    let mut random = seed;
    let mut pick = |below: usize| {
        random = random.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mixed = (random ^ (random >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        (mixed ^ (mixed >> 31)) as usize % below
    };
    let pause = [("FILE_SYSTEM_FAULT", "pause-fence")];
    let mut server = Harness::start_with_env(&[], &pause);
    assert_eq!(server.json("PUT", "/v1/disks/d", None).0, 201);
    let (mut row, mut fence, mut deleted_at) = (Row::Live, 0, 0);
    let mut sent: Vec<Sent> = Vec::new();
    let (mut confirmed, mut tokens): (Vec<String>, Vec<u64>) = (Vec::new(), Vec::new());
    let mut story = Vec::new();
    for step in 0..60 {
        let mut send = |sent: &mut Vec<Sent>, act: Act| {
            fence += 1;
            sent.push(Sent { fence, act });
        };
        let choice = pick(100);
        story.push(format!("{step}: {row:?} {choice}"));
        match (row, choice) {
            (Row::Live, 0..40) => {
                let name = format!("f{step}");
                if write(&server, &name) == 200 {
                    confirmed.push(name);
                }
                tokens.push(unix_now_ms());
            }
            (Row::Live, 40..60) => {
                deleted_at = unix_now_ms();
                send(&mut sent, Act::Delete);
                row = Row::Trash;
            }
            (Row::Trash, 0..50) => {
                send(&mut sent, Act::Undelete { before: deleted_at });
                row = Row::Restoring;
            }
            (Row::Restoring, 0..50) => {
                let answer = arrive(&server, sent.last().unwrap());
                assert_eq!(answer, 204, "seed {seed}: {story:#?} {sent:?}");
                row = Row::Live;
            }
            (Row::Restoring, 50..60) => row = Row::Trash,
            (Row::Trash, 50..53) if step > 30 => {
                send(&mut sent, Act::Purge);
                row = Row::Purging;
            }
            (_, 95..) => {
                server.kill();
                server.restart();
            }
            _ if !sent.is_empty() => {
                let some: Vec<Sent> = (0..=pick(3))
                    .map(|_| sent[pick(sent.len())].clone())
                    .collect();
                story.push(format!("{some:?}"));
                std::thread::scope(|scope| {
                    for request in &some {
                        scope.spawn(|| arrive(&server, request));
                    }
                });
            }
            _ => {}
        }
        if row == Row::Live {
            for name in &confirmed {
                assert!(
                    reads(&server, name),
                    "seed {seed}: {name} is gone\n{story:#?}"
                );
            }
            for at in tokens.iter().filter(|at| **at <= deleted_at) {
                assert!(
                    !opens(&server, &token(*at)),
                    "seed {seed}: a revoked token gets in\n{story:#?}"
                );
            }
        }
    }
    if row != Row::Purging {
        fence += 1;
        let act = Act::Purge;
        sent.push(Sent { fence, act });
    }
    assert!([204, 404].contains(&arrive(&server, sent.last().unwrap())));
    for request in &sent {
        assert_eq!(arrive(&server, request), 404, "seed {seed}: {request:?}");
    }
    assert!(confirmed.iter().all(|name| !reads(&server, name)));
}

/// The status that `request` gets.
fn arrive(server: &Harness, request: &Sent) -> u16 {
    let fence = request.fence;
    match request.act {
        Act::Delete => delete(server, &format!("fence={fence}")).0,
        Act::Purge => delete(server, &format!("fence={fence}&purge=1")).0,
        Act::Undelete { before } => undelete(server, &format!("fence={fence}&before={before}")).0,
    }
}
