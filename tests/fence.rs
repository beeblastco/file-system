//! The fence of a disk: deletes, purges and undeletes that arrive late, twice, at the same time as others
//! or half, against the real server. `formal/FileSystem/Fence.lean` proves the rules; here they hold in
//! the code.

mod common;

use common::Harness;
use file_system::proto::{
    Audience, Claims, DISK_TRASHED, Kind, ROOT_INO, mint_token, unix_now, unix_now_ms,
};
use serde_json::{Value, json};
use std::time::{Duration, Instant};

const FILE: &str = "/v1/disks/d/file?path=/";
/// The terms of a purge that no disk fits: it only finishes one that began.
const NO_DISK: &str = "purge=1&if_seq=0&if_identity=none";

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

fn head_seq(server: &Harness) -> u64 {
    let status = server.json("GET", "/v1/disks/d", None).1;

    status["head_seq"].as_u64().unwrap()
}

/// The terms of a purge that takes the disk as it is now, or as it was at `seq`.
fn terms(server: &Harness, seq: Option<u64>) -> String {
    let status = server.json("GET", "/v1/disks/d", None).1;
    let seq = seq.unwrap_or_else(|| status["head_seq"].as_u64().unwrap());
    let identity = status["identity"].as_str().unwrap();

    format!("purge=1&if_seq={seq}&if_identity={identity}")
}

/// The millisecond that the disk was made in, as long as nothing revoked its tokens.
fn made_at(server: &Harness) -> u64 {
    let status = server.json("GET", "/v1/disks/d", None).1;

    status["tokens_from"].as_u64().unwrap() - 1
}

/// What a purge gets that names another `head_seq` than the disk's: nothing changed, and the one there is.
fn changed(answer: &(u16, Value), head_seq: u64) -> bool {
    answer.0 == 409 && answer.1["code"] == "changed" && answer.1["head_seq"] == head_seq
}

/// What a purge with terms gets for a disk in the trash.
fn trashed(answer: &(u16, Value)) -> bool {
    answer.0 == 409 && answer.1["code"] == "trashed"
}

/// Whoever read `head_seq` before it decided to purge takes away only what there was then: a write since
/// refuses the purge, which leaves the disk as it was. A mount that writes refuses it as ever.
#[test]
fn a_purge_takes_only_what_its_caller_saw() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/d", None).0, 201);
    assert_eq!(write(&server, "a"), 200);
    let seen = head_seq(&server);
    let old = token(unix_now_ms());
    assert_eq!(write(&server, "b"), 200);
    let refused = delete(&server, &format!("fence=3&{}", terms(&server, Some(seen))));
    assert!(changed(&refused, seen + 1), "{refused:?}");
    assert!(reads(&server, "a") && reads(&server, "b") && opens(&server, &old));
    assert_eq!(delete(&server, "fence=1").0, 204, "the fence is as it was");
    assert_eq!(undelete(&server, "fence=1").0, 204);

    let seen = seen + 1;
    let mut writer = server.connect(&server.token("d", true), "writer").unwrap();
    let held = delete(&server, &terms(&server, Some(seen)));
    assert_eq!((held.0, &held.1["code"]), (409, &Value::Null), "{}", held.1);
    let refused = delete(&server, &terms(&server, Some(seen - 1)));
    assert!(changed(&refused, seen), "{refused:?}");
    writer.commit_create(ROOT_INO, "c", Kind::File);
    writer.bye();
    let late = delete(&server, &terms(&server, Some(seen)));
    assert!(late.0 == 409 && late.1["code"] == "changed", "{late:?}");
    let halves = [
        "if_seq=1&if_identity=x",
        "purge=1&if_seq=1",
        "purge=1&if_identity=x",
        "files=1",
        "purge=1&files=1",
    ];
    for query in halves {
        assert_eq!(delete(&server, query).0, 400, "{query}");
    }
    assert!(reads(&server, "a") && reads(&server, "b"));

    let query = format!("fence=5&{}", terms(&server, None));
    assert_eq!(delete(&server, &query).0, 204);
    assert_eq!(delete(&server, &query).0, 404);
}

/// A caller that wants a purge finished, and nothing else purged, names a disk that cannot be. The live one
/// stays as it is and takes writes, made a moment ago or again under the id, and with a mount that writes.
#[test]
fn terms_that_no_disk_fits_purge_no_live_disk() {
    let server = Harness::start(&[]);
    for _ in 0..2 {
        assert_eq!(server.json("PUT", "/v1/disks/d", None).0, 201);
        let made = server.json("GET", "/v1/disks/d", None).1;
        assert_eq!(made["head_seq"], 0, "{made}");
        let refused = delete(&server, NO_DISK);
        assert!(changed(&refused, 0), "{refused:?}");
        let after = server.json("GET", "/v1/disks/d", None).1;
        assert_eq!(after["identity"], made["identity"]);

        let mut writer = server.connect(&server.token("d", true), "writer").unwrap();
        let refused = delete(&server, NO_DISK);
        assert!(changed(&refused, 0), "{refused:?}");
        writer.commit_create(ROOT_INO, "a", Kind::File);
        writer.bye();
        let refused = delete(&server, NO_DISK);
        assert!(changed(&refused, 1), "{refused:?}");
        assert_eq!(write(&server, "b"), 200);
        assert_eq!(delete(&server, "purge=1").0, 204);
    }
    assert_eq!(delete(&server, NO_DISK).0, 404, "there is none");
}

/// A delete is under way while its workspace is restored and purged, which takes the fence away with the disk,
/// and made again: the disk there is now is not the one it is about. It keeps its tokens, its files and its
/// fence, in the trash too, also when it was made in the very millisecond that the caller looked.
#[test]
fn a_delete_leaves_a_disk_made_since_alone() {
    let mut server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/d", None).0, 201);
    let looked = made_at(&server) + 1;
    let late = format!("fence=1&made_before={looked}");
    assert_eq!(delete(&server, &late).0, 204);
    assert_eq!(delete(&server, &late).0, 204, "sent again");
    assert_eq!(undelete(&server, "fence=2").0, 204);
    let fenced = delete(&server, &format!("fence=1&made_before={}", looked - 1));
    assert_eq!((fenced.0, &fenced.1["code"]), (409, &json!("fenced")));
    assert_eq!(delete(&server, "fence=3&purge=1").0, 204);

    assert_eq!(server.json("PUT", "/v1/disks/d", None).0, 201);
    assert_eq!(write(&server, "a"), 200);
    let made = made_at(&server);
    assert!(made >= looked);
    let writer = token(made + 1);
    let same = format!("purge=1&made_before={made}");
    let seen = format!("{}&made_before={made}", terms(&server, None));
    let refused = [&late, &format!("{late}&purge=1"), &same, &seen];
    let left_alone = |server: &Harness| {
        for query in refused {
            let answer = delete(server, query);
            assert_eq!(
                (answer.0, &answer.1["code"]),
                (409, &json!("changed")),
                "{query}: {}",
                answer.1
            );
        }
    };
    left_alone(&server);
    server.restart();
    left_alone(&server);
    assert!(reads(&server, "a") && opens(&server, &writer));

    assert_eq!(delete(&server, "fence=0").0, 204, "the fence is as it was");
    left_alone(&server);
    assert_eq!(undelete(&server, "fence=0").0, 204);
    assert!(reads(&server, "a"));
    let seconds = delete(&server, &format!("made_before={}", unix_now()));
    assert_eq!(seconds.0, 400, "{}", seconds.1);
    let after = format!("purge=1&made_before={}", made + 1);
    assert_eq!(delete(&server, &after).0, 204);
    assert_eq!(delete(&server, &after).0, 404);
}

/// Whoever deletes what a list shows takes the time from the list: it reaches a disk made right before, and
/// none that is made after, however close.
#[test]
fn the_time_of_a_list_reaches_what_it_lists_and_nothing_since() {
    let server = Harness::start(&[]);
    for _ in 0..20 {
        assert_eq!(server.json("PUT", "/v1/disks/d", None).0, 201);
        let listed = server.json("GET", "/v1/disks", None).1;
        assert_eq!(listed["disks"], json!(["d"]));
        let now = listed["now"].as_u64().unwrap();
        assert!(now.abs_diff(unix_now_ms()) < 10_000, "{listed}");
        let query = format!("purge=1&made_before={}", now + 1);
        assert_eq!(delete(&server, &query).0, 204);

        assert_eq!(server.json("PUT", "/v1/disks/d", None).0, 201);
        let refused = delete(&server, &query);
        assert_eq!((refused.0, &refused.1["code"]), (409, &json!("changed")));
        assert_eq!(delete(&server, "purge=1").0, 204);
    }
}

/// A user deleted the workspace after the one who closes it looked: the disk in the trash can come back, so
/// a purge with terms leaves it there as it is, its fence too. One without terms takes it, as ever.
#[test]
fn a_purge_of_what_was_seen_leaves_the_trash_alone() {
    let server = Harness::start(&[]);
    for by_hand in ["purge=1", "fence=9&purge=1"] {
        assert_eq!(server.json("PUT", "/v1/disks/d", None).0, 201);
        assert_eq!(write(&server, "a"), 200);
        let seen = terms(&server, None);
        let earlier = terms(&server, Some(0));
        assert_eq!(delete(&server, "fence=1").0, 204);
        for query in [seen.clone(), format!("fence=8&{seen}"), earlier] {
            let refused = delete(&server, &query);
            assert!(trashed(&refused), "{query}: {refused:?}");
        }
        let late = delete(&server, &format!("fence=0&{seen}"));
        assert_eq!((late.0, &late.1["code"]), (409, &json!("fenced")));
        assert_eq!(
            undelete(&server, "fence=2").0,
            204,
            "the fence is as it was"
        );
        assert!(reads(&server, "a"));
        assert_eq!(write(&server, "b"), 200);
        let writer = server.connect(&server.token("d", true), "writer");
        writer.unwrap().bye();

        assert_eq!(delete(&server, "fence=3").0, 204);
        let listed = server.json("GET", "/v1/disks", None).1;
        assert_eq!(listed["trash"]["d"]["purging"], Value::Null, "{listed}");
        assert_eq!(delete(&server, by_hand).0, 204, "{by_hand}");
        assert_eq!(server.json("GET", "/v1/disks/d", None).0, 404);
    }
}

/// The delete reaches the store through another server, between the look of the purge and its record (the
/// `pause-fence` hook holds it for 2 s there): the delete wins, and the disk comes back whole.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn a_delete_that_lands_in_a_purge_wins() {
    let s3 = common::s3::FakeS3::start();
    let env = s3.env();
    let mut env: Vec<(&str, &str)> = env.iter().map(|(name, at)| (*name, at.as_str())).collect();
    let second = Harness::start_at("s3://bucket/disks", &[], &env);
    env.push(("FILE_SYSTEM_FAULT", "pause-fence"));
    let first = Harness::start_at("s3://bucket/disks", &[], &env);
    let made = first.json("PUT", "/v1/disks/d", Some(json!({ "ack": "store" })));
    assert_eq!(made.0, 201, "{}", made.1);
    assert_eq!(write(&first, "a"), 200);
    let query = terms(&first, None);
    let refused = std::thread::scope(|scope| {
        let purging = scope.spawn(|| delete(&first, &query));
        std::thread::sleep(Duration::from_secs(1));
        assert_eq!(delete(&second, "fence=1").0, 204);

        purging.join().unwrap()
    });
    assert!(trashed(&refused), "{refused:?}");
    assert_eq!(undelete(&second, "fence=2").0, 204);
    assert!(reads(&second, "a"));
}

/// A write that comes between the check of `if_seq` and the purge waits for how the purge ends, at the
/// file API and at the mounts: gone through, there is no disk to write to; refused, the write goes in. The
/// `pause-delete` hook holds the purge for 2 s after the check.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn no_write_gets_between_the_check_and_the_purge() {
    for refused in [false, true] {
        let server = Harness::start_with_env(&[], &[("FILE_SYSTEM_FAULT", "pause-delete")]);
        assert_eq!(server.json("PUT", "/v1/disks/d", None).0, 201);
        assert_eq!(write(&server, "a"), 200);
        if refused {
            let branch = json!({ "new_disk": "kid" });
            let made = server.json("POST", "/v1/disks/d/branches", Some(branch));
            assert_eq!(made.0, 201);
        }
        let query = terms(&server, None);
        let (purged, wrote, joined) = std::thread::scope(|scope| {
            let purging = scope.spawn(|| delete(&server, &query));
            std::thread::sleep(Duration::from_millis(500));
            let writing = scope.spawn(|| write(&server, "b"));
            let joined = server.connect(&server.token("d", true), "writer").err();

            (purging.join().unwrap(), writing.join().unwrap(), joined)
        });
        assert_eq!(joined, Some(libc::EBUSY));
        match refused {
            true => {
                assert_eq!((purged.0, wrote), (409, 200), "{}", purged.1);
                assert!(reads(&server, "a") && reads(&server, "b"));
                assert!(server.connect(&server.token("d", true), "writer").is_ok());
            }
            false => assert_eq!((purged.0, wrote), (204, 404), "{}", purged.1),
        }
    }
}

/// Two closes of one workspace: the first looked at the disk, the second purged it, and a new message made
/// it again and brought it to the same seq. The first purge may not take the new disk away, nor may the
/// second when it arrives once more.
#[test]
fn a_purge_never_takes_a_disk_that_was_made_again() {
    let server = Harness::start(&[]);
    let make = || {
        assert_eq!(server.json("PUT", "/v1/disks/d", None).0, 201);
        assert_eq!(write(&server, "a"), 200);

        (head_seq(&server), terms(&server, None))
    };
    let (seen, first) = make();
    let second = format!("fence=2&{first}");
    assert_eq!(delete(&server, &second).0, 204);
    let (now, _) = make();
    assert_eq!(now, seen, "the story needs the same seq");
    for late in [&first, &second] {
        let refused = delete(&server, late);
        assert!(changed(&refused, now), "{refused:?}");
        assert!(reads(&server, "a"));
    }
    assert_eq!(delete(&server, "fence=1").0, 204, "the fence is as it was");
}

/// Once files are going, the purge sent again finishes it at once, with the same terms, others or none.
/// Until then every call says that the disk is being purged, and the listing that it cannot come back.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn a_purge_that_began_is_finished_by_the_next_one() {
    for again in [
        None,
        Some("purge=1&if_seq=99999&if_identity=x"),
        Some(NO_DISK),
        Some("purge=1&made_before=1000000000000"),
        Some("purge=1"),
    ] {
        let mut server = Harness::start(&["--trash-days", "30"]);
        assert_eq!(server.json("PUT", "/v1/disks/d", None).0, 201);
        assert_eq!(write(&server, "a"), 200);
        server.wait_uploaded("d");
        let query = terms(&server, None);
        server.restart_with_env(&[("FILE_SYSTEM_FAULT", "crash-mid-purge")]);
        cut_off(&mut server, "DELETE", &format!("/v1/disks/d?{query}"));
        server.restart_with_env(&[]);

        let listed = server.json("GET", "/v1/disks", None).1;
        let left = &listed["trash"]["d"];
        assert_eq!(left["purging"], true, "{listed}");
        assert!(left["deleted_at"].is_u64(), "{listed}");
        let asks = [
            ("GET", "/v1/disks/d", 404),
            ("GET", "/v1/disks/d/file?path=/a", 404),
            ("PUT", "/v1/disks/d/file?path=/b", 404),
            ("DELETE", "/v1/disks/d", 404),
            ("POST", "/v1/disks/d/undelete", 404),
            ("PUT", "/v1/disks/d", 503),
        ];
        for (method, path, status) in asks {
            let (got, answer) = server.json(method, path, None);
            assert_eq!(
                (got, &answer["code"]),
                (status, &json!("purging")),
                "{method} {path}: {answer}"
            );
        }
        let joins = server.connect(&server.token("d", false), "m").err();
        assert_eq!(joins, Some(DISK_TRASHED));

        let asked = Instant::now();
        assert_eq!(delete(&server, again.unwrap_or(&query)).0, 204);
        assert!(asked.elapsed() < Duration::from_secs(5));
        let gone = server.json("GET", "/v1/disks/d", None);
        assert_eq!((gone.0, &gone.1["code"]), (404, &Value::Null));
        assert_eq!(server.json("PUT", "/v1/disks/d", None).0, 201);
    }
}

/// The caller hangs up in the middle of a purge: it goes on to its end, and the disk is not left closed to
/// writers.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn a_purge_ends_without_its_caller() {
    let server = Harness::start_with_env(&[], &[("FILE_SYSTEM_FAULT", "pause-delete")]);
    assert_eq!(server.json("PUT", "/v1/disks/d", None).0, 201);
    let path = format!("/v1/disks/d?{}", terms(&server, None));
    server.ask_and_hang_up("DELETE", &path, &json!({}));
    let started = Instant::now();
    while server.json("GET", "/v1/disks/d", None).0 != 404 {
        assert!(started.elapsed() < Duration::from_secs(10), "it stopped");
        std::thread::sleep(Duration::from_millis(100));
    }
}

/// Another server took the disk over and answered a write that this one knows nothing of: before the purge
/// came, or while it was written down (the `pause-fence` hook holds it for 2 s there). The purge is refused.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn a_server_that_lost_the_disk_purges_nothing() {
    for during in [false, true] {
        let s3 = common::s3::FakeS3::start();
        let env = s3.env();
        let mut env: Vec<(&str, &str)> =
            env.iter().map(|(name, at)| (*name, at.as_str())).collect();
        let second = Harness::start_at("s3://bucket/disks", &[], &env);
        env.push(("FILE_SYSTEM_FAULT", "pause-fence"));
        let first = Harness::start_at("s3://bucket/disks", &[], &env);
        let made = first.json("PUT", "/v1/disks/d", Some(json!({ "ack": "store" })));
        assert_eq!(made.0, 201, "{}", made.1);
        assert_eq!(write(&first, "a"), 200);
        let query = terms(&first, None);
        let purge = || delete(&first, &query);
        let answer = match during {
            false => {
                assert_eq!(write(&second, "b"), 200);
                purge()
            }
            true => std::thread::scope(|scope| {
                let purging = scope.spawn(purge);
                std::thread::sleep(Duration::from_secs(1));
                assert_eq!(write(&second, "b"), 200);
                purging.join().unwrap()
            }),
        };
        assert_eq!(answer.0, 503, "{during}: {}", answer.1);
        assert!(reads(&second, "a") && reads(&second, "b"), "{during}");
        drop(first);
        let third = Harness::start_at("s3://bucket/disks", &[], &env[..env.len() - 1]);
        assert!(reads(&third, "a") && reads(&third, "b"), "{during}");
    }
}

/// The store wrote down that a purge began and its answer got lost: the purge goes on, as what stands says
/// so. The other way round nothing began, and the disk takes writes again.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn a_purge_whose_record_is_unclear_looks_at_what_stands() {
    let env = [("FILE_SYSTEM_FAULT", "standing-unclear")];
    let server = Harness::start_with_env(&[], &env);
    assert_eq!(server.json("PUT", "/v1/disks/d", None).0, 201);
    assert_eq!(write(&server, "a"), 200);
    let query = terms(&server, None);
    assert_eq!(delete(&server, &query).0, 204);
    assert_eq!(server.json("GET", "/v1/disks/d", None).0, 404);

    let server = Harness::start_with_env(&[], &[("FILE_SYSTEM_FAULT", "standing-refused")]);
    assert_eq!(server.json("PUT", "/v1/disks/d", None).0, 201);
    let query = terms(&server, None);
    assert_eq!(delete(&server, &query).0, 500);
    assert_eq!(write(&server, "a"), 200);
    assert!(reads(&server, "a"));
}
