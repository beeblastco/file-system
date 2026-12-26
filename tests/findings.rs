//! One test per finding of the Lean model (`formal/FINDINGS.md`): each acts out the scenario
//! that broke and checks that it no longer does. F1's test is `evidence_resend_after_restart_fsync`
//! in `formal_replay.rs`: it needs strace.

mod common;

use common::{Harness, create, write};
use file_system::proto::{
    Greeting, Kind, Lease, Op, ROOT_INO, Request, Response, read_frame, write_frame,
};
use serde_json::json;
use std::time::{Duration, Instant};

const FAST_PLAIN: [&str; 4] = ["--plain-quiet-secs", "1", "--plain-relist-secs", "2"];

/// Says `Hello` as a mount that comes back holding `delegated`. Returns the lease it gets.
fn hello_resuming(
    server: &Harness,
    token: &str,
    client_id: &str,
    resume_at: u64,
    delegated: Vec<u64>,
) -> Lease {
    let mut stream = server.raw();
    let hello = Request::Hello {
        token: token.to_string(),
        client_id: client_id.to_string(),
        identity: None,
        resume_at: Some(resume_at),
        delegated: delegated,
        mode: file_system::proto::WriteMode::Auto,
        rules: Vec::new(),
        run: 0,
    };
    write_frame(&mut stream, &Greeting::new(&hello)).unwrap();
    match read_frame(&mut stream).unwrap() {
        Response::Welcome { lease, .. } => lease,
        other => panic!("unexpected answer {other:?}"),
    }
}

fn rename(parent: u64, name: &str, new_parent: u64, new_name: &str) -> Op {
    Op::Rename {
        parent: parent,
        name: name.as_bytes().to_vec(),
        new_parent: new_parent,
        new_name: new_name.as_bytes().to_vec(),
    }
}

fn version_of(server: &Harness, disk: &str, path: &str) -> String {
    let url = format!(
        "http://{}/v1/disks/{disk}/file?path={path}",
        server.admin_address()
    );
    let response = ureq::get(&url)
        .set("Authorization", &format!("Bearer {}", common::ADMIN_SECRET))
        .call()
        .unwrap();

    response
        .header("x-file-system-version")
        .unwrap()
        .to_string()
}

/// Two mounts share `disk`: the first had the whole lease and shares it when the second joins.
fn two_writers(server: &Harness, token: &str) -> (common::Client, common::Client) {
    let mut first = server.connect(token, "a").unwrap();
    let second = std::thread::scope(|scope| {
        let joining = scope.spawn(|| server.connect(token, "b").unwrap());
        while !first.pull(first.head_seq, false).1 {
            std::thread::sleep(Duration::from_millis(20));
        }
        first.pull(first.head_seq, true);

        joining.join().unwrap()
    });

    (first, second)
}

/// F2: a version names the file. One mount commit makes `/d/f` and `/e/f`, so they share a
/// ctime; after `/d` and `/e` swap names, the version read from the old `/d/f` no longer
/// matches what `/d/f` names, and the write is refused.
#[test]
fn f2_if_version_names_the_file() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/aba", None).0, 201);
    let mut mount = server.connect(&server.token("aba", true), "m").unwrap();
    mount.numbers();
    mount.commit(
        vec![
            create(ROOT_INO, "d", 2, Kind::Dir),
            create(ROOT_INO, "e", 3, Kind::Dir),
            create(2, "f", 4, Kind::File),
            create(3, "f", 5, Kind::File),
            write(4, 0, b"AAA"),
            write(5, 0, b"BBB"),
        ],
        true,
    );
    mount.bye();
    let read_d = version_of(&server, "aba", "/d/f");
    let read_e = version_of(&server, "aba", "/e/f");
    assert_ne!(
        read_d, read_e,
        "two files made by one commit still have two versions"
    );
    for (from, to) in [("/d", "/x"), ("/e", "/d")] {
        let moved = server.json(
            "POST",
            "/v1/disks/aba/rename",
            Some(json!({ "from": from, "to": to })),
        );
        assert_eq!(moved.0, 200);
    }
    let path = format!("/v1/disks/aba/file?path=/d/f&if_version={read_d}");
    let (status, answer) = server.http("PUT", &path, Some(b"CCC"), &[]);
    assert_eq!(status, 412, "{}", String::from_utf8_lossy(&answer));
    let now = version_of(&server, "aba", "/d/f");
    let answer: serde_json::Value = serde_json::from_slice(&answer).unwrap();
    assert_eq!(answer, json!({ "error": "changed", "version": now }));
    let put = server.http(
        "PUT",
        &format!("/v1/disks/aba/file?path=/d/f&if_version={now}"),
        Some(b"CCC"),
        &[],
    );
    let put: serde_json::Value = serde_json::from_slice(&put.1).unwrap();
    assert_eq!(
        put["version"].as_str(),
        Some(version_of(&server, "aba", "/d/f").as_str())
    );
    assert_eq!(
        server
            .http("GET", "/v1/disks/aba/file?path=/x/f", None, &[])
            .1,
        b"AAA"
    );
    assert_eq!(
        server
            .http("GET", "/v1/disks/aba/file?path=/d/f", None, &[])
            .1,
        b"CCC"
    );
}

/// F3: a commit with a create elsewhere first and one inside an excluded prefix is refused as
/// a whole; before, the first create without an inode number ended the check.
#[test]
fn f3_exclude_check_sees_every_op() {
    let bucket = tempfile::tempdir().unwrap();
    let url = format!("file://{}", bucket.path().join("p").display());
    let server = Harness::start(&FAST_PLAIN);
    let plain = json!({ "plain": { "store": url, "exclude": ["agent/"] } });
    assert_eq!(server.json("PUT", "/v1/disks/base", Some(plain)).0, 201);
    let mut mount = server.connect(&server.token("base", true), "m").unwrap();
    let point = mount.commit_create(ROOT_INO, "agent", Kind::Dir);
    let both = vec![
        create(ROOT_INO, "x", 0, Kind::File),
        create(point, "evil", 0, Kind::File),
    ];
    assert_eq!(mount.commit_error(both), libc::EACCES);
    mount.bye();
    for path in ["/x", "/agent/evil"] {
        let status = server
            .http(
                "GET",
                &format!("/v1/disks/base/file?path={path}"),
                None,
                &[],
            )
            .0;
        assert_eq!(status, 404, "{path}");
    }
}

/// F4: `set_exclude` waits for the mirror round in flight. The `pause-upload` hook holds the
/// round's upload of `agent/x` for 6 s; the exclude lands meanwhile, then the agent disk's own
/// object is written. Before, the paused upload overwrote it with the base disk's copy.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn f4_set_exclude_waits_for_the_round_in_flight() {
    let bucket = tempfile::tempdir().unwrap();
    let root = bucket.path().join("p");
    let url = format!("file://{}", root.display());
    let server = Harness::start_with_env(&FAST_PLAIN, &[("FILE_SYSTEM_FAULT", "pause-upload")]);
    let open = json!({ "plain": { "store": url, "exclude": [] } });
    assert_eq!(server.json("PUT", "/v1/disks/base", Some(open)).0, 201);
    let put = server.http(
        "PUT",
        "/v1/disks/base/file?path=/agent/x",
        Some(b"base copy"),
        &[],
    );
    assert_eq!(put.0, 200);
    std::thread::sleep(Duration::from_millis(3500));
    let asked = Instant::now();
    let closed = json!({ "plain": { "store": url, "exclude": ["agent/"] } });
    // A 503 says to try again: the round took longer than the call waits.
    while server.json("PUT", "/v1/disks/base", Some(closed.clone())).0 != 200 {
        assert!(asked.elapsed() < Duration::from_secs(30));
        std::thread::sleep(Duration::from_millis(100));
    }
    let waited = asked.elapsed();
    std::fs::create_dir_all(root.join("agent")).unwrap();
    std::fs::write(root.join("agent/x"), b"agent disk").unwrap();
    std::thread::sleep(Duration::from_secs(5));
    let held = std::fs::read(root.join("agent/x")).unwrap();
    assert_eq!(held, b"agent disk", "the exclude call took {waited:?}");
}

/// F5: after a restart the commit clock starts from the latest record, not the latest ctime.
/// The `clock-behind` hook makes the first clock reading after the restart 0.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn f5_clock_restarts_after_the_latest_record() {
    let mut server = Harness::start(&["--upload-delay-ms", "60000"]);
    assert_eq!(server.json("PUT", "/v1/disks/clk", None).0, 201);
    assert_eq!(
        server
            .http("PUT", "/v1/disks/clk/file?path=/a", Some(b"a"), &[])
            .0,
        200
    );
    let snapshot = server.json(
        "POST",
        "/v1/disks/clk/snapshots",
        Some(json!({ "name": "s" })),
    );
    assert_eq!(snapshot.0, 201);
    let listed = server.json("GET", "/v1/disks/clk/snapshots", None).1;
    let created = listed["snapshots"][0]["created"]
        .as_str()
        .unwrap()
        .to_string();
    let created = chrono::DateTime::parse_from_rfc3339(&created).unwrap();
    let created = created.timestamp_nanos_opt().unwrap();
    server.kill();
    server.restart_with_env(&[("FILE_SYSTEM_FAULT", "clock-behind")]);
    let put = server.json("PUT", "/v1/disks/clk/file?path=/b", None);
    assert_eq!(put.0, 200);
    let version = put.1["version"].as_str().unwrap().to_string();
    let ctime: i64 = version.rsplit('-').next().unwrap().parse().unwrap();
    assert!(
        ctime > created,
        "record after the restart at {ctime}, snapshot at {created}"
    );
}

/// F6: a writer that comes back claiming a delegation another writer has since moved into its
/// own is not given it back, even when its own commit was the latest change.
#[test]
fn f6_resume_cannot_nest_delegations() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/nest", None).0, 201);
    let token = server.token("nest", true);
    let (mut a, mut b) = two_writers(&server, &token);
    let da = a.commit_create(ROOT_INO, "da", Kind::Dir);
    let db = b.commit_create(ROOT_INO, "db", Kind::Dir);
    let delegations = || server.json("GET", "/v1/disks/nest", None).1["delegations"].as_u64();
    assert_eq!(delegations(), Some(2));
    let seen = a.pull(a.head_seq, false);
    assert!(seen.2.is_some());
    let resume_at = a.head_seq;
    drop(a);
    std::thread::sleep(lease_grace());
    b.commit(vec![rename(ROOT_INO, "da", db, "da")], false);
    assert_eq!(delegations(), Some(1));
    let mut again = server.connect(&token, "a").unwrap();
    again.commit_create(ROOT_INO, "mine", Kind::File);
    again.bye();
    let lease = hello_resuming(&server, &token, "a", resume_at, vec![da]);
    assert_eq!(lease, Lease::ReadOnly);
    assert_eq!(delegations(), Some(1));
}

/// F7: a restore with `save_as` is one record. When it cannot be written, neither the restore
/// nor the snapshot happened, and asking again works.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn f7_restore_with_save_as_is_all_or_nothing() {
    let server = Harness::start_with_env(&[], &[("FILE_SYSTEM_FAULT", "restore-append")]);
    assert_eq!(server.json("PUT", "/v1/disks/rs", None).0, 201);
    assert_eq!(
        server
            .http("PUT", "/v1/disks/rs/file?path=/a", Some(b"one"), &[])
            .0,
        200
    );
    let snapshot = server.json(
        "POST",
        "/v1/disks/rs/snapshots",
        Some(json!({ "name": "s" })),
    );
    assert_eq!(snapshot.0, 201);
    assert_eq!(
        server
            .http("PUT", "/v1/disks/rs/file?path=/a", Some(b"two"), &[])
            .0,
        200
    );
    let restore = |server: &Harness| {
        server
            .json(
                "POST",
                "/v1/disks/rs/snapshots/s/restore?save_as=keep",
                None,
            )
            .0
    };
    assert_eq!(restore(&server), 500);
    let names = |server: &Harness| {
        server.json("GET", "/v1/disks/rs/snapshots", None).1["snapshots"].to_string()
    };
    assert!(!names(&server).contains("keep"), "{}", names(&server));
    assert_eq!(
        server.http("GET", "/v1/disks/rs/file?path=/a", None, &[]).1,
        b"two"
    );
    assert_eq!(restore(&server), 200);
    assert!(names(&server).contains("keep"));
    assert_eq!(
        server.http("GET", "/v1/disks/rs/file?path=/a", None, &[]).1,
        b"one"
    );
    let back = server.json("POST", "/v1/disks/rs/snapshots/keep/restore", None);
    assert_eq!(back.0, 200);
    assert_eq!(
        server.http("GET", "/v1/disks/rs/file?path=/a", None, &[]).1,
        b"two"
    );
}

/// N1: a mount may pick only inode numbers that were set aside for it, and never one so
/// large that the server runs out.
#[test]
fn n1_client_inode_numbers_are_checked() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/ino", None).0, 201);
    let mut mount = server.connect(&server.token("ino", true), "m").unwrap();
    for ino in [u64::MAX, 1 << 62] {
        assert_eq!(
            mount.commit_error(vec![create(ROOT_INO, "big", ino, Kind::File)]),
            libc::EINVAL
        );
    }
    let (first, end) = mount.numbers();
    mount.commit(vec![create(ROOT_INO, "fresh", first, Kind::File)], false);
    assert_eq!(
        mount.commit_error(vec![create(ROOT_INO, "past", end, Kind::File)]),
        libc::EINVAL
    );
    mount.commit(vec![create(ROOT_INO, "next", first + 1, Kind::File)], false);
    let status = server.json("GET", "/v1/disks/ino", None).1;
    assert_eq!(status["next_ino"].as_u64(), Some(end));
    mount.bye();
    let put = server.http("PUT", "/v1/disks/ino/file?path=/api", Some(b"x"), &[]);
    assert_eq!(put.0, 200);
}

/// N2: a recalled holder that stays alive but neither ships nor shares loses the whole lease
/// `GRACE` after the recall, and what it commits after is refused. One that keeps shipping
/// keeps the lease until it shares, and loses nothing.
#[test]
fn n2_recalled_holder_has_a_deadline() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/dl", None).0, 201);
    let token = server.token("dl", true);
    let mut holder = server.connect(&token, "holder").unwrap();
    assert_eq!(holder.lease, Lease::Whole);
    let asked = Instant::now();
    let newcomer = std::thread::scope(|scope| {
        let joining = scope.spawn(|| server.connect(&token, "newcomer").unwrap());
        while !joining.is_finished() {
            holder.pull(holder.head_seq, false);
            std::thread::sleep(Duration::from_millis(200));
        }

        joining.join().unwrap()
    });
    let waited = asked.elapsed();
    assert!(waited < Duration::from_secs(8), "{waited:?}");
    assert_eq!(newcomer.lease, Lease::Whole);
    assert_eq!(
        holder.commit_error(vec![create(ROOT_INO, "late", 0, Kind::File)]),
        libc::ESTALE
    );
    assert_eq!(holder.pull(holder.head_seq, false).0, Lease::ReadOnly);
    newcomer.bye();

    let mut shipper = server.connect(&token, "shipper").unwrap();
    assert_eq!(shipper.lease, Lease::Whole);
    let file = shipper.commit_create(ROOT_INO, "shipped", Kind::File);
    let joined = std::thread::scope(|scope| {
        let joining = scope.spawn(|| server.connect(&token, "late").unwrap());
        while !shipper.pull(shipper.head_seq, false).1 {
            std::thread::sleep(Duration::from_millis(20));
        }
        for part in 0..10u64 {
            shipper.commit(vec![write(file, part, b"x")], false);
            std::thread::sleep(Duration::from_secs(1));
        }
        assert_eq!(shipper.pull(shipper.head_seq, true).0, Lease::Shared);

        joining.join().unwrap()
    });
    assert_eq!(joined.lease, Lease::Shared);
    let read = server.http("GET", "/v1/disks/dl/file?path=/shipped", None, &[]);
    assert_eq!(read, (200, b"xxxxxxxxxx".to_vec()));
}

/// N3: commit ids are remembered for every client, so a writer that comes back after 65 others
/// committed is told its last commit and its resend is not applied again.
#[test]
fn n3_resend_after_many_writers_is_spotted() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/many", None).0, 201);
    let token = server.token("many", true);
    let mut first = server.connect(&token, "first").unwrap();
    let made = vec![create(ROOT_INO, "once", 0, Kind::File)];
    first.commit_as(1, made.clone(), false);
    first.bye();
    for writer in 0..65 {
        let mut other = server.connect(&token, &format!("other-{writer}")).unwrap();
        other.commit(
            vec![create(ROOT_INO, &format!("f{writer}"), 0, Kind::File)],
            false,
        );
        other.bye();
    }
    let mut back = server.connect(&token, "first").unwrap();
    assert_eq!(back.last_commit, 1);
    let before = server.json("GET", "/v1/disks/many", None).1["head_seq"].as_u64();
    back.commit_as(1, made, false);
    let after = server.json("GET", "/v1/disks/many", None).1["head_seq"].as_u64();
    assert_eq!(before, after, "the resend was applied again");
    back.bye();
}

/// N7: a notification connection with a read-only token is known as `ro:<client id>`, so it
/// never hears that the server waits for the writer of that client id.
#[test]
fn n7_read_only_watch_hears_nothing_of_a_writer() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/ro", None).0, 201);
    let token = server.token("ro", true);
    let reader = server.token("ro", false);
    let mut holder = server.connect(&token, "w").unwrap();
    let mut spy = server.raw();
    spy.set_read_timeout(Some(Duration::from_millis(200)))
        .unwrap();
    let watch = Request::Watch {
        token: reader,
        client_id: "w".to_string(),
    };
    write_frame(&mut spy, &Greeting::new(&watch)).unwrap();
    let mut writer_side = server.watch(&token, "w");
    let mut spy_heard_wanted = false;
    std::thread::scope(|scope| {
        let joining = scope.spawn(|| server.connect(&token, "other").unwrap());
        writer_side.until(true);
        let until = Instant::now() + Duration::from_secs(1);
        while Instant::now() < until {
            if let Ok(Response::Notify { wanted: true, .. }) = read_frame::<Response>(&mut spy) {
                spy_heard_wanted = true;
            }
        }
        holder.pull(holder.head_seq, true);
        joining.join().unwrap();
    });
    assert!(!spy_heard_wanted);
}

/// The lease grace plus a margin.
fn lease_grace() -> Duration {
    Duration::from_secs(6)
}
