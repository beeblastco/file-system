//! End-to-end tests of `file-system serve`: the real binary, the real protocol over TCP, the admin
//! API. Set `FILE_SYSTEM_TEST_STORE=s3://bucket/prefix` to run them against a real object store.

mod common;

use common::s3::FakeS3;
use common::{ADMIN_SECRET, Client, Harness, TOKEN_SECRET, create, find, write};
use file_system::proto::{
    Audience, Claims, DISK_GONE, Greeting, Kind, Lease, MAX_FRAME_BYTES, Op, PROTOCOL,
    REVOKED_FOR_GOOD, ROOT_INO, Request, Response, Was, mint_token, read_claims, read_frame,
    read_frame_and, unix_now, unix_now_ms, write_frame,
};
use serde_json::{Value, json};
use std::collections::HashMap;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

/// What the file API lists for `name` in `dir`: inode, kind, mode, uid, gid.
fn listed(server: &Harness, disk: &str, dir: &str, name: &str) -> (u64, String, u64, u64, u64) {
    let (status, listing) = server.json("GET", &format!("/v1/disks/{disk}/files?path={dir}"), None);
    assert_eq!(status, 200, "{dir}");
    let entry = listing["files"]
        .as_array()
        .unwrap()
        .iter()
        .find(|entry| entry["name"] == name)
        .unwrap_or_else(|| panic!("{dir} has no {name}: {listing}"));

    (
        entry["ino"].as_u64().unwrap(),
        entry["kind"].as_str().unwrap().to_string(),
        entry["mode"].as_u64().unwrap(),
        entry["uid"].as_u64().unwrap(),
        entry["gid"].as_u64().unwrap(),
    )
}

/// An admin call that also returns the `x-file-system-version` header.
fn versioned(server: &Harness, method: &str, path: &str) -> (u16, Option<String>) {
    let url = format!("http://{}{path}", server.admin_address());
    let request =
        ureq::request(method, &url).set("Authorization", &format!("Bearer {ADMIN_SECRET}"));
    let response = match request.call() {
        Ok(response) => response,
        Err(ureq::Error::Status(_, response)) => response,
        Err(error) => panic!("{method} {path}: {error}"),
    };

    (
        response.status(),
        response.header("x-file-system-version").map(str::to_string),
    )
}

/// The headers of a signed request.
type Headers = Vec<(String, String)>;

fn paths(diff: &serde_json::Value) -> Vec<(String, String)> {
    let changes = diff["changes"].as_array().unwrap();

    changes
        .iter()
        .map(|change| {
            (
                change["path"].as_str().unwrap().to_string(),
                change["change"].as_str().unwrap().to_string(),
            )
        })
        .collect()
}

/// A token for `disk` issued at `iat_ms`, valid for ten minutes.
fn token_for(disk: &str, aud: Audience, iat_ms: u64, write: bool) -> String {
    mint_token(
        TOKEN_SECRET.as_bytes(),
        &Claims {
            aud: aud,
            disk: disk.to_string(),
            exp: unix_now() + 600,
            iat_ms: iat_ms,
            write: write,
            sub: None,
            root: None,
            once: false,
            anywhere: false,
        },
    )
}

#[test]
fn core_path() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/main", None).0, 201);
    assert_eq!(server.json("PUT", "/v1/disks/main", None).0, 200);

    // Tree changes and reads through the wire protocol.
    let mut client = server
        .connect(&server.token("main", true), "mount-a")
        .unwrap();
    assert_eq!(
        (client.lease, client.next_ino, client.head_seq),
        (Lease::Whole, 2, 0)
    );
    let hello = b"hello world, this is the first version".to_vec();
    client.numbers();
    client.commit(
        vec![
            create(ROOT_INO, "docs", 2, Kind::Dir),
            create(2, "draft", 3, Kind::File),
            write(3, 0, &hello),
            create(ROOT_INO, "scratch", 4, Kind::File),
            write(4, 0, b"temporary"),
        ],
        true,
    );
    let seq = client.commit(
        vec![
            Op::Rename {
                parent: 2,
                name: b"draft".to_vec(),
                new_parent: 2,
                new_name: b"readme".to_vec(),
            },
            Op::Link {
                parent: ROOT_INO,
                name: b"readme-link".to_vec(),
                ino: 3,
            },
            create(ROOT_INO, "shortcut", 5, Kind::Symlink),
            Op::Unlink {
                parent: ROOT_INO,
                name: b"scratch".to_vec(),
            },
            write(3, 6, b"WORLD"),
            Op::SetAttr {
                ino: 3,
                mode: Some(0o600),
                uid: None,
                gid: None,
                size: Some(20),
                atime_ns: None,
                mtime_ns: Some(77),
            },
            write(3, 30, b"tail"),
        ],
        false,
    );
    assert_eq!(seq, 3);
    let nodes = client.tree();
    assert_eq!(nodes.len(), 4);
    let root = find(&nodes, ROOT_INO).unwrap();
    let names: Vec<&[u8]> = root
        .entries
        .as_ref()
        .unwrap()
        .iter()
        .map(|(name, _)| name.as_slice())
        .collect();
    assert_eq!(names, vec![&b"docs"[..], b"readme-link", b"shortcut"]);
    assert_eq!(root.attr.nlink, 3);
    assert_eq!(
        find(&nodes, 2).unwrap().entries,
        Some(vec![(b"readme".to_vec(), 3)])
    );
    let file = &find(&nodes, 3).unwrap().attr;
    assert_eq!(
        (file.size, file.nlink, file.mode, file.uid),
        (34, 2, 0o600, 1000)
    );
    assert_eq!(
        find(&nodes, 5).unwrap().target.as_deref(),
        Some(&b"docs/readme"[..])
    );
    assert!(find(&nodes, 4).is_none());
    let mut expected = b"hello WORLD, this is".to_vec();
    expected.extend([0u8; 10]);
    expected.extend(b"tail");
    assert_eq!(client.read(3, 0, 1000), expected);
    assert_eq!(client.read(3, 6, 5), b"WORLD");
    assert_eq!(client.read(3, 28, 100), b"\0\0tail");
    assert_eq!(client.read(3, 500, 10), b"");

    // Read-only tokens read and cannot commit.
    let mut reader = server
        .connect(&server.token("main", false), "viewer")
        .unwrap();
    assert_eq!(reader.lease, Lease::ReadOnly);
    assert_eq!(reader.read(3, 0, 5), b"hello");
    assert_eq!(reader.commit_error(vec![write(3, 0, b"nope")]), libc::EROFS);

    // Tokens: wrong secret, expired, tampered, unknown disk.
    let expired = mint_token(
        TOKEN_SECRET.as_bytes(),
        &Claims {
            aud: Audience::Mount,
            disk: "main".to_string(),
            exp: 1,
            iat_ms: unix_now_ms(),
            write: true,
            sub: None,
            root: None,
            once: false,
            anywhere: false,
        },
    );
    let forged = mint_token(
        b"some-other-secret-value",
        &Claims {
            aud: Audience::Mount,
            disk: "main".to_string(),
            exp: u64::MAX,
            iat_ms: unix_now_ms(),
            write: true,
            sub: None,
            root: None,
            once: false,
            anywhere: false,
        },
    );
    let tampered = server.token("main", false).replacen("v2.", "v2.A", 1);
    for bad in [
        expired.as_str(),
        forged.as_str(),
        tampered.as_str(),
        "",
        "v1.x.y",
    ] {
        assert_eq!(
            server.connect(bad, "mount-c").err(),
            Some(libc::EACCES),
            "{bad}"
        );
    }
    assert_eq!(
        server.connect(&server.token("nope", true), "mount-c").err(),
        Some(DISK_GONE)
    );

    // The file API reads the latest commit and refuses writes while the lease is held.
    assert_eq!(
        server.http("GET", "/v1/disks/main/file?path=/docs/readme", None, &[]),
        (200, expected.clone())
    );
    assert_eq!(
        server.http(
            "GET",
            "/v1/disks/main/file?path=/readme-link",
            None,
            &[("Range", "bytes=6-10")]
        ),
        (206, b"WORLD".to_vec())
    );
    assert_eq!(
        server.http(
            "GET",
            "/v1/disks/main/file?path=/docs/readme",
            None,
            &[("Range", "bytes=-4")]
        ),
        (206, b"tail".to_vec())
    );
    assert_eq!(
        server
            .http(
                "GET",
                "/v1/disks/main/file?path=/docs/readme",
                None,
                &[("Range", "bytes=99-")]
            )
            .0,
        416
    );
    assert_eq!(
        server
            .json("POST", "/v1/disks/main/snapshots/none/restore", None)
            .0,
        404
    );

    // Snapshot, more writes, diff. The snapshot waits for the writer to flush.
    let (status, snapshot) = std::thread::scope(|scope| {
        let body = Some(serde_json::json!({ "name": "v1" }));
        let taking = scope.spawn(|| server.json("POST", "/v1/disks/main/snapshots", body));
        client.answer_flush();

        taking.join().unwrap()
    });
    assert_eq!((status, snapshot["seq"].as_u64()), (201, Some(4)));
    assert_eq!(
        server
            .json(
                "POST",
                "/v1/disks/main/snapshots",
                Some(serde_json::json!({ "name": "v1" }))
            )
            .0,
        409
    );
    assert_eq!(
        server
            .json(
                "POST",
                "/v1/disks/main/snapshots",
                Some(serde_json::json!({ "name": "../v2" }))
            )
            .0,
        400
    );
    client.commit(
        vec![
            write(3, 0, b"HELLO"),
            create(2, "new", 6, Kind::File),
            write(6, 0, b"added after the snapshot"),
            Op::Unlink {
                parent: ROOT_INO,
                name: b"shortcut".to_vec(),
            },
        ],
        true,
    );
    assert_eq!(client.read(3, 0, 5), b"HELLO");
    let (status, diff) = server.json("GET", "/v1/disks/main/diff?from=v1&to=head", None);
    assert_eq!(status, 200);
    let wanted = [
        ("/docs/new", "added"),
        ("/docs/readme", "changed"),
        ("/readme-link", "changed"),
        ("/shortcut", "removed"),
    ];
    assert_eq!(
        paths(&diff),
        wanted.map(|(path, change)| (path.to_string(), change.to_string()))
    );
    assert_eq!(
        paths(
            &server
                .json("GET", "/v1/disks/main/diff?from=v1&to=v1", None)
                .1
        ),
        vec![]
    );
    let (_, listed) = server.json("GET", "/v1/disks/main/snapshots", None);
    assert_eq!(listed["snapshots"][0]["name"], "v1");

    // Restore goes ahead once the holder of the whole lease shares it. A commit the writer
    // made before it took the restore in is refused, and its next pull says reload.
    assert_eq!(client.pull(4, true).0, Lease::Shared);
    let (status, restored) = server.json("POST", "/v1/disks/main/snapshots/v1/restore", None);
    assert_eq!((status, restored["seq"].as_u64()), (200, Some(6)));
    assert_eq!(
        client.commit_error(vec![write(3, 0, b"late")]),
        libc::ESTALE
    );
    assert_eq!(client.pull(4, false).2, None);
    client.bye();
    assert_eq!(
        server.http("GET", "/v1/disks/main/file?path=/docs/readme", None, &[]),
        (200, expected.clone())
    );
    assert_eq!(
        server
            .http("GET", "/v1/disks/main/file?path=/docs/new", None, &[])
            .0,
        404
    );
    assert_eq!(reader.read(3, 0, 5), b"hello");
    assert_eq!(reader.tree().len(), 4);
    let again = server
        .connect(&server.token("main", true), "mount-b")
        .unwrap();
    assert_eq!(again.head_seq, 6);
    again.bye();

    // A branch starts as the parent and diverges without changing it.
    let (status, branch) = server.json(
        "POST",
        "/v1/disks/main/branches",
        Some(serde_json::json!({ "new_disk": "fork" })),
    );
    assert_eq!((status, branch["head_seq"].as_u64()), (201, Some(6)));
    assert_eq!(
        server
            .json(
                "POST",
                "/v1/disks/main/branches",
                Some(serde_json::json!({ "new_disk": "fork" }))
            )
            .0,
        409
    );
    assert_eq!(
        server.http("GET", "/v1/disks/fork/file?path=/docs/readme", None, &[]),
        (200, expected.clone())
    );
    let mut fork = server
        .connect(&server.token("fork", true), "mount-f")
        .unwrap();
    fork.commit(
        vec![
            write(3, 0, b"FORK!"),
            create(ROOT_INO, "only-in-fork", 0, Kind::File),
        ],
        true,
    );
    assert_eq!(fork.read(3, 0, 11), b"FORK! WORLD");
    fork.bye();
    assert_eq!(
        server.http("GET", "/v1/disks/main/file?path=/docs/readme", None, &[]),
        (200, expected.clone())
    );
    assert_eq!(
        server
            .http("GET", "/v1/disks/main/file?path=/only-in-fork", None, &[])
            .0,
        404
    );
    let (status, old_branch) = server.json(
        "POST",
        "/v1/disks/main/branches",
        Some(serde_json::json!({ "new_disk": "fork-v1", "from_snapshot": "v1" })),
    );
    assert_eq!((status, old_branch["head_seq"].as_u64()), (201, Some(4)));
    assert_eq!(
        server.http("GET", "/v1/disks/fork-v1/file?path=/docs/readme", None, &[]),
        (200, expected.clone())
    );
    assert_eq!(server.json("DELETE", "/v1/disks/main?purge=1", None).0, 409);

    // File API round trip: write with parents, list, overwrite, range, delete.
    let body = vec![7u8; 300_000];
    assert_eq!(
        server
            .http(
                "PUT",
                "/v1/disks/main/file?path=/a/b/c.bin&uid=1000&gid=1000&mode=384",
                Some(&body),
                &[]
            )
            .0,
        200
    );
    assert_eq!(
        server.http("GET", "/v1/disks/main/file?path=/a/b/c.bin", None, &[]),
        (200, body.clone())
    );
    let (_, listing) = server.json("GET", "/v1/disks/main/files?path=/a/b", None);
    let entry = &listing["files"][0];
    assert_eq!(
        (
            entry["name"].as_str(),
            entry["size"].as_u64(),
            entry["mode"].as_u64(),
            entry["uid"].as_u64()
        ),
        (Some("c.bin"), Some(300_000), Some(0o600), Some(1000))
    );
    assert_eq!(
        server
            .http(
                "PUT",
                "/v1/disks/main/file?path=/a/b/c.bin",
                Some(b"short"),
                &[]
            )
            .0,
        200
    );
    assert_eq!(
        server.http("GET", "/v1/disks/main/file?path=/a/b/c.bin", None, &[]),
        (200, b"short".to_vec())
    );
    assert_eq!(
        server
            .http("PUT", "/v1/disks/main/file?path=/a/b", Some(b"x"), &[])
            .0,
        400
    );
    assert_eq!(
        server
            .http(
                "PUT",
                "/v1/disks/main/file?path=/a/../../etc/passwd",
                Some(b"x"),
                &[]
            )
            .0,
        400
    );
    assert_eq!(
        server
            .http(
                "GET",
                "/v1/disks/main/file?path=/../../../etc/passwd",
                None,
                &[]
            )
            .0,
        400
    );
    assert_eq!(
        server
            .http("GET", "/v1/disks/main/files?path=/a/./b", None, &[])
            .0,
        400
    );
    assert_eq!(
        server
            .http("DELETE", "/v1/disks/main/file?path=/a/b", None, &[])
            .0,
        409
    );
    assert_eq!(
        server
            .http("DELETE", "/v1/disks/main/file?path=/a/b/c.bin", None, &[])
            .0,
        200
    );
    assert_eq!(
        server
            .http("GET", "/v1/disks/main/file?path=/a/b/c.bin", None, &[])
            .0,
        404
    );

    // Disk listing, status, bad ids, auth, delete.
    let (_, disks) = server.json("GET", "/v1/disks", None);
    assert_eq!(
        disks["disks"],
        serde_json::json!(["fork", "fork-v1", "main"])
    );
    let (_, status) = server.json("GET", "/v1/disks/fork", None);
    assert_eq!(
        (
            status["head_seq"].as_u64(),
            status["inodes"].as_u64(),
            status["lease_holder"].as_str()
        ),
        (Some(7), Some(5), None)
    );
    assert_eq!(server.json("PUT", "/v1/disks/Bad_Id", None).0, 400);
    assert_eq!(server.json("GET", "/v1/disks/missing", None).0, 404);
    let unauthorized = ureq::get(&format!("http://{}/v1/disks", server.admin_address()))
        .set("Authorization", "Bearer wrong-secret-wrong")
        .call();
    assert!(matches!(unauthorized, Err(ureq::Error::Status(401, _))));
    assert_eq!(server.json("DELETE", "/v1/disks/fork?purge=1", None).0, 204);
    assert_eq!(server.json("GET", "/v1/disks/fork", None).0, 404);
    assert_eq!(
        server.json("DELETE", "/v1/disks/fork-v1?purge=1", None).0,
        204
    );
    assert_eq!(server.json("DELETE", "/v1/disks/main?purge=1", None).0, 204);
    assert_eq!(
        server.json("GET", "/v1/disks", None).1["disks"],
        serde_json::json!([])
    );
}

/// A disk whose log is of another version of the file server is refused in words, and its files are
/// left as they are.
#[test]
fn a_log_of_another_version_is_left_alone() {
    let mut server = Harness::start(&["--upload-delay-ms", "60000"]);
    assert_eq!(server.json("PUT", "/v1/disks/old", None).0, 201);
    let mut client = server
        .connect(&server.token("old", true), "mount-a")
        .unwrap();
    client.numbers();
    client.commit(vec![create(ROOT_INO, "kept", 2, Kind::File)], true);
    server.kill();
    let folder = server.data_dir.join("disks/old/wal");
    let log = std::fs::read_dir(&folder).unwrap().next();
    let log = log.unwrap().unwrap().path();
    let ours = std::fs::read(&log).unwrap();
    let mut theirs = ours.clone();
    assert_eq!(&theirs[..3], b"FSL");
    theirs[3] -= 1;
    std::fs::write(&log, &theirs).unwrap();
    server.restart();
    let (status, answer) = server.json("PUT", "/v1/disks/old", None);
    assert!(status >= 500, "{status}: {answer}");
    let said = answer.to_string();
    assert!(
        said.contains("another version of the file server"),
        "{said}"
    );
    server.kill();
    assert_eq!(std::fs::read(&log).unwrap(), theirs);

    std::fs::write(&log, &ours).unwrap();
    server.restart();
    let listed = server.json("GET", "/v1/disks/old/files?path=/", None).1;
    assert_eq!(listed["files"][0]["name"], "kept", "{listed}");
}

/// L2: a disk in the store that another version of the file server wrote is refused before it is
/// taken over, so the server that has it goes on.
#[test]
fn l2_a_disk_of_another_version_is_not_taken_over() {
    let first = Harness::start(&["--upload-delay-ms", "50"]);
    let Some(store) = first.store.strip_prefix("file://") else {
        return;
    };
    assert_eq!(first.json("PUT", "/v1/disks/main", None).0, 201);
    first.wait_uploaded("main");
    let path = PathBuf::from(store).join("disks/main/owner");
    let mut owner: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    owner["format"] = json!(owner["format"].as_u64().unwrap() - 1);
    std::fs::write(&path, owner.to_string()).unwrap();
    let second = Harness::start_at(&first.store, &[], &[]);
    let (status, answer) = second.json("GET", "/v1/disks/main", None);
    assert!(status >= 500, "{status}: {answer}");
    let said = answer.to_string();
    assert!(
        said.contains("another version of the file server"),
        "{said}"
    );
    assert_eq!(
        std::fs::read(&path).unwrap(),
        owner.to_string().into_bytes()
    );
}

/// L5: opening a disk writes to the data dir. When that has no room at all the disk is refused, nothing is
/// lost, and it opens once there is room.
#[test]
fn l5_a_disk_that_cannot_be_opened_yet_loses_nothing() {
    use std::os::unix::fs::PermissionsExt;
    if unsafe { libc::geteuid() } == 0 {
        return;
    }
    let mut server = Harness::start(&["--upload-delay-ms", "600000"]);
    assert_eq!(server.json("PUT", "/v1/disks/main", None).0, 201);
    let path = "/v1/disks/main/file?path=/kept";
    assert_eq!(server.http("PUT", path, Some(b"kept"), &[]).0, 200);
    server.kill();
    let folder = server.data_dir.join("disks/main");
    let room = |mode| {
        std::fs::set_permissions(&folder, std::fs::Permissions::from_mode(mode)).unwrap();
    };
    room(0o500);
    server.restart();
    assert_eq!(server.http("GET", path, None, &[]).0, 500);
    room(0o700);
    assert_eq!(server.http("GET", path, None, &[]), (200, b"kept".to_vec()));
}

#[test]
fn crash_recovery() {
    let mut server = Harness::start(&["--checkpoint-secs", "1"]);
    assert_eq!(server.json("PUT", "/v1/disks/crash", None).0, 201);
    let mut client = server
        .connect(&server.token("crash", true), "mount-a")
        .unwrap();
    let first = vec![1u8; 100_000];
    client.numbers();
    client.commit(
        vec![
            create(ROOT_INO, "first", 2, Kind::File),
            write(2, 0, &first),
        ],
        true,
    );
    server.wait_uploaded("crash");
    std::thread::sleep(std::time::Duration::from_millis(1500));
    client.commit(vec![write(2, 50_000, b"checkpointed")], true);
    server.wait_uploaded("crash");

    // kill -9 right after a durable commit: the commit is only in the local log.
    let second = vec![2u8; 70_000];
    let seq = client.commit(
        vec![
            create(ROOT_INO, "second", 3, Kind::File),
            write(3, 10, &second),
            write(2, 0, b"durable"),
        ],
        true,
    );
    server.kill();
    assert!(
        std::fs::read_dir(server.data_dir.join("disks/crash/wal"))
            .unwrap()
            .count()
            > 0,
        "the commit should still be local only"
    );
    server.restart();
    let mut client = server
        .connect(&server.token("crash", true), "mount-a")
        .unwrap();
    assert_eq!(client.head_seq, seq);
    assert!(client.next_ino > 4, "{}", client.next_ino);
    let mut expected_first = first.clone();
    expected_first[..7].copy_from_slice(b"durable");
    expected_first[50_000..50_012].copy_from_slice(b"checkpointed");
    assert_eq!(client.read(2, 0, 200_000), expected_first);
    let mut expected_second = vec![0u8; 10];
    expected_second.extend(&second);
    assert_eq!(client.read(3, 0, 200_000), expected_second);

    // A torn tail from an unsynced commit is cut off, not replayed.
    server.wait_uploaded("crash");
    let seq = client.commit(vec![write(3, 0, b"kept")], true);
    server.kill();
    // The newest: one that is uploaded already may still be there.
    let wal = std::fs::read_dir(server.data_dir.join("disks/crash/wal"))
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .max()
        .unwrap();
    let mut torn = std::fs::read(&wal).unwrap();
    torn.extend([0x42; 33]);
    // A file of its own: the store may have the other one as a link.
    std::fs::remove_file(&wal).unwrap();
    std::fs::write(&wal, torn).unwrap();
    server.restart();
    let mut client = server
        .connect(&server.token("crash", true), "mount-a")
        .unwrap();
    assert_eq!(client.head_seq, seq);
    assert_eq!(client.read(3, 0, 4), b"kept");

    // Lose the whole data dir after uploads finished: everything comes back from the store.
    server.wait_uploaded("crash");
    server.kill();
    if let Some(store) = server.store.strip_prefix("file://") {
        let checkpoints: Vec<String> = std::fs::read_dir(format!("{store}/disks/crash/ckpt"))
            .unwrap()
            .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
            .collect();
        assert!(
            checkpoints
                .iter()
                .any(|name| name.parse::<u64>().unwrap() > 0),
            "recovery should start from a later checkpoint: {checkpoints:?}"
        );
    }
    std::fs::remove_dir_all(&server.data_dir).unwrap();
    server.restart();
    let mut client = server
        .connect(&server.token("crash", true), "mount-b")
        .unwrap();
    assert_eq!(client.head_seq, seq);
    assert!(client.next_ino > 4, "{}", client.next_ino);
    assert_eq!(client.tree().len(), 3);
    assert_eq!(client.read(2, 0, 200_000), expected_first);
    expected_second[..4].copy_from_slice(b"kept");
    assert_eq!(client.read(3, 0, 200_000), expected_second);
    client.commit(vec![write(3, 0, b"more")], true);
    assert_eq!(client.read(3, 0, 4), b"more");
}

/// A writer that keeps asking, a reader that stays silent and a notification connection, all on
/// a token that expires in 3 s: the server ends each 5 s after that, and nothing goes through
/// afterwards.
#[test]
fn expired_token_ends_the_connection() {
    const TOKEN_GRACE_SECS: u64 = 5;
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/one", None).0, 201);
    let exp = unix_now() + 3;
    let token = |write: bool| {
        mint_token(
            TOKEN_SECRET.as_bytes(),
            &Claims {
                aud: Audience::Mount,
                disk: "one".to_string(),
                exp: exp,
                iat_ms: unix_now_ms(),
                write: write,
                sub: None,
                root: None,
                once: false,
                anywhere: false,
            },
        )
    };
    let mut writer = server.connect(&token(true), "writer").unwrap();
    let mut reader = server.connect(&token(false), "reader").unwrap();
    let mut watcher = server.watch(&token(true), "writer");
    writer.numbers();
    writer.commit(vec![create(ROOT_INO, "before", 2, Kind::File)], true);

    let pull = Request::Pull {
        since: 0,
        release: false,
        flushed: 0,
        released: Vec::new(),
        holding: Vec::new(),
        rules: Vec::new(),
    };
    let writer_end = loop {
        match writer.try_request(&pull) {
            Some(Response::Pulled { .. }) => std::thread::sleep(Duration::from_millis(200)),
            other => break other,
        }
    };
    let writer_at = unix_now();
    let reader_end = reader.listen();
    let reader_at = unix_now();
    let watcher_end = loop {
        match watcher.listen() {
            Some(Response::Notify { .. }) => {}
            other => break other,
        }
    };
    let watcher_at = unix_now();
    for (who, end, at) in [
        ("writer", writer_end, writer_at),
        ("reader", reader_end, reader_at),
        ("watcher", watcher_end, watcher_at),
    ] {
        assert!(
            matches!(
                &end,
                Some(Response::Error {
                    code: libc::EKEYEXPIRED,
                    ..
                })
            ),
            "{who} got {end:?}"
        );
        let after = at as i64 - exp as i64;
        assert!(
            (TOKEN_GRACE_SECS as i64..=TOKEN_GRACE_SECS as i64 + 1).contains(&after),
            "{who} was cut {after} s after exp"
        );
        eprintln!("{who}: cut {after} s after exp with {end:?}");
    }

    let late = Request::Commit {
        id: 2,
        seen: 0,
        ops: vec![create(ROOT_INO, "after", 3, Kind::File)],
        durable: true,
    };
    assert_eq!(writer.try_request(&late), None);
    assert_eq!(reader.try_request(&Request::Tree), None);
    assert_eq!(
        server.connect(&token(true), "writer").err(),
        Some(libc::EACCES)
    );
    let mut checker = server
        .connect(&server.token("one", false), "checker")
        .unwrap();
    let names: Vec<Vec<u8>> = checker
        .tree()
        .into_iter()
        .filter_map(|node| node.entries)
        .flatten()
        .map(|(name, _)| name)
        .collect();
    assert_eq!(names, vec![b"before".to_vec()]);
}

#[test]
fn hostile_clients_are_refused() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/one", None).0, 201);
    assert_eq!(server.json("PUT", "/v1/disks/two", None).0, 201);
    let mut client = server
        .connect(&server.token("one", true), "mount-a")
        .unwrap();
    client.numbers();
    client.commit(
        vec![
            create(ROOT_INO, "file", 2, Kind::File),
            write(2, 0, b"safe"),
        ],
        true,
    );

    // Bad ops are refused whole: nothing of the commit lands.
    let bad_ops = [
        (create(ROOT_INO, "..", 9, Kind::File), libc::EINVAL),
        (create(ROOT_INO, "a/b", 9, Kind::File), libc::EINVAL),
        (create(ROOT_INO, "nul\0", 9, Kind::File), libc::EINVAL),
        (
            create(ROOT_INO, &"n".repeat(256), 9, Kind::File),
            libc::ENAMETOOLONG,
        ),
        (create(2, "under-a-file", 9, Kind::File), libc::ENOTDIR),
        (create(999, "orphan", 9, Kind::File), libc::ENOENT),
        (
            create(ROOT_INO, "root-again", ROOT_INO, Kind::Dir),
            libc::EEXIST,
        ),
        (write(999, 0, b"x"), libc::ENOENT),
        (write(ROOT_INO, 0, b"x"), libc::EISDIR),
        (write(2, u64::MAX, b"xx"), libc::EFBIG),
        (
            Op::Link {
                parent: ROOT_INO,
                name: b"root-link".to_vec(),
                ino: ROOT_INO,
            },
            libc::EPERM,
        ),
        (
            Op::Unlink {
                parent: ROOT_INO,
                name: b"missing".to_vec(),
            },
            libc::ENOENT,
        ),
        (
            Op::Rename {
                parent: ROOT_INO,
                name: b"file".to_vec(),
                new_parent: 2,
                new_name: b"x".to_vec(),
            },
            libc::ENOTDIR,
        ),
    ];
    for (op, code) in bad_ops {
        let ops = vec![
            create(ROOT_INO, "must-not-appear", 50, Kind::File),
            op.clone(),
        ];
        assert_eq!(client.commit_error(ops), code, "{op:?}");
    }
    assert_eq!(client.tree().len(), 2);
    assert!(matches!(
        client.request(&Request::Read {
            ino: 2,
            offset: 0,
            len: u32::MAX
        }),
        Response::Error {
            code: libc::E2BIG,
            ..
        }
    ));
    assert!(matches!(
        client.request(&Request::Hello {
            token: String::new(),
            client_id: String::new(),
            identity: None,
            resume_at: None,
            delegated: Vec::new(),
            mode: file_system::proto::WriteMode::Auto,
            rules: Vec::new(),
            run: 0,
        }),
        Response::Error {
            code: libc::EPROTO,
            ..
        }
    ));

    // A token is for one disk: the other disk's inodes are out of reach.
    let mut other = server
        .connect(&server.token("two", true), "mount-b")
        .unwrap();
    assert!(matches!(
        other.request(&Request::Read {
            ino: 2,
            offset: 0,
            len: 4
        }),
        Response::Error {
            code: libc::ENOENT,
            ..
        }
    ));
    assert_eq!(other.commit_error(vec![write(2, 0, b"evil")]), libc::ENOENT);
    assert_eq!(client.read(2, 0, 4), b"safe");

    // Garbage, a frame before Hello, and oversized frames close that connection only.
    let mut raw = server.raw();
    write_frame(&mut raw, &Greeting::new(&Request::Tree)).unwrap();
    assert!(matches!(
        read_frame::<Response>(&mut raw).unwrap(),
        Response::Error {
            code: libc::EPROTO,
            ..
        }
    ));
    let mut raw = server.raw();
    raw.write_all(&u32::MAX.to_le_bytes()).unwrap();
    assert!(read_frame::<Response>(&mut raw).is_err());
    let mut raw = server.raw();
    raw.write_all(&[
        9, 0, 0, 0, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    ])
    .unwrap();
    assert!(matches!(
        read_frame::<Response>(&mut raw).unwrap(),
        Response::Error {
            code: libc::EPROTO,
            ..
        }
    ));
    let mut raw = server.raw();
    write_frame(
        &mut raw,
        &Greeting::new(&Request::Hello {
            token: server.token("two", false),
            client_id: "mount-c".to_string(),
            identity: None,
            resume_at: None,
            delegated: Vec::new(),
            mode: file_system::proto::WriteMode::Auto,
            rules: Vec::new(),
            run: 0,
        }),
    )
    .unwrap();
    assert!(matches!(
        read_frame::<Response>(&mut raw).unwrap(),
        Response::Welcome { .. }
    ));
    raw.write_all(&((MAX_FRAME_BYTES + 1) as u32).to_le_bytes())
        .unwrap();
    assert!(matches!(
        read_frame::<Response>(&mut raw).unwrap(),
        Response::Error {
            code: libc::EPROTO,
            ..
        }
    ));
    assert_eq!(client.read(2, 0, 4), b"safe");

    // A dropped writer keeps its lease for the grace period, and its client id can resume.
    client.pull(0, false);
    let head_seq = client.head_seq;
    drop(client);
    std::thread::sleep(std::time::Duration::from_millis(300));
    let resumed = server
        .connect_at(&server.token("one", true), "mount-a", Some(head_seq))
        .unwrap();
    assert_eq!(resumed.lease, Lease::Whole);
    drop(resumed);

    // An API write and a new mount both wait out the grace of the holder that went away.
    let dropped = std::time::Instant::now();
    assert_eq!(
        server
            .http("PUT", "/v1/disks/one/file?path=/api", Some(b"x"), &[])
            .0,
        200
    );
    let waited = dropped.elapsed();
    assert!(
        waited > std::time::Duration::from_secs(4) && waited < std::time::Duration::from_secs(7),
        "the API write waited {waited:?}"
    );
    assert_eq!(
        server
            .connect(&server.token("one", true), "mount-z")
            .map(|client| client.lease),
        Ok(Lease::Whole)
    );

    // The holder that went away comes back too late: the API write changed the tree.
    let late = server
        .connect_at(&server.token("one", true), "mount-a", Some(head_seq))
        .unwrap();
    assert_eq!(late.lease, Lease::ReadOnly);
}

/// X14: a `CommitEach` that comes again after its answer was lost: nothing is applied twice, and as
/// nobody knows which changes were refused the first time, each counts as unknown.
#[test]
fn x14_a_resent_commit_of_single_changes_says_that_it_does_not_know() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/each", None).0, 201);
    let mut client = server
        .connect(&server.token("each", true), "mount-a")
        .unwrap();
    client.numbers();
    client.commit(vec![create(ROOT_INO, "there", 2, Kind::File)], false);
    let send = |client: &mut Client| {
        let ops = vec![
            create(ROOT_INO, "file", 3, Kind::File),
            write(3, 0, b"one"),
            create(ROOT_INO, "there", 4, Kind::File),
        ];
        let answer = client.request(&Request::CommitEach {
            id: 3,
            seen: client.head_seq,
            was: vec![Was::default(); ops.len()],
            ops: ops,
            short: Vec::new(),
        });
        match answer {
            Response::CommittedEach {
                seq,
                refused,
                short,
                ..
            } => (seq, refused, short),
            other => panic!("{other:?}"),
        }
    };
    let (seq, refused, short) = send(&mut client);
    assert_eq!((refused.len(), refused[0].0, short), (1, 2, vec![]));
    let unknown = file_system::proto::UNKNOWN;
    let again = vec![(0, unknown), (1, unknown), (2, unknown)];
    assert_eq!(send(&mut client), (seq, again, vec![3]));
    assert_eq!(client.read(3, 0, 100), b"one");
}

/// N3: a confined mount does not learn from the heir of a change which inodes there are outside its
/// root.
#[test]
fn n3_an_heir_outside_the_root_is_as_good_as_none() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/heir", None).0, 201);
    let mut setup = server
        .connect(&server.token("heir", true), "setup")
        .unwrap();
    let ops = vec![
        create(ROOT_INO, "secret", 2, Kind::File),
        create(ROOT_INO, "jail", 3, Kind::Dir),
        create(3, "one", 4, Kind::File),
        create(3, "two", 5, Kind::File),
    ];
    setup.numbers();
    setup.commit(ops, true);
    setup.bye();
    let now = unix_now();
    let claims = Claims {
        aud: Audience::Mount,
        disk: "heir".to_string(),
        exp: now + 600,
        iat_ms: unix_now_ms(),
        write: true,
        sub: None,
        root: Some("/jail".to_string()),
        once: false,
        anywhere: false,
    };
    let token = mint_token(TOKEN_SECRET.as_bytes(), &claims);
    let mut jail = server.connect(&token, "m").unwrap();
    let mut id = 0;
    let mut unlink = |heir: u64| {
        id += 1;
        let was = Was {
            first: 4,
            second: 0,
            heir: heir,
        };
        let one = Op::Unlink {
            parent: ROOT_INO,
            name: b"one".to_vec(),
        };
        match jail.request(&Request::CommitEach {
            id: id,
            seen: jail.head_seq,
            was: vec![was],
            ops: vec![one],
            short: Vec::new(),
        }) {
            Response::CommittedEach { refused, .. } => refused,
            other => panic!("{other:?}"),
        }
    };
    let refused = vec![(0, libc::ECANCELED)];
    assert_eq!([unlink(99), unlink(2)], [refused.clone(), refused]);
    assert_eq!(unlink(5), []);
}

#[test]
fn resent_commit_is_applied_once() {
    let mut server = Harness::start(&["--checkpoint-secs", "1"]);
    assert_eq!(server.json("PUT", "/v1/disks/idem", None).0, 201);
    let mut client = server
        .connect(&server.token("idem", true), "mount-a")
        .unwrap();
    assert_eq!(client.last_commit, 0);
    let first = vec![create(ROOT_INO, "file", 2, Kind::File), write(2, 0, b"one")];
    client.numbers();
    let seq = client.commit_as(2, first.clone(), true);
    assert_eq!(client.commit_as(2, first.clone(), true), seq);
    let seq = client.commit_as(3, vec![write(2, 3, b"two")], true);
    assert_eq!(client.commit_as(2, first.clone(), false), seq);
    assert_eq!(client.commit_as(3, vec![write(2, 0, b"XXXXXX")], true), seq);
    assert_eq!(client.read(2, 0, 100), b"onetwo");
    assert!(matches!(
        client.request(&Request::Commit {
            id: 0,
            seen: 0,
            ops: Vec::new(),
            durable: false
        }),
        Response::Error {
            code: libc::EINVAL,
            ..
        }
    ));

    // The id survives kill -9: it is replayed from the local log.
    server.kill();
    server.restart();
    let mut client = server
        .connect(&server.token("idem", true), "mount-a")
        .unwrap();
    assert_eq!((client.last_commit, client.head_seq), (3, seq));
    assert_eq!(client.commit_as(3, vec![write(2, 0, b"XXXXXX")], true), seq);
    assert_eq!(client.read(2, 0, 100), b"onetwo");
    assert_eq!(
        client.commit_as(4, vec![write(2, 6, b"three")], true),
        seq + 1
    );

    // It survives losing the data dir: it comes back from a checkpoint and the segments after it.
    server.wait_uploaded("idem");
    std::thread::sleep(std::time::Duration::from_millis(1200));
    assert_eq!(
        client.commit_as(5, vec![write(2, 11, b"four")], true),
        seq + 2
    );
    server.wait_uploaded("idem");
    std::thread::sleep(std::time::Duration::from_millis(500));
    assert_eq!(
        client.commit_as(6, vec![write(2, 15, b"five")], true),
        seq + 3
    );
    server.wait_uploaded("idem");
    server.kill();
    std::fs::remove_dir_all(&server.data_dir).unwrap();
    server.restart();
    let mut client = server
        .connect(&server.token("idem", true), "mount-a")
        .unwrap();
    assert_eq!((client.last_commit, client.head_seq), (6, seq + 3));
    assert_eq!(
        client.commit_as(6, vec![write(2, 0, b"XXXXXX")], true),
        seq + 3
    );
    assert_eq!(
        client.commit_as(5, vec![write(2, 0, b"XXXXXX")], true),
        seq + 3
    );
    assert_eq!(client.read(2, 0, 100), b"onetwothreefourfive");
    client.bye();

    // Ids are per client: another mount starts from 0 and its first commit is applied.
    let mut other = server
        .connect(&server.token("idem", true), "mount-b")
        .unwrap();
    assert_eq!(other.last_commit, 0);
    assert_eq!(other.commit_as(1, vec![write(2, 0, b"ONE")], true), seq + 4);
    assert_eq!(other.read(2, 0, 6), b"ONEtwo");
}

#[test]
fn garbage_collection_deletes_dead_segments() {
    let mut server = Harness::start(&["--checkpoint-secs", "1"]);
    assert_eq!(server.json("PUT", "/v1/disks/gc", None).0, 201);
    let mut client = server
        .connect(&server.token("gc", true), "mount-a")
        .unwrap();
    let (ones, twos, threes) = (vec![1u8; 100_000], vec![2u8; 100_000], vec![3u8; 100_000]);
    client.numbers();
    server.wait_uploaded("gc");
    client.commit(
        vec![create(ROOT_INO, "a", 2, Kind::File), write(2, 0, &ones)],
        true,
    );
    server.wait_uploaded("gc");
    client.commit(
        vec![create(ROOT_INO, "b", 3, Kind::File), write(3, 0, &twos)],
        true,
    );
    server.wait_uploaded("gc");
    let taken = std::thread::scope(|scope| {
        let body = Some(serde_json::json!({ "name": "keep" }));
        let taking = scope.spawn(|| server.json("POST", "/v1/disks/gc/snapshots", body));
        client.answer_flush();

        taking.join().unwrap().0
    });
    assert_eq!(taken, 201);
    client.commit(vec![write(2, 0, &threes)], true);
    server.wait_uploaded("gc");
    let unlinked = client.commit(
        vec![
            Op::Unlink {
                parent: ROOT_INO,
                name: b"b".to_vec(),
            },
            create(ROOT_INO, "tick", 4, Kind::File),
        ],
        true,
    );
    // The mount pulls past the unlink and does not hold b, so the server lets b's bytes go.
    client.pull(unlinked, false);
    server.wait_uploaded("gc");
    let branch = serde_json::json!({ "new_disk": "gc-old", "from_snapshot": "keep" });
    assert_eq!(
        server.json("POST", "/v1/disks/gc/branches", Some(branch)).0,
        201
    );

    // Checkpoints have to pass the dead segments before they may go.
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(30);
    while server.json("GET", "/v1/disks/gc", None).1["gc_horizon"]
        .as_u64()
        .unwrap()
        < 5
    {
        assert!(
            std::time::Instant::now() < deadline,
            "checkpoints never passed seq 5"
        );
        client.commit(vec![write(4, 0, b"tick")], true);
        server.wait_uploaded("gc");
        std::thread::sleep(std::time::Duration::from_millis(400));
    }
    std::thread::sleep(std::time::Duration::from_millis(1500));
    let collect = |server: &Harness| {
        server.json("POST", "/v1/disks/gc/gc", None);
        let (status, collected) = server.json("POST", "/v1/disks/gc/gc", None);
        assert_eq!(status, 200);

        collected["segments"].as_u64().unwrap()
    };
    let segment = |server: &Harness, obj: u64| {
        server
            .store
            .strip_prefix("file://")
            .map(|store| std::path::Path::new(&format!("{store}/disks/gc/seg/{obj:020}")).exists())
    };

    // Pinned by the snapshot and by the branch made from it: segments 2 and 3 stay.
    let pinned = collect(&server);
    assert_ne!(segment(&server, 2), Some(false));
    assert_ne!(segment(&server, 3), Some(false));
    assert_eq!(
        server.json("DELETE", "/v1/disks/gc/snapshots/keep", None).0,
        204
    );
    assert_eq!(
        server.json("DELETE", "/v1/disks/gc/snapshots/keep", None).0,
        404
    );
    server.wait_uploaded("gc");
    collect(&server);
    assert_ne!(segment(&server, 2), Some(false));
    assert_ne!(segment(&server, 3), Some(false));
    assert_eq!(
        server.http("GET", "/v1/disks/gc-old/file?path=/a", None, &[]),
        (200, ones.clone())
    );
    assert_eq!(
        server.http("GET", "/v1/disks/gc-old/file?path=/b", None, &[]),
        (200, twos.clone())
    );

    // Nothing points into them once the branch is gone: they are deleted, the rest still reads.
    assert_eq!(
        server.json("DELETE", "/v1/disks/gc-old?purge=1", None).0,
        204
    );
    assert!(
        collect(&server) < pinned,
        "the store holds no fewer segments than before"
    );
    assert_ne!(segment(&server, 2), Some(true));
    assert_ne!(segment(&server, 3), Some(true));
    assert_ne!(segment(&server, 4), Some(false));
    assert!(
        !server
            .data_dir
            .join("disks/gc/seg/00000000000000000002")
            .exists()
    );
    assert_eq!(client.read(2, 0, 200_000), threes);
    assert_eq!(client.read(4, 0, 10), b"tick");
    assert_eq!(client.tree().len(), 3);

    // Recovery from the store alone does not need the deleted segments.
    server.kill();
    std::fs::remove_dir_all(&server.data_dir).unwrap();
    server.restart();
    let mut client = server
        .connect(&server.token("gc", true), "mount-a")
        .unwrap();
    assert_eq!(client.read(2, 0, 200_000), threes);
    assert_eq!(client.read(4, 0, 10), b"tick");
    assert_eq!(client.tree().len(), 3);
}

/// Create, snapshot, branch, restore and snapshot delete are acknowledged from the data dir.
/// The server here never uploads on its own, so every kill -9 hits before the store saw a thing.
#[test]
fn lifecycle_survives_a_crash_before_upload() {
    const NEVER: &[&str] = &["--upload-delay-ms", "3600000"];
    let mut server = Harness::start(NEVER);
    let stored = |server: &Harness, disk: &str| {
        server
            .store
            .strip_prefix("file://")
            .map(|store| std::path::Path::new(&format!("{store}/disks/{disk}")).exists())
    };

    // A new disk and its first commits.
    assert_eq!(server.json("PUT", "/v1/disks/local", None).0, 201);
    let mut client = server
        .connect(&server.token("local", true), "mount-a")
        .unwrap();
    client.numbers();
    client.commit(
        vec![
            create(ROOT_INO, "file", 2, Kind::File),
            write(2, 0, b"version one"),
        ],
        true,
    );
    client.bye();
    assert_ne!(stored(&server, "local"), Some(true));
    server.kill();
    server.restart();
    assert_eq!(
        server.json("GET", "/v1/disks", None).1["disks"],
        serde_json::json!(["local"])
    );
    assert_eq!(server.json("PUT", "/v1/disks/local", None).0, 200);
    assert_eq!(
        server.http("GET", "/v1/disks/local/file?path=/file", None, &[]),
        (200, b"version one".to_vec())
    );

    // A snapshot, then a change after it.
    assert_eq!(
        server
            .json(
                "POST",
                "/v1/disks/local/snapshots",
                Some(serde_json::json!({ "name": "one" }))
            )
            .0,
        201
    );
    assert_eq!(
        server
            .http(
                "PUT",
                "/v1/disks/local/file?path=/file",
                Some(b"version two"),
                &[]
            )
            .0,
        200
    );
    server.kill();
    server.restart();
    let (_, listed) = server.json("GET", "/v1/disks/local/snapshots", None);
    assert_eq!(
        (
            listed["snapshots"][0]["name"].as_str(),
            listed["snapshots"][0]["in_store"].as_bool()
        ),
        (Some("one"), Some(false))
    );
    assert_eq!(
        server
            .json(
                "POST",
                "/v1/disks/local/snapshots",
                Some(serde_json::json!({ "name": "one" }))
            )
            .0,
        409
    );
    assert_eq!(
        paths(&server.json("GET", "/v1/disks/local/diff?from=one", None).1),
        vec![("/file".to_string(), "changed".to_string())]
    );

    // A branch of the snapshot and a branch of the head.
    let old = serde_json::json!({ "new_disk": "branch-one", "from_snapshot": "one" });
    assert_eq!(
        server.json("POST", "/v1/disks/local/branches", Some(old)).0,
        201
    );
    assert_eq!(
        server
            .json(
                "POST",
                "/v1/disks/local/branches",
                Some(serde_json::json!({ "new_disk": "branch-head" }))
            )
            .0,
        201
    );
    server.kill();
    server.restart();
    assert_eq!(
        server.json("GET", "/v1/disks", None).1["disks"],
        serde_json::json!(["branch-head", "branch-one", "local"])
    );
    assert_eq!(
        server.http("GET", "/v1/disks/branch-one/file?path=/file", None, &[]),
        (200, b"version one".to_vec())
    );
    assert_eq!(
        server.http("GET", "/v1/disks/branch-head/file?path=/file", None, &[]),
        (200, b"version two".to_vec())
    );
    assert_eq!(
        server
            .json(
                "POST",
                "/v1/disks/local/branches",
                Some(serde_json::json!({ "new_disk": "branch-head" }))
            )
            .0,
        409
    );
    assert_eq!(
        server.json("DELETE", "/v1/disks/local?purge=1", None).0,
        409
    );

    // A restore.
    assert_eq!(
        server
            .json("POST", "/v1/disks/local/snapshots/one/restore", None)
            .0,
        200
    );
    server.kill();
    server.restart();
    assert_eq!(
        server.http("GET", "/v1/disks/local/file?path=/file", None, &[]),
        (200, b"version one".to_vec())
    );

    // A snapshot delete.
    assert_eq!(
        server
            .json(
                "POST",
                "/v1/disks/local/snapshots",
                Some(serde_json::json!({ "name": "two" }))
            )
            .0,
        201
    );
    assert_eq!(
        server
            .json("DELETE", "/v1/disks/local/snapshots/one", None)
            .0,
        204
    );
    server.kill();
    server.restart();
    let (_, listed) = server.json("GET", "/v1/disks/local/snapshots", None);
    assert_eq!(listed["snapshots"].as_array().unwrap().len(), 1);
    assert_eq!(listed["snapshots"][0]["name"], "two");
    assert_eq!(
        server
            .json("POST", "/v1/disks/local/snapshots/one/restore", None)
            .0,
        404
    );
    for disk in ["local", "branch-one", "branch-head"] {
        assert_ne!(
            stored(&server, disk),
            Some(true),
            "{disk} reached the store though uploads were held back"
        );
    }

    // With uploads on, all of it reaches the store and survives losing the data dir.
    server.kill();
    server.restart_with(&[]);
    for disk in ["local", "branch-one", "branch-head"] {
        server.wait_uploaded(disk);
    }
    server.kill();
    std::fs::remove_dir_all(&server.data_dir).unwrap();
    server.restart();
    assert_eq!(
        server.json("GET", "/v1/disks", None).1["disks"],
        serde_json::json!(["branch-head", "branch-one", "local"])
    );
    assert_eq!(
        server.http("GET", "/v1/disks/local/file?path=/file", None, &[]),
        (200, b"version one".to_vec())
    );
    assert_eq!(
        server.http("GET", "/v1/disks/branch-one/file?path=/file", None, &[]),
        (200, b"version one".to_vec())
    );
    assert_eq!(
        server.http("GET", "/v1/disks/branch-head/file?path=/file", None, &[]),
        (200, b"version two".to_vec())
    );
    server.wait_uploaded("local");
    let (_, listed) = server.json("GET", "/v1/disks/local/snapshots", None);
    assert_eq!(
        (
            listed["snapshots"].as_array().unwrap().len(),
            listed["snapshots"][0]["name"].as_str()
        ),
        (1, Some("two"))
    );
    assert_eq!(listed["snapshots"][0]["in_store"], true);
    assert_eq!(
        server
            .json("POST", "/v1/disks/local/snapshots/two/restore", None)
            .0,
        200
    );
    assert_eq!(
        server.json("DELETE", "/v1/disks/local?purge=1", None).0,
        409
    );
    assert_eq!(
        server
            .json("DELETE", "/v1/disks/branch-one?purge=1", None)
            .0,
        204
    );
    assert_eq!(
        server
            .json("DELETE", "/v1/disks/branch-head?purge=1", None)
            .0,
        204
    );
    assert_eq!(
        server.json("DELETE", "/v1/disks/local?purge=1", None).0,
        204
    );
}

/// A disk id is reserved in the store by its owner object. A disk made locally whose id turns
/// out to be taken there never uploads and stops taking writes.
#[test]
fn new_disk_loses_to_an_owner_already_in_the_store() {
    let mut server = Harness::start(&["--upload-delay-ms", "3600000"]);
    let Some(store) = server.store.strip_prefix("file://").map(str::to_string) else {
        return;
    };
    assert_eq!(server.json("PUT", "/v1/disks/taken", None).0, 201);
    let mut client = server
        .connect(&server.token("taken", true), "mount-a")
        .unwrap();
    client.numbers();
    client.commit(vec![create(ROOT_INO, "file", 2, Kind::File)], true);
    server.kill();
    std::fs::create_dir_all(format!("{store}/disks/taken")).unwrap();
    std::fs::write(
        format!("{store}/disks/taken/owner"),
        r#"{"instance":"another-server","epoch":1,"birth":{"identity":"another-disk","tokens_from":0}}"#,
    )
    .unwrap();
    server.restart_with(&[]);
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(20);
    while server.json("GET", "/v1/disks/taken", None).1["fenced"] != true {
        assert!(
            std::time::Instant::now() < deadline,
            "the disk was never fenced"
        );
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
    let mut client = server
        .connect(&server.token("taken", true), "mount-a")
        .unwrap();
    assert_eq!(
        client.commit_error(vec![create(ROOT_INO, "more", 3, Kind::File)]),
        libc::ESTALE
    );
    assert!(!std::path::Path::new(&format!("{store}/disks/taken/ckpt")).exists());
    assert!(!std::path::Path::new(&format!("{store}/disks/taken/seg")).exists());
}

#[test]
fn upload_starts_within_a_second_under_continuous_commits() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/busy", None).0, 201);
    let mut client = server
        .connect(&server.token("busy", true), "mount-a")
        .unwrap();
    client.numbers();
    client.commit(vec![create(ROOT_INO, "file", 2, Kind::File)], false);
    let started = std::time::Instant::now();
    let mut first_upload = None;
    let mut offset = 0;
    while started.elapsed() < std::time::Duration::from_secs(4) {
        client.commit(vec![write(2, offset, b"tick")], false);
        offset += 4;
        let uploaded = server.json("GET", "/v1/disks/busy", None).1["uploaded_seq"]
            .as_u64()
            .unwrap();
        if uploaded > 0 && first_upload.is_none() {
            first_upload = Some(started.elapsed());
        }
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
    let first_upload = first_upload.expect("nothing was uploaded while commits kept arriving");
    eprintln!("first upload {first_upload:?} after the first commit");
    assert!(
        first_upload < std::time::Duration::from_millis(1500),
        "the first upload took {first_upload:?}"
    );
}

/// A notification connection hears the commits of others, a recall of its own whole lease and
/// a flush that a snapshot asks for, without asking. It is refused for a bad token like
/// `Hello` is.
#[test]
fn watchers_are_told_when_to_pull() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/told", None).0, 201);
    let token = server.token("told", true);
    let mut first = server.connect(&token, "mount-a").unwrap();
    first.numbers();
    let mut first_hears = server.watch(&token, "mount-a");
    let mut reader_hears = server.watch(&server.token("told", false), "reader");
    assert_eq!(first_hears.until(false), first.head_seq);
    assert_eq!(reader_hears.until(false), first.head_seq);

    // A commit is news to every other mount, not to the one that made it.
    let seq = first.commit(vec![create(ROOT_INO, "file", 2, Kind::File)], false);
    assert_eq!(reader_hears.until(false), seq);

    // A second writer: the holder hears at once that it is wanted, and shares.
    let asked = std::time::Instant::now();
    let mut second = std::thread::scope(|scope| {
        let joining = scope.spawn(|| server.connect(&token, "mount-b").unwrap());
        first_hears.until(true);
        assert!(first.pull(first.head_seq, false).1);
        assert_eq!(first.pull(first.head_seq, true).0, Lease::Shared);

        joining.join().unwrap()
    });
    assert_eq!(second.lease, Lease::Shared);
    assert!(
        asked.elapsed() < Duration::from_secs(1),
        "{:?}",
        asked.elapsed()
    );
    let theirs = second.commit(vec![write(2, 0, b"from b")], false);
    assert_eq!(first_hears.until(false), theirs);

    // A snapshot asks every writer to flush and waits for both.
    let mut second_hears = server.watch(&token, "mount-b");
    second_hears.until(false);
    let status = std::thread::scope(|scope| {
        let body = Some(serde_json::json!({ "name": "told" }));
        let taking = scope.spawn(|| server.json("POST", "/v1/disks/told/snapshots", body).0);
        second_hears.until(true);
        first.answer_flush();
        second.answer_flush();

        taking.join().unwrap()
    });
    assert_eq!(status, 201);

    let forged = mint_token(
        b"not the secret",
        &Claims {
            aud: Audience::Mount,
            disk: "told".to_string(),
            exp: unix_now() + 60,
            iat_ms: unix_now_ms(),
            write: true,
            sub: None,
            root: None,
            once: false,
            anywhere: false,
        },
    );
    assert!(matches!(
        server.watch(&forged, "mount-c").listen(),
        Some(Response::Error {
            code: libc::EACCES,
            ..
        })
    ));
}

#[test]
fn writers_share_a_disk() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/duo", None).0, 201);
    let token = server.token("duo", true);
    let mut first = server.connect(&token, "mount-a").unwrap();
    assert_eq!(first.lease, Lease::Whole);
    first.numbers();
    first.commit(
        vec![
            create(ROOT_INO, "file", 2, Kind::File),
            write(2, 0, b"from a"),
        ],
        false,
    );

    // A second writer waits in Hello until the holder of the whole lease has shared it.
    let asked = std::time::Instant::now();
    let joined = std::thread::scope(|scope| {
        let joining = scope.spawn(|| server.connect(&token, "mount-b").unwrap());
        let mut recalled = false;
        while !recalled {
            std::thread::sleep(std::time::Duration::from_millis(20));
            recalled = first.pull(first.head_seq, false).1;
        }
        assert!(!joining.is_finished());
        first.commit(vec![write(2, 6, b", flushed")], false);
        assert_eq!(first.pull(first.head_seq, true).0, Lease::Shared);

        joining.join().unwrap()
    });
    let mut second = joined;
    assert_eq!(second.lease, Lease::Shared);
    assert!(asked.elapsed() < std::time::Duration::from_secs(2));
    assert_eq!(second.read(2, 0, 100), b"from a, flushed");
    let status = server.json("GET", "/v1/disks/duo", None).1;
    assert_eq!(
        (status["lease_holder"].as_str(), status["writers"].as_u64()),
        (None, Some(2))
    );

    // The server picks inode numbers, so two writers never pick the same one, and the second
    // to make a name gets EEXIST.
    let ours = first.commit_create(ROOT_INO, "ours", Kind::File);
    let theirs = second.commit_create(ROOT_INO, "theirs", Kind::Dir);
    assert_eq!(theirs, ours + 1);
    assert_eq!(
        second.commit_error(vec![create(ROOT_INO, "ours", 0, Kind::File)]),
        libc::EEXIST
    );

    // A pull names what the others changed, as it is now, and not the caller's own changes.
    second.commit(vec![write(2, 0, b"FROM B")], false);
    let seen = first.head_seq;
    let (lease, recall, changes) = first.pull(seen, false);
    let changes = changes.unwrap();
    assert_eq!((lease, recall), (Lease::Shared, false));
    let inos: Vec<u64> = changes.iter().map(|changed| changed.ino).collect();
    assert_eq!(inos, vec![ROOT_INO, 2, theirs]);
    let root = changes[0].node.as_ref().unwrap().entries.as_ref().unwrap();
    assert_eq!(root.len(), 3);
    assert_eq!(
        changes[1].data,
        file_system::proto::Overwrite::Ranges(vec![(0, 6)])
    );
    assert_eq!(changes[1].node.as_ref().unwrap().attr.size, 15);
    assert_eq!(first.pull(first.head_seq, false).2, Some(Vec::new()));
    assert_eq!(first.pull(u64::MAX, false).2, None);

    // Data that a writer kept back for a file someone else has removed is dropped, not refused.
    second.commit(
        vec![Op::Unlink {
            parent: ROOT_INO,
            name: b"file".to_vec(),
        }],
        false,
    );
    first.commit(
        vec![write(2, 0, b"too late"), write(ours, 0, b"kept")],
        false,
    );
    assert_eq!(first.read(ours, 0, 10), b"kept");
    let changes = first.pull(first.head_seq, false).2.unwrap();
    assert!(
        changes
            .iter()
            .any(|changed| changed.ino == 2 && changed.node.is_none())
    );

    // An API write goes in as one more shared writer, and API reads see every commit. The
    // directory the second writer made is delegated to it: the write waits until it is given up.
    let delegations =
        |server: &Harness| server.json("GET", "/v1/disks/duo", None).1["delegations"].as_u64();
    assert_eq!(delegations(&server), Some(1));
    let started = std::time::Instant::now();
    let (put, recalled) = std::thread::scope(|scope| {
        let api = scope.spawn(|| {
            server
                .http(
                    "PUT",
                    "/v1/disks/duo/file?path=/theirs/api",
                    Some(b"api"),
                    &[],
                )
                .0
        });
        let recalled = second.answer_recall();

        (api.join().unwrap(), recalled)
    });
    assert_eq!((put, recalled), (200, vec![theirs]));
    assert!(started.elapsed() < std::time::Duration::from_secs(1));
    assert_eq!(delegations(&server), Some(0));
    assert_eq!(
        server.http("GET", "/v1/disks/duo/file?path=/ours", None, &[]),
        (200, b"kept".to_vec())
    );
    let api_ino = listed(&server, "duo", "/theirs", "api").0;
    let changes = second.pull(second.head_seq, false).2.unwrap();
    assert!(changes.iter().any(|changed| changed.ino == api_ino));

    // Ten seconds after the other writer left, the one that stayed has the whole lease again.
    second.bye();
    let left = std::time::Instant::now();
    while first.pull(first.head_seq, false).0 != Lease::Whole {
        assert!(left.elapsed() < std::time::Duration::from_secs(15));
        std::thread::sleep(std::time::Duration::from_millis(200));
    }
    let waited = left.elapsed();
    assert!(waited > std::time::Duration::from_secs(9), "{waited:?}");
    let status = server.json("GET", "/v1/disks/duo", None).1;
    assert_eq!(status["lease_holder"].as_str(), Some("mount-a"));

    // A holder that stops answering is passed over after the grace. What it sends later is
    // refused, and it cannot have the whole lease back once someone else changed the tree.
    // An open notification connection of the holder is no sign of life.
    let _first_hears = server.watch(&token, "mount-a");
    let stale_at = first.head_seq;
    let asked = std::time::Instant::now();
    let mut third = server.connect(&token, "mount-c").unwrap();
    let waited = asked.elapsed();
    assert_eq!(third.lease, Lease::Whole);
    assert!(
        waited > std::time::Duration::from_secs(4) && waited < std::time::Duration::from_secs(7),
        "{waited:?}"
    );
    assert_eq!(
        first.commit_error(vec![write(ours, 0, b"stale")]),
        libc::ESTALE
    );
    assert_eq!(first.pull(first.head_seq, false).0, Lease::ReadOnly);
    third.commit(vec![write(ours, 0, b"new!")], true);
    drop(first);
    let back = server
        .connect_at(&token, "mount-a", Some(stale_at))
        .unwrap();
    assert_eq!(back.lease, Lease::ReadOnly);
    assert_eq!(third.read(ours, 0, 10), b"new!");
}

#[test]
fn api_creates_take_the_owner_of_their_parent() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/own?mode=511", None).0, 201);
    let put = |path: &str| {
        server
            .http(
                "PUT",
                &format!("/v1/disks/own/file?path={path}"),
                Some(b"x"),
                &[],
            )
            .0
    };

    // Under a 0777 root every new directory is 0777 too, so a mount user can write in it.
    assert_eq!(put("/open/deep/file"), 200);
    assert_eq!(listed(&server, "own", "/", "open").2, 0o777);
    assert_eq!(
        listed(&server, "own", "/open", "deep"),
        (3, "dir".to_string(), 0o777, 0, 0)
    );
    assert_eq!(
        listed(&server, "own", "/open/deep", "file"),
        (4, "file".to_string(), 0o666, 0, 0)
    );

    // A directory a mount user made hands its owner and mode to what the API puts in it.
    let mut mount = server
        .connect(&server.token("own", true), "mount-a")
        .unwrap();
    mount.commit(
        vec![Op::Create {
            parent: ROOT_INO,
            name: b"team".to_vec(),
            ino: 0,
            kind: Kind::Dir,
            mode: 0o750,
            uid: 1000,
            gid: 2000,
            target: None,
            mtime_ns: 1,
        }],
        true,
    );
    mount.bye();
    assert_eq!(put("/team/sub/file"), 200);
    assert_eq!(
        listed(&server, "own", "/team", "sub"),
        (6, "dir".to_string(), 0o750, 1000, 2000)
    );
    assert_eq!(
        listed(&server, "own", "/team/sub", "file"),
        (7, "file".to_string(), 0o666, 1000, 2000)
    );

    // Values in the request win: the owner for everything it creates, the mode for the file.
    assert_eq!(put("/team/mine/file&uid=7&gid=8&mode=384"), 200);
    assert_eq!(
        listed(&server, "own", "/team", "mine"),
        (8, "dir".to_string(), 0o750, 7, 8)
    );
    assert_eq!(
        listed(&server, "own", "/team/mine", "file"),
        (9, "file".to_string(), 0o600, 7, 8)
    );

    // Writing a file again keeps its owner and mode.
    assert_eq!(put("/team/mine/file"), 200);
    assert_eq!(
        listed(&server, "own", "/team/mine", "file"),
        (9, "file".to_string(), 0o600, 7, 8)
    );
}

#[test]
fn api_renames_files_and_directories() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/moves?mode=511", None).0, 201);
    let put = |path: &str, body: &[u8]| {
        let path = format!("/v1/disks/moves/file?path={path}");
        assert_eq!(server.http("PUT", &path, Some(body), &[]).0, 200);
    };
    let get = |path: &str| {
        server.http(
            "GET",
            &format!("/v1/disks/moves/file?path={path}"),
            None,
            &[],
        )
    };
    let rename = |from: &str, to: &str| {
        server
            .json(
                "POST",
                "/v1/disks/moves/rename",
                Some(serde_json::json!({ "from": from, "to": to })),
            )
            .0
    };
    put("/docs/a.txt&mode=384&uid=1000&gid=1000", b"first");
    put("/docs/b.txt", b"second");
    let moved = listed(&server, "moves", "/docs", "a.txt");

    // A rename a mount is holding the whole lease for waits until the mount has shared it, and
    // the mount then learns of it like any other writer's change.
    let mut mount = server
        .connect(&server.token("moves", true), "mount-a")
        .unwrap();
    assert_eq!(mount.lease, Lease::Whole);
    std::thread::scope(|scope| {
        let renaming = scope.spawn(|| rename("/docs/a.txt", "/docs/c.txt"));
        while !mount.pull(mount.head_seq, false).1 {
            std::thread::sleep(std::time::Duration::from_millis(20));
        }
        assert!(!renaming.is_finished());
        assert_eq!(mount.pull(mount.head_seq, true).0, Lease::Shared);
        assert_eq!(renaming.join().unwrap(), 200);
    });
    let changes = mount.pull(mount.head_seq, false).2.unwrap();
    let docs = listed(&server, "moves", "/", "docs").0;
    let entries = changes
        .iter()
        .find(|changed| changed.ino == docs)
        .and_then(|changed| changed.node.as_ref()?.entries.clone())
        .unwrap();
    assert!(
        entries
            .iter()
            .any(|(name, ino)| name == b"c.txt" && *ino == moved.0)
    );
    assert!(!entries.iter().any(|(name, _)| name == b"a.txt"));

    // The file keeps its inode, mode and owner, and its bytes.
    assert_eq!(listed(&server, "moves", "/docs", "c.txt"), moved);
    assert_eq!(get("/docs/c.txt"), (200, b"first".to_vec()));
    assert_eq!(get("/docs/a.txt").0, 404);

    // A file at the destination is replaced, in the same commit.
    assert_eq!(rename("/docs/c.txt", "/docs/b.txt"), 200);
    assert_eq!(listed(&server, "moves", "/docs", "b.txt"), moved);
    assert_eq!(get("/docs/b.txt"), (200, b"first".to_vec()));
    assert_eq!(get("/docs/c.txt").0, 404);

    // A directory moves with what is in it, and missing directories above the destination are
    // created the way an upload creates them.
    let docs_before = listed(&server, "moves", "/", "docs");
    assert_eq!(rename("/docs", "/archive/2026/docs"), 200);
    assert_eq!(
        listed(&server, "moves", "/archive/2026", "docs"),
        docs_before
    );
    assert_eq!(listed(&server, "moves", "/", "archive").2, 0o777);
    assert_eq!(get("/archive/2026/docs/b.txt"), (200, b"first".to_vec()));
    assert_eq!(get("/docs/b.txt").0, 404);

    // Refusals leave nothing behind: no source, into itself, onto a full directory, a file
    // onto a directory, the root, and names that climb out.
    assert_eq!(rename("/missing", "/new/place/x"), 404);
    assert_eq!(
        server
            .json("GET", "/v1/disks/moves/files?path=/new", None)
            .0,
        404
    );
    assert_eq!(rename("/archive", "/archive/2026/inside"), 400);
    put("/full/keep", b"k");
    assert_eq!(rename("/full", "/archive/2026"), 409);
    assert_eq!(rename("/full/keep", "/archive"), 400);
    assert_eq!(rename("/", "/anywhere"), 400);
    assert_eq!(rename("/full", "/"), 400);
    assert_eq!(rename("/full/keep", "/full/../escape"), 400);
    assert_eq!(rename("/full/keep", "/full/keep"), 200);
    assert_eq!(get("/full/keep"), (200, b"k".to_vec()));
    assert_eq!(
        server
            .json(
                "POST",
                "/v1/disks/missing/rename",
                Some(serde_json::json!({ "from": "/a", "to": "/b" }))
            )
            .0,
        404
    );
    mount.bye();
}

/// Appends through the API land at the end the server has, in one commit each: two appenders
/// never lose each other's bytes, and a mount holding the whole lease shares it first. A mode
/// change leaves the bytes alone.
#[test]
fn api_appends_and_mode_changes() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/logs?mode=511", None).0, 201);
    let append = |query: &str, body: &[u8]| {
        let path = format!("/v1/disks/logs/file?path={query}&append=1");
        let (status, answer) = server.http("POST", &path, Some(body), &[]);

        (
            status,
            serde_json::from_slice::<serde_json::Value>(&answer).unwrap_or_default(),
        )
    };
    let get = |path: &str| {
        server.http(
            "GET",
            &format!("/v1/disks/logs/file?path={path}"),
            None,
            &[],
        )
    };
    let chmod = |query: &str| {
        let path = format!("/v1/disks/logs/file?path={query}");

        server.http("PATCH", &path, None, &[]).0
    };

    // A missing file is refused unless the append may create it, which it does as a PUT would.
    assert_eq!(append("/var/log/app.log", b"lost").0, 404);
    let created = append(
        "/var/log/app.log&create=1&mode=416&uid=1000&gid=1000",
        b"start\n",
    );
    assert_eq!((created.0, created.1["size"].as_u64()), (200, Some(6)));
    let put = "/v1/disks/logs/file?path=/var/log/put.log&mode=416&uid=1000&gid=1000";
    assert_eq!(server.http("PUT", put, Some(b"start\n"), &[]).0, 200);
    let made = listed(&server, "logs", "/var/log", "app.log");
    let like = listed(&server, "logs", "/var/log", "put.log");
    assert_eq!(
        (&made.1, made.2, made.3, made.4),
        (&like.1, like.2, like.3, like.4)
    );
    assert_eq!(made.2, 0o640);
    assert_eq!(append("/var/log", b"x").0, 400);
    assert_eq!(
        server
            .http(
                "POST",
                "/v1/disks/logs/file?path=/var/log/app.log",
                Some(b"x"),
                &[]
            )
            .0,
        400
    );

    // Two appenders at once: every line lands whole, each appender's lines in its order.
    const LINES: usize = 200;
    std::thread::scope(|scope| {
        for writer in ["a", "b"] {
            scope.spawn(move || {
                for line in 0..LINES {
                    let body = format!("{writer}-{line:04}\n");
                    assert_eq!(append("/var/log/app.log", body.as_bytes()).0, 200);
                }
            });
        }
    });
    let (status, body) = get("/var/log/app.log");
    assert_eq!(status, 200);
    let text = String::from_utf8(body).unwrap();
    let lines: Vec<&str> = text.lines().collect();
    assert_eq!(lines.len(), 1 + 2 * LINES, "{text}");
    for writer in ["a", "b"] {
        let own: Vec<String> = lines
            .iter()
            .filter(|line| line.starts_with(writer))
            .map(|line| line.to_string())
            .collect();
        let wanted: Vec<String> = (0..LINES)
            .map(|line| format!("{writer}-{line:04}"))
            .collect();
        assert_eq!(own, wanted);
    }

    // An append while a mount holds the whole lease waits until the mount has shared it.
    let mut mount = server
        .connect(&server.token("logs", true), "mount-a")
        .unwrap();
    assert_eq!(mount.lease, Lease::Whole);
    std::thread::scope(|scope| {
        let appending = scope.spawn(|| append("/var/log/app.log", b"after the recall\n"));
        while !mount.pull(mount.head_seq, false).1 {
            std::thread::sleep(Duration::from_millis(20));
        }
        assert!(!appending.is_finished());
        assert_eq!(mount.pull(mount.head_seq, true).0, Lease::Shared);
        let (status, answer) = appending.join().unwrap();
        assert_eq!(status, 200);
        assert_eq!(answer["size"].as_u64(), Some(text.len() as u64 + 17));
    });
    mount.bye();

    // A mode change touches the mode only.
    let before = get("/var/log/app.log");
    assert_eq!(chmod("/var/log/app.log&mode=384"), 200);
    assert_eq!(listed(&server, "logs", "/var/log", "app.log").2, 0o600);
    assert_eq!(get("/var/log/app.log"), before);
    assert_eq!(chmod("/var/log/missing&mode=384"), 404);
    assert_eq!(chmod("/var/log/app.log"), 400);
    assert_eq!(chmod("/var/log/app.log&mode=65536"), 400);
}

/// A log file that could not be set up after it was created does not block the commits after.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn failed_log_setup_does_not_block_the_next_commit() {
    let server = Harness::start_with_env(&[], &[("FILE_SYSTEM_FAULT", "new-log")]);
    assert_eq!(server.json("PUT", "/v1/disks/logs", None).0, 201);
    let put = |body: &[u8]| {
        server
            .http("PUT", "/v1/disks/logs/file?path=/a.txt", Some(body), &[])
            .0
    };
    assert_eq!(put(b"refused by the fault"), 500);
    assert_eq!(put(b"written after the failure"), 200);
    assert_eq!(
        server.http("GET", "/v1/disks/logs/file?path=/a.txt", None, &[]),
        (200, b"written after the failure".to_vec())
    );
}

/// `file-system serve` warns at startup when its store cannot keep a second server out and when its
/// data dir is in memory.
#[test]
fn serve_warns_about_unsafe_storage() {
    let scratch = tempfile::tempdir().unwrap();
    let memory = Path::new("/dev/shm")
        .exists()
        .then(|| tempfile::tempdir_in("/dev/shm").unwrap());
    let data_dir = memory
        .as_ref()
        .map_or(scratch.path().join("data"), |dir| dir.path().join("data"));
    let mut child = Command::new(env!("CARGO_BIN_EXE_file-system"))
        .args(["serve", "--listen", "127.0.0.1:0", "--admin", "127.0.0.1:0"])
        .arg("--store")
        .arg(format!("file://{}", scratch.path().join("store").display()))
        .arg("--data-dir")
        .arg(&data_dir)
        .env("FILE_SYSTEM_TOKEN_SECRET", TOKEN_SECRET)
        .env("FILE_SYSTEM_ADMIN_SECRET", ADMIN_SECRET)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut serving = String::new();
    BufReader::new(child.stdout.take().unwrap())
        .read_line(&mut serving)
        .unwrap();
    assert!(serving.contains("serving mounts"), "{serving}");
    child.kill().unwrap();
    child.wait().unwrap();
    let mut printed = String::new();
    child
        .stderr
        .take()
        .unwrap()
        .read_to_string(&mut printed)
        .unwrap();
    assert!(printed.contains("warning: --store is file://"), "{printed}");
    assert_eq!(
        printed.contains("warning: --data-dir is in memory"),
        memory.is_some(),
        "{printed}"
    );
}

/// The mount port takes mount tokens only, and `file-system token` mints one issued now.
#[test]
fn mount_port_takes_only_mount_tokens() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/main", None).0, 201);
    let files = token_for("main", Audience::Files, unix_now_ms(), true);
    assert_eq!(server.connect(&files, "mount-a").err(), Some(libc::EACCES));
    assert!(matches!(
        server.watch(&files, "mount-a").listen(),
        Some(Response::Error {
            code: libc::EACCES,
            ..
        })
    ));

    let printed = Command::new(env!("CARGO_BIN_EXE_file-system"))
        .args(["token", "main", "60"])
        .env("FILE_SYSTEM_TOKEN_SECRET", TOKEN_SECRET)
        .output()
        .unwrap();
    let minted = String::from_utf8(printed.stdout)
        .unwrap()
        .trim()
        .to_string();
    let claims = read_claims(&minted).unwrap();
    assert_eq!(claims.aud, Audience::Mount);
    assert!(claims.iat_ms.abs_diff(unix_now_ms()) <= 1000, "{claims:?}");
    assert_eq!(
        server.connect(&minted, "mount-a").unwrap().lease,
        Lease::Whole
    );
}

/// A revocation refuses the disk's tokens issued before it: new connections at once, live
/// writer, reader and notification connections after the token grace, and after a restart too.
/// Other disks and tokens issued from the cut on are not touched, and the cut only moves forward.
#[test]
fn revoked_tokens_are_refused_and_their_connections_end() {
    const TOKEN_GRACE_SECS: u64 = 5;
    let mut server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/one", None).0, 201);
    assert_eq!(server.json("PUT", "/v1/disks/two", None).0, 201);
    let now = unix_now_ms();
    let old = |disk: &str, write: bool| token_for(disk, Audience::Mount, now + 1, write);
    let mut writer = server.connect(&old("one", true), "writer").unwrap();
    let mut reader = server.connect(&old("one", false), "reader").unwrap();
    let mut watcher = server.watch(&old("one", true), "writer");
    let mut other = server.connect(&old("two", false), "other").unwrap();

    let cut = json!({ "before": now + 2 });
    let revoked = server.json("POST", "/v1/disks/one/revoke", Some(cut.clone()));
    let revoked_at = Instant::now();
    assert_eq!(revoked, (200, cut.clone()));
    assert_eq!(
        server.connect(&old("one", false), "late").err(),
        Some(libc::EACCES)
    );
    let at_cut = token_for("one", Audience::Mount, now + 2, false);
    assert!(server.connect(&at_cut, "fresh").is_ok());

    let pull = Request::Pull {
        since: 0,
        release: false,
        flushed: 0,
        released: Vec::new(),
        holding: Vec::new(),
        rules: Vec::new(),
    };
    let writer_end = loop {
        match writer.try_request(&pull) {
            Some(Response::Pulled { .. }) => std::thread::sleep(Duration::from_millis(200)),
            other => break other,
        }
    };
    let writer_after = revoked_at.elapsed();
    let reader_end = reader.listen();
    let watcher_end = loop {
        match watcher.listen() {
            Some(Response::Notify { .. }) => {}
            other => break other,
        }
    };
    let grace = Duration::from_secs(TOKEN_GRACE_SECS);
    assert!(
        (grace - Duration::from_millis(300)..grace + Duration::from_secs(1))
            .contains(&writer_after),
        "the writer was cut {writer_after:?} after the revocation"
    );
    for (who, end) in [
        ("writer", writer_end),
        ("reader", reader_end),
        ("watcher", watcher_end),
    ] {
        assert!(
            matches!(
                &end,
                Some(Response::Error {
                    code: libc::EKEYEXPIRED,
                    ..
                })
            ),
            "{who} got {end:?}"
        );
    }
    assert!(revoked_at.elapsed() < grace + Duration::from_secs(1));
    assert!(matches!(
        other.try_request(&Request::Tree),
        Some(Response::Tree { .. })
    ));
    let (_, kept) = server.json(
        "POST",
        "/v1/disks/one/revoke",
        Some(json!({ "before": now })),
    );
    assert_eq!(kept, cut);

    server.kill();
    server.restart();
    assert_eq!(
        server.connect(&old("one", false), "late").err(),
        Some(libc::EACCES)
    );
    assert!(server.connect(&at_cut, "fresh").is_ok());
    assert!(server.connect(&old("two", false), "other").is_ok());
    eprintln!("the writer was cut {writer_after:?} after the revocation");
}

/// A restore with `save_as` saves the head as that snapshot in the same step: every append
/// acknowledged before the restore is in the saved snapshot. A `save_as` that exists is refused
/// before anything happens.
#[test]
fn restore_saves_the_head_first() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/main", None).0, 201);
    let put = server.http(
        "PUT",
        "/v1/disks/main/file?path=/log.txt",
        Some(b"base\n"),
        &[],
    );
    assert_eq!(put.0, 200);
    let start = Some(json!({ "name": "start" }));
    assert_eq!(
        server.json("POST", "/v1/disks/main/snapshots", start).0,
        201
    );

    let acked: Mutex<Vec<(u64, String)>> = Mutex::new(Vec::new());
    let stop = AtomicBool::new(false);
    let restored = std::thread::scope(|scope| {
        scope.spawn(|| {
            let mut line = 0;
            while !stop.load(Ordering::Relaxed) {
                line += 1;
                let text = format!("line {line}\n");
                let path = "/v1/disks/main/file?path=/log.txt&append=1";
                let (status, body) = server.http("POST", path, Some(text.as_bytes()), &[]);
                assert_eq!(status, 200);
                let answer: serde_json::Value = serde_json::from_slice(&body).unwrap();
                acked
                    .lock()
                    .unwrap()
                    .push((answer["seq"].as_u64().unwrap(), text));
            }
        });
        std::thread::sleep(Duration::from_millis(300));
        let restored = server.json(
            "POST",
            "/v1/disks/main/snapshots/start/restore?save_as=saved",
            None,
        );
        std::thread::sleep(Duration::from_millis(100));
        stop.store(true, Ordering::Relaxed);

        restored
    });
    let (status, answer) = restored;
    assert_eq!(
        (status, &answer["saved_as"]),
        (200, &json!("saved")),
        "{answer}"
    );
    let seq = answer["seq"].as_u64().unwrap();

    let branch = Some(json!({ "new_disk": "check", "from_snapshot": "saved" }));
    assert_eq!(
        server.json("POST", "/v1/disks/main/branches", branch).0,
        201
    );
    let (_, saved) = server.http("GET", "/v1/disks/check/file?path=/log.txt", None, &[]);
    let (_, head) = server.http("GET", "/v1/disks/main/file?path=/log.txt", None, &[]);
    let (saved, head) = (
        String::from_utf8(saved).unwrap(),
        String::from_utf8(head).unwrap(),
    );
    let acked = acked.into_inner().unwrap();
    let before = acked.iter().filter(|(at, _)| *at < seq).count();
    assert!(
        before > 0 && before < acked.len(),
        "{before} of {}",
        acked.len()
    );
    for (at, line) in &acked {
        let (kept_in, other) = match *at < seq {
            true => (&saved, &head),
            false => (&head, &saved),
        };
        assert!(kept_in.contains(line.as_str()), "{line:?} at seq {at}");
        assert!(!other.contains(line.as_str()), "{line:?} at seq {at}");
    }

    let head_seq =
        |server: &Harness| server.json("GET", "/v1/disks/main", None).1["head_seq"].clone();
    let seq_before = head_seq(&server);
    let again = server.json(
        "POST",
        "/v1/disks/main/snapshots/start/restore?save_as=saved",
        None,
    );
    assert_eq!(again, (409, json!({ "error": "snapshot already exists" })));
    assert_eq!(head_seq(&server), seq_before);
    let bad = "/v1/disks/main/snapshots/start/restore?save_as=..";
    assert_eq!(server.json("POST", bad, None).0, 400);
    let (status, answer) = server.json("POST", "/v1/disks/main/snapshots/saved/restore", None);
    assert_eq!((status, &answer["saved_as"]), (200, &json!(null)));
    let (_, now) = server.http("GET", "/v1/disks/main/file?path=/log.txt", None, &[]);
    assert_eq!(String::from_utf8(now).unwrap(), saved);
}

/// A file delete through the API removes a directory only when it is empty.
#[test]
fn api_deletes_only_empty_directories() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/main", None).0, 201);
    let path = "/v1/disks/main/file?path=/dir/a.txt";
    assert_eq!(server.http("PUT", path, Some(b"a"), &[]).0, 200);
    let delete =
        |path: &str| server.json("DELETE", &format!("/v1/disks/main/file?path={path}"), None);

    assert_eq!(
        delete("/dir"),
        (409, json!({ "error": "directory not empty" }))
    );
    assert_eq!(server.http("GET", path, None, &[]), (200, b"a".to_vec()));
    assert_eq!(delete("/dir/a.txt").0, 200);
    assert_eq!(delete("/dir").0, 200);
    assert_eq!(delete("/dir").0, 404);
    assert_eq!(
        server.json("GET", "/v1/disks/main/files?path=/dir", None).0,
        404
    );
}

/// Reads answer with the file's version, writes answer with the version they made, and a write
/// with `if_version` goes through only while the file still has it. A mount's change moves the
/// version too.
#[test]
fn conditional_writes_check_the_file_version() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/cas?mode=511", None).0, 201);
    let call = |method: &str, query: &str, body: Option<&[u8]>| {
        let path = format!("/v1/disks/cas/file?path={query}");
        let (status, answer) = server.http(method, &path, body, &[]);

        (
            status,
            serde_json::from_slice::<serde_json::Value>(&answer).unwrap_or_default(),
        )
    };
    let changed = |version: &serde_json::Value| json!({ "error": "changed", "version": version });
    let header = |path: &str| {
        let (_, got) = versioned(&server, "GET", &format!("/v1/disks/cas/file?path={path}"));
        let (_, head) = versioned(&server, "HEAD", &format!("/v1/disks/cas/file?path={path}"));
        assert_eq!(got, head);

        json!(got)
    };

    let (status, made) = call("PUT", "/a.txt", Some(b"one"));
    assert_eq!(status, 200);
    let v1 = made["version"].clone();
    assert!(v1.is_string(), "{made}");
    assert_eq!(header("/a.txt"), v1);

    let (status, put) = call(
        "PUT",
        &format!("/a.txt&if_version={}", v1.as_str().unwrap()),
        Some(b"two"),
    );
    let v2 = put["version"].clone();
    assert_eq!(status, 200);
    assert!(v2 != v1 && header("/a.txt") == v2);
    let stale = format!("if_version={}", v1.as_str().unwrap());
    assert_eq!(
        call("PUT", &format!("/a.txt&{stale}"), Some(b"three")),
        (412, changed(&v2))
    );
    assert_eq!(
        server
            .http("GET", "/v1/disks/cas/file?path=/a.txt", None, &[])
            .1,
        b"two"
    );

    let current = |version: &serde_json::Value| format!("if_version={}", version.as_str().unwrap());
    assert_eq!(
        call("PATCH", &format!("/a.txt&mode=384&{stale}"), None),
        (412, changed(&v2))
    );
    let (status, chmod) = call("PATCH", &format!("/a.txt&mode=384&{}", current(&v2)), None);
    let v3 = chmod["version"].clone();
    assert_eq!(status, 200);
    assert!(v3 != v2 && header("/a.txt") == v3);

    let append =
        |condition: &str| call("POST", &format!("/a.txt&append=1&{condition}"), Some(b"+"));
    assert_eq!(append(&current(&v2)), (412, changed(&v3)));
    let (status, appended) = append(&current(&v3));
    let v4 = appended["version"].clone();
    assert_eq!((status, appended["size"].as_u64()), (200, Some(4)));
    assert!(v4 != v3 && header("/a.txt") == v4);

    let rename = |condition: &str| {
        let path = format!("/v1/disks/cas/rename?{condition}");
        server.json(
            "POST",
            &path,
            Some(json!({ "from": "/a.txt", "to": "/b.txt" })),
        )
    };
    assert_eq!(rename(&current(&v3)), (412, changed(&v4)));
    let (status, moved) = rename(&current(&v4));
    let v5 = moved["version"].clone();
    assert_eq!(status, 200);
    assert!(v5 != v4 && header("/b.txt") == v5);

    assert_eq!(
        call("DELETE", &format!("/b.txt&{}", current(&v4)), None),
        (412, changed(&v5))
    );
    assert_eq!(
        call("DELETE", &format!("/b.txt&{}", current(&v5)), None).0,
        200
    );
    assert_eq!(
        call("PUT", "/b.txt&if_version=1", Some(b"x")),
        (412, changed(&json!(null)))
    );
    assert_eq!(
        server
            .http("GET", "/v1/disks/cas/file?path=/b.txt", None, &[])
            .0,
        404
    );

    let (_, made) = call("PUT", "/c.txt", Some(b"api"));
    let before = made["version"].clone();
    let mut mount = server
        .connect(&server.token("cas", true), "mount-a")
        .unwrap();
    let ino = listed(&server, "cas", "/", "c.txt").0;
    mount.commit(vec![write(ino, 0, b"MOUNT")], true);
    let after = header("/c.txt");
    assert!(after != before, "{after} {before}");
    assert_eq!(
        call("PUT", &format!("/c.txt&{}", current(&before)), Some(b"x")),
        (412, changed(&after))
    );
    mount.bye();
}

/// From the start of a delete no writable mount may join the disk; once the delete stops short,
/// one may again. The `pause-delete` hook holds the delete for 2 s after its start.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn delete_keeps_new_writers_out_until_it_stops() {
    let server = Harness::start_with_env(&[], &[("FILE_SYSTEM_FAULT", "pause-delete")]);
    assert_eq!(server.json("PUT", "/v1/disks/main", None).0, 201);
    let branch = Some(json!({ "new_disk": "kid" }));
    assert_eq!(
        server.json("POST", "/v1/disks/main/branches", branch).0,
        201
    );

    let (deleted, joined) = std::thread::scope(|scope| {
        let deleting = scope.spawn(|| server.json("DELETE", "/v1/disks/main?purge=1", None));
        std::thread::sleep(Duration::from_millis(500));
        let joined = server.connect(&server.token("main", true), "writer").err();

        (deleting.join().unwrap(), joined)
    });
    assert_eq!(joined, Some(libc::EBUSY));
    assert_eq!(
        deleted,
        (
            409,
            json!({
                "error": "a branch still reads this disk's data: kid",
                "branches": ["kid"],
            })
        )
    );
    let writer = server
        .connect(&server.token("main", true), "writer")
        .unwrap();
    assert_eq!(writer.lease, Lease::Whole);
    assert_eq!(
        server.json("DELETE", "/v1/disks/main?purge=1", None),
        (409, json!({ "error": "a client has the disk mounted" }))
    );
}

/// A failed fsync of the log fences the disk: the commit that waited for it is refused, and so is
/// every later one, although the kernel would let a second fsync succeed, until a restart
/// replays the log. The `sync-data` hook fails the first fsync.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn failed_fsync_fences_the_disk_until_a_restart() {
    let mut server = Harness::start_with_env(&[], &[("FILE_SYSTEM_FAULT", "sync-data")]);
    assert_eq!(server.json("PUT", "/v1/disks/main", None).0, 201);
    let mut writer = server
        .connect(&server.token("main", true), "writer")
        .unwrap();
    let mut commit = |id: u64, name: &str| {
        writer.request(&Request::Commit {
            id: id,
            seen: 0,
            ops: vec![create(ROOT_INO, name, 0, Kind::File)],
            durable: true,
        })
    };
    for (id, name) in [(1, "first"), (2, "second")] {
        let answer = commit(id, name);
        assert!(
            matches!(
                answer,
                Response::Error {
                    code: libc::EIO,
                    ..
                }
            ),
            "{name}: {answer:?}"
        );
    }
    assert_eq!(server.json("GET", "/v1/disks/main", None).1["fenced"], true);
    let put = server.http("PUT", "/v1/disks/main/file?path=/api.txt", Some(b"x"), &[]);
    assert_eq!(put.0, 500);

    server.kill();
    server.restart_with(&[]);
    assert_eq!(
        server.json("GET", "/v1/disks/main", None).1["fenced"],
        false
    );
    let put = server.http("PUT", "/v1/disks/main/file?path=/api.txt", Some(b"x"), &[]);
    assert_eq!(put.0, 200);
}

/// A disk keeps the label it is given, lists it in `GET /v1/disks`, takes a new one when the
/// create is sent again, and still has it after a restart. Bad labels are refused.
#[test]
fn disk_labels_are_kept_and_listed() {
    let mut server = Harness::start(&[]);
    let made = server.json(
        "PUT",
        "/v1/disks/lab",
        Some(json!({ "label": "agent/one/" })),
    );
    assert_eq!(
        (made.0, made.1["label"].as_str()),
        (201, Some("agent/one/"))
    );
    assert_eq!(server.json("PUT", "/v1/disks/bare", None).0, 201);
    let listed = server.json("GET", "/v1/disks", None).1;
    assert_eq!(listed["disks"], json!(["bare", "lab"]));
    assert_eq!(listed["labels"], json!({ "lab": "agent/one/" }));
    let again = server.json("PUT", "/v1/disks/lab", Some(json!({ "label": "renamed" })));
    assert_eq!((again.0, again.1["label"].as_str()), (200, Some("renamed")));
    for bad in ["tab\there", "nul\u{0}", &"x".repeat(256)] {
        let refused = server.json("PUT", "/v1/disks/lab", Some(json!({ "label": bad })));
        assert_eq!(refused.0, 400, "{bad:?}");
    }
    assert_eq!(
        server
            .json(
                "PUT",
                "/v1/disks/lab",
                Some(json!({ "label": "ünïcode ok" }))
            )
            .0,
        200
    );
    server.kill();
    server.restart();
    let listed = server.json("GET", "/v1/disks", None).1;
    assert_eq!(listed["labels"], json!({ "lab": "ünïcode ok" }));
    let status = server.json("GET", "/v1/disks/lab", None).1;
    assert_eq!(status["label"].as_str(), Some("ünïcode ok"));
    assert_eq!(server.json("DELETE", "/v1/disks/lab?purge=1", None).0, 204);
    assert_eq!(server.json("GET", "/v1/disks", None).1["labels"], json!({}));
}

/// The admin API lists the mounts of a disk with their session, address, connect time, lease
/// and what they moved, and who holds which lease; a mount that leaves drops out.
#[test]
fn status_lists_clients_leases_and_io() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/seen", None).0, 201);
    let token = |sub: &str, write: bool| {
        mint_token(
            TOKEN_SECRET.as_bytes(),
            &Claims {
                aud: Audience::Mount,
                disk: "seen".to_string(),
                exp: unix_now() + 600,
                iat_ms: unix_now_ms(),
                write: write,
                sub: Some(sub.to_string()),
                root: None,
                once: false,
                anywhere: false,
            },
        )
    };
    let started = unix_now();
    let mut writer = server.connect(&token("sandbox-a", true), "a").unwrap();
    writer.numbers();
    writer.commit(vec![create(ROOT_INO, "file", 2, Kind::File)], true);
    let mut reader = server.connect(&token("sandbox-b", false), "b").unwrap();
    assert!(reader.read(2, 0, 10).is_empty());

    let clients = |server: &Harness| {
        let (status, body) = server.json("GET", "/v1/disks/seen/clients", None);
        assert_eq!(status, 200, "{body}");
        body["clients"].as_array().unwrap().clone()
    };
    // The bytes of an answer are counted once it is sent, so just after the client has it.
    let limit = Instant::now() + Duration::from_secs(10);
    while clients(&server)[1]["bytes_out"] == 0 && Instant::now() < limit {
        std::thread::sleep(Duration::from_millis(10));
    }
    let listed = clients(&server);
    assert_eq!(listed.len(), 2, "{listed:?}");
    let (a, b) = (&listed[0], &listed[1]);
    assert_eq!(a["client"], "sandbox-a/a");
    assert_eq!(a["sub"], "sandbox-a");
    assert_eq!(a["lease"], "whole");
    assert_eq!(a["write"], true);
    assert_eq!(a["commits"], 2);
    assert_eq!(b["client"], "ro:sandbox-b/b");
    assert_eq!(b["sub"], "sandbox-b");
    assert_eq!(b["lease"], "read-only");
    assert_eq!(b["write"], false);
    for client in [a, b] {
        assert_eq!(client["address"], "127.0.0.1");
        let at = client["connected_at"].as_u64().unwrap();
        assert!(at >= started && at <= unix_now(), "{client}");
        assert!(client["bytes_in"].as_u64().unwrap() > 0, "{client}");
        assert!(client["bytes_out"].as_u64().unwrap() > 0, "{client}");
    }
    let before = (
        a["requests"].as_u64().unwrap(),
        a["bytes_in"].as_u64().unwrap(),
    );
    writer.commit(vec![write(2, 0, &[7u8; 4096])], true);
    let after = &clients(&server)[0];
    assert_eq!(after["commits"], 3);
    assert_eq!(after["requests"].as_u64().unwrap(), before.0 + 1);
    assert!(after["bytes_in"].as_u64().unwrap() >= before.1 + 4096);

    let (status, leases) = server.json("GET", "/v1/disks/seen/leases", None);
    assert_eq!(status, 200);
    assert_eq!(leases["whole"], "sandbox-a/a");
    assert_eq!(
        leases["writers"],
        json!([{ "client": "sandbox-a/a", "connected": true }])
    );
    assert_eq!(leases["delegations"], json!([]));

    reader.bye();
    let deadline = Instant::now() + Duration::from_secs(5);
    while clients(&server).len() != 1 {
        assert!(
            Instant::now() < deadline,
            "the closed mount is still listed"
        );
        std::thread::sleep(Duration::from_millis(20));
    }
    assert_eq!(clients(&server)[0]["client"], "sandbox-a/a");
    let release = |client: &str| {
        let body = json!({ "client": client });
        server
            .json("POST", "/v1/disks/seen/leases/release", Some(body))
            .0
    };
    assert_eq!(release("nobody"), 404);
    assert_eq!(release("sandbox-a/a"), 200);
    assert_eq!(clients(&server)[0]["lease"], "read-only");
    assert_eq!(
        writer.commit_error(vec![write(2, 0, b"late")]),
        libc::ESTALE
    );
    let (lease, _, _) = writer.pull(writer.head_seq, false);
    assert_eq!(lease, Lease::ReadOnly);
    assert_eq!(server.json("GET", "/v1/disks/missing/clients", None).0, 404);
}

#[test]
fn pulls_carry_the_entries_of_listed_directories_only() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/lazy", None).0, 201);
    let mut writer = server
        .connect(&server.token("lazy", true), "writer")
        .unwrap();
    let mut ops = vec![
        create(ROOT_INO, "small", 2, Kind::Dir),
        create(ROOT_INO, "big", 3, Kind::Dir),
    ];
    ops.extend((0..50_001).map(|n| create(3, &format!("f{n}"), 10 + n, Kind::File)));
    writer.numbers();
    writer.commit(ops, false);
    let reader_token = server.token("lazy", false);
    let mut lazy = server.connect(&reader_token, "lazy").unwrap();
    let mut eager = server.connect(&reader_token, "eager").unwrap();
    let wanted = vec![(ROOT_INO, true), (2, true), (3, true)];
    let Response::Nodes { nodes, .. } = lazy.request(&Request::Nodes { inos: wanted }) else {
        panic!("nodes refused");
    };
    let sent: Vec<bool> = nodes
        .iter()
        .map(|node| node.as_ref().unwrap().entries.is_some())
        .collect();
    assert_eq!(sent, [true, true, false], "the big one is listed by pages");
    let since = lazy.head_seq;
    let first = writer.numbers().0;
    writer.commit(
        vec![
            create(ROOT_INO, "file", first, Kind::File),
            create(2, "inner", first + 1, Kind::File),
            create(3, "more", first + 2, Kind::File),
        ],
        false,
    );

    let entries = |changes: Option<Vec<file_system::proto::Changed>>| -> Vec<(u64, bool)> {
        let changed = changes.unwrap().into_iter().filter_map(|change| {
            let node = change.node?;
            (node.attr.kind == Kind::Dir).then_some((change.ino, node.entries.is_some()))
        });

        changed.collect()
    };
    let (_, _, changes) = lazy.pull(since, false);
    assert_eq!(entries(changes), [(ROOT_INO, true), (2, true), (3, false)]);
    let (_, _, changes) = eager.pull(since, false);
    assert_eq!(
        entries(changes),
        [(ROOT_INO, true), (2, true), (3, true)],
        "a mount that never listed gets every directory's entries, as before lazy mounts"
    );
    let mut other = server.connect(&reader_token, "other").unwrap();
    other.request(&Request::List {
        dir: 2,
        after: None,
    });
    let (_, _, changes) = other.pull(since, false);
    assert_eq!(entries(changes), [(ROOT_INO, false), (2, true), (3, false)]);
}

/// With `--sse-kms-key` every put to an `s3://` store asks for SSE-KMS with that key. Without
/// it puts carry no encryption header, so the bucket default applies. `file://` refuses it.
#[test]
fn store_puts_carry_sse_kms() {
    for key in [Some("alias/file-system-test"), None] {
        let s3 = FakeS3::start();
        let env = s3.env();
        let env: Vec<(&str, &str)> = env
            .iter()
            .map(|(name, value)| (*name, value.as_str()))
            .collect();
        let extra = key.map_or(Vec::new(), |key| vec!["--sse-kms-key", key]);
        let server = Harness::start_at("s3://bucket/prefix", &extra, &env);
        let made = server.json("PUT", "/v1/disks/kms", Some(json!({ "label": "kms" })));
        assert_eq!(made.0, 201, "{}", made.1);
        let mut client = server.connect(&server.token("kms", true), "kms").unwrap();
        client.numbers();
        client.commit(
            vec![
                create(ROOT_INO, "file", 2, Kind::File),
                write(2, 0, b"at rest"),
            ],
            true,
        );
        client.bye();
        server.wait_uploaded("kms");
        let snapshot = server.json(
            "POST",
            "/v1/disks/kms/snapshots",
            Some(json!({ "name": "s1" })),
        );
        assert_eq!(snapshot.0, 201, "{}", snapshot.1);
        server.wait_uploaded("kms");
        let puts: Vec<_> = s3
            .requests()
            .into_iter()
            .filter(|request| request.method == "PUT")
            .collect();
        for kind in ["/owner", "/label", "/seg/", "/snap/s1"] {
            let keys: Vec<&str> = puts.iter().map(|put| put.key.as_str()).collect();
            assert!(
                keys.iter().any(|key| key.contains(kind)),
                "no {kind} put in {keys:?}"
            );
        }
        for put in &puts {
            let header = |name: &str| put.headers.get(name).map(String::as_str);
            assert_eq!(
                header("x-amz-server-side-encryption"),
                key.map(|_| "aws:kms"),
                "{}",
                put.key
            );
            assert_eq!(
                header("x-amz-server-side-encryption-aws-kms-key-id"),
                key,
                "{}",
                put.key
            );
        }
    }
    let scratch = tempfile::tempdir().unwrap();
    let refused = Command::new(env!("CARGO_BIN_EXE_file-system"))
        .args(["serve", "--listen", "127.0.0.1:0", "--admin", "127.0.0.1:0"])
        .arg("--store")
        .arg(format!("file://{}", scratch.path().join("store").display()))
        .arg("--data-dir")
        .arg(scratch.path().join("data"))
        .args(["--sse-kms-key", "alias/file-system-test"])
        .env("FILE_SYSTEM_TOKEN_SECRET", TOKEN_SECRET)
        .env("FILE_SYSTEM_ADMIN_SECRET", ADMIN_SECRET)
        .output()
        .unwrap();
    assert!(!refused.status.success());
    let printed = String::from_utf8_lossy(&refused.stderr);
    assert!(
        printed.contains("--sse-kms-key needs an s3:// store"),
        "{printed}"
    );
}

/// `POST /v1/disks/{id}/prefetch` on a server that lost its data dir brings a file's segments
/// back from the store without a mount: reads after it ask the store for nothing.
#[test]
fn prefetch_warms_segments_without_a_mount() {
    let s3 = FakeS3::start();
    let env = s3.env();
    let env: Vec<(&str, &str)> = env
        .iter()
        .map(|(name, value)| (*name, value.as_str()))
        .collect();
    let mut server = Harness::start_at("s3://bucket/prefix", &["--checkpoint-secs", "1"], &env);
    assert_eq!(server.json("PUT", "/v1/disks/warm", None).0, 201);
    let mut client = server
        .connect(&server.token("warm", true), "writer")
        .unwrap();
    let body: Vec<u8> = (0..3_000_001u32).map(|at| (at % 253) as u8).collect();
    let made = vec![
        create(ROOT_INO, "file", 2, Kind::File),
        write(2, 0, &body),
        create(ROOT_INO, "tick", 3, Kind::File),
    ];
    client.numbers();
    client.commit(made, true);
    server.wait_uploaded("warm");
    let horizon = || server.json("GET", "/v1/disks/warm", None).1["gc_horizon"].as_u64();
    while horizon() < Some(1) {
        client.commit(vec![write(3, 0, b"tick")], true);
        server.wait_uploaded("warm");
        std::thread::sleep(Duration::from_millis(400));
    }
    client.bye();
    server.kill();
    std::fs::remove_dir_all(&server.data_dir).unwrap();
    server.restart();
    assert_eq!(server.json("GET", "/v1/disks/warm", None).0, 200);
    let segment_gets = || {
        let gets = s3.requests().into_iter();
        gets.filter(|request| request.method == "GET" && request.key.contains("/seg/"))
            .count()
    };

    let before = segment_gets();
    let ranges = json!({"ranges": [{"path": "/file"}, {"path": "/file", "offset": 2_999_000, "length": 10_000}, {"path": "/missing"}]});
    let (status, answer) = server.json("POST", "/v1/disks/warm/prefetch", Some(ranges));
    assert_eq!(status, 200, "{answer}");
    let range = |index: usize| {
        let range = &answer["ranges"][index];
        (
            range["found"].as_bool(),
            range["bytes_requested"].as_u64(),
            range["bytes_warmed"].as_u64(),
        )
    };
    assert_eq!(range(0), (Some(true), Some(3_000_001), Some(3_000_001)));
    assert_eq!(range(1), (Some(true), Some(1_001), Some(1_001)));
    assert_eq!(range(2), (Some(false), Some(0), Some(0)));
    let warmed = segment_gets();
    assert!(warmed > before, "the prefetch asked the store for nothing");

    let mut reader = server
        .connect(&server.token("warm", false), "reader")
        .unwrap();
    let mut read = Vec::new();
    while read.len() < body.len() {
        read.extend(reader.read(2, read.len() as u64, 1 << 20));
    }
    assert!(read == body);
    assert_eq!(
        segment_gets(),
        warmed,
        "a read after the prefetch went to the store"
    );
    let too_many: Vec<_> = (0..1001).map(|_| json!({"path": "/file"})).collect();
    let status = server
        .json(
            "POST",
            "/v1/disks/warm/prefetch",
            Some(json!({"ranges": too_many})),
        )
        .0;
    assert_eq!(status, 413);
}

/// The active log is zeroed ahead of its records, so a durable commit overwrites zeros instead
/// of growing the file. After a crash recovery stops at the zeros and cuts them off.
#[test]
fn log_is_zeroed_ahead_and_recovery_cuts_the_zeros() {
    let mut server = Harness::start(&["--upload-delay-ms", "600000"]);
    assert_eq!(server.json("PUT", "/v1/disks/zero", None).0, 201);
    let mut client = server.connect(&server.token("zero", true), "m").unwrap();
    client.numbers();
    let seq = client.commit(
        vec![create(ROOT_INO, "f", 2, Kind::File), write(2, 0, b"kept")],
        true,
    );
    let wal = server.data_dir.join("disks/zero/wal");
    let log = || {
        let entry = std::fs::read_dir(&wal).unwrap().next().unwrap().unwrap();
        std::fs::read(entry.path()).unwrap()
    };
    let bytes = log();
    assert!(bytes.len() >= 128 << 10, "only {} bytes", bytes.len());
    let zeros = bytes.iter().rev().take_while(|byte| **byte == 0).count();
    assert!(zeros >= 64 << 10, "only {zeros} zero bytes at the end");
    server.kill();
    server.restart();
    let mut client = server.connect(&server.token("zero", true), "m").unwrap();
    assert_eq!(client.head_seq, seq);
    assert_eq!(client.read(2, 0, 100), b"kept");
    assert_eq!(log().len(), bytes.len() - zeros);
}

/// A `Reader` connection reads file data with the mount's token and nothing else: it holds no
/// lease and is no mount in the disk's list.
#[test]
fn a_reader_connection_only_reads() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/rd", None).0, 201);
    let token = server.token("rd", true);
    let mut writer = server.connect(&token, "m").unwrap();
    writer.numbers();
    writer.commit(
        vec![create(ROOT_INO, "f", 2, Kind::File), write(2, 0, b"data")],
        true,
    );
    let mut raw = server.raw();
    let reader = Request::Reader {
        token: token,
        client_id: "m".to_string(),
        identity: None,
    };
    write_frame(&mut raw, &Greeting::new(&reader)).unwrap();
    assert!(matches!(
        read_frame::<Response>(&mut raw).unwrap(),
        Response::Welcome {
            lease: Lease::ReadOnly,
            ..
        }
    ));
    let read = Request::Read {
        ino: 2,
        offset: 0,
        len: 10,
    };
    write_frame(&mut raw, &read).unwrap();
    assert!(
        matches!(read_frame::<Response>(&mut raw).unwrap(), Response::Data { data } if data == b"data")
    );
    write_frame(&mut raw, &Request::Tree).unwrap();
    assert!(matches!(
        read_frame::<Response>(&mut raw).unwrap(),
        Response::Error {
            code: libc::EPROTO,
            ..
        }
    ));
    let clients = server.json("GET", "/v1/disks/rd/clients", None).1;
    assert_eq!(
        clients["clients"].as_array().map(Vec::len),
        Some(1),
        "{clients}"
    );
    let leases = server.json("GET", "/v1/disks/rd/leases", None).1;
    assert_eq!(
        leases["writers"].as_array().map(Vec::len),
        Some(1),
        "{leases}"
    );
}

/// A token confined to `/jail` reaches nothing outside it: the mount's root inode is `/jail`,
/// the outside directory and its file are unknown by number, and no rename, exchange, link,
/// create, unlink or write reaches out of the root. A root with `..`, a missing one and a file are
/// refused at connect. Inside, everything works.
#[test]
fn subdir_token_cannot_reach_parent() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/sub", None).0, 201);
    let mut setup = server.connect(&server.token("sub", true), "setup").unwrap();
    setup.numbers();
    setup.commit(
        vec![
            create(ROOT_INO, "outside", 2, Kind::Dir),
            create(2, "secret", 3, Kind::File),
            write(3, 0, b"secret"),
            create(ROOT_INO, "jail", 4, Kind::Dir),
            create(4, "in", 5, Kind::File),
            write(5, 0, b"inside"),
        ],
        true,
    );
    setup.bye();
    let confined = |root: &str| {
        let now = unix_now();
        let claims = Claims {
            aud: Audience::Mount,
            disk: "sub".to_string(),
            exp: now + 600,
            iat_ms: unix_now_ms(),
            write: true,
            sub: None,
            root: Some(root.to_string()),
            once: false,
            anywhere: false,
        };
        mint_token(TOKEN_SECRET.as_bytes(), &claims)
    };
    for (root, code) in [
        ("/jail/../outside", libc::EINVAL),
        ("jail", libc::EINVAL),
        ("/nope", libc::ENOENT),
        ("/jail/in", libc::ENOTDIR),
    ] {
        assert_eq!(
            server.connect(&confined(root), "x").err(),
            Some(code),
            "{root}"
        );
    }
    let mut jail = server.connect(&confined("/jail"), "m").unwrap();
    let tree = jail.tree();
    let mut inos: Vec<u64> = tree.iter().map(|node| node.attr.ino).collect();
    inos.sort();
    assert_eq!(inos, [ROOT_INO, 5]);
    let root = find(&tree, ROOT_INO).unwrap();
    assert_eq!(root.entries, Some(vec![(b"in".to_vec(), 5)]));
    let nodes = Request::Nodes {
        inos: vec![(2, true), (3, false), (5, false)],
    };
    match jail.request(&nodes) {
        Response::Nodes { nodes, .. } => {
            assert!(nodes[0].is_none() && nodes[1].is_none() && nodes[2].is_some())
        }
        other => panic!("{other:?}"),
    }
    let read = Request::Read {
        ino: 3,
        offset: 0,
        len: 10,
    };
    assert!(matches!(
        jail.request(&read),
        Response::Error {
            code: libc::ENOENT,
            ..
        }
    ));
    assert_eq!(jail.read(5, 0, 10), b"inside");
    let out = |parent, name: &str| Op::Rename {
        parent: ROOT_INO,
        name: b"in".to_vec(),
        new_parent: parent,
        new_name: name.as_bytes().to_vec(),
    };
    let link = |parent: u64, ino: u64| Op::Link {
        parent: parent,
        name: b"l".to_vec(),
        ino: ino,
    };
    let swap_out = Op::Exchange {
        parent: ROOT_INO,
        name: b"in".to_vec(),
        new_parent: 2,
        new_name: b"secret".to_vec(),
    };
    for op in [
        out(2, "in"),
        swap_out,
        link(2, 5),
        link(ROOT_INO, 3),
        create(2, "new", 20, Kind::File),
        Op::Unlink {
            parent: 2,
            name: b"secret".to_vec(),
        },
        write(3, 0, b"x"),
    ] {
        assert_eq!(jail.commit_error(vec![op.clone()]), libc::EACCES, "{op:?}");
    }
    let made = jail.numbers().0;
    jail.commit(
        vec![
            create(ROOT_INO, "made", made, Kind::Dir),
            create(made, "file", made + 1, Kind::File),
            out(made, "moved"),
        ],
        true,
    );
    jail.bye();
    let mut setup = server.connect(&server.token("sub", true), "setup").unwrap();
    let tree = setup.tree();
    let jail_node = find(&tree, 4).unwrap();
    assert_eq!(jail_node.entries, Some(vec![(b"made".to_vec(), made)]));
    assert_eq!(setup.read(3, 0, 10), b"secret");
    let made = find(&tree, made).unwrap();
    let mut names: Vec<Vec<u8>> = made
        .entries
        .clone()
        .unwrap()
        .into_iter()
        .map(|(name, _)| name)
        .collect();
    names.sort();
    assert_eq!(names, [b"file".to_vec(), b"moved".to_vec()]);
}

/// `at=<checkpoint>` reads and lists a file as the checkpoint holds it; an unknown checkpoint
/// answers 404.
#[test]
fn read_at_checkpoint_sees_old_bytes() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/main", None).0, 201);
    let put = |body: &[u8]| server.http("PUT", "/v1/disks/main/file?path=/a.txt", Some(body), &[]);
    assert_eq!(put(b"old bytes").0, 200);
    let v1 = Some(json!({ "name": "v1" }));
    assert_eq!(server.json("POST", "/v1/disks/main/snapshots", v1).0, 201);
    assert_eq!(put(b"new, longer bytes").0, 200);

    let read = |query: &str| {
        server.http(
            "GET",
            &format!("/v1/disks/main/file?path=/a.txt{query}"),
            None,
            &[],
        )
    };
    assert_eq!(read(""), (200, b"new, longer bytes".to_vec()));
    assert_eq!(read("&at=v1"), (200, b"old bytes".to_vec()));
    assert_eq!(read("&at=head"), (200, b"new, longer bytes".to_vec()));
    assert_eq!(read("&at=nope").0, 404);
    assert_eq!(read("&at=..").0, 400);
    let (status, listing) = server.json("GET", "/v1/disks/main/files?path=/&at=v1", None);
    assert_eq!(status, 200);
    assert_eq!(listing["files"][0]["size"], 9, "{listing}");
}

/// A rename is one `renamed` entry with where it came from; a chmod alone is `changed` with
/// `metadata` only; `max_keys` and `cursor` walk the list a page at a time.
#[test]
fn diff_reports_rename_and_metadata_only_change() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/main", None).0, 201);
    let put = |path: &str, body: &[u8]| {
        let url = format!("/v1/disks/main/file?path={path}");
        assert_eq!(server.http("PUT", &url, Some(body), &[]).0, 200);
    };
    put("/a.txt", b"moves");
    put("/run.sh", b"echo hi\n");
    put("/edit.txt", b"one");
    let v1 = Some(json!({ "name": "v1" }));
    assert_eq!(server.json("POST", "/v1/disks/main/snapshots", v1).0, 201);
    let moved = Some(json!({ "from": "/a.txt", "to": "/b.txt" }));
    assert_eq!(server.json("POST", "/v1/disks/main/rename", moved).0, 200);
    let chmod = "/v1/disks/main/file?path=/run.sh&mode=493";
    assert_eq!(server.http("PATCH", chmod, None, &[]).0, 200);
    put("/edit.txt", b"two");

    let (status, diff) = server.json("GET", "/v1/disks/main/diff?from=v1", None);
    assert_eq!(status, 200, "{diff}");
    let changes = diff["changes"].as_array().unwrap();
    assert_eq!(changes.len(), 3, "{diff}");
    assert_eq!(
        (
            &changes[0]["path"],
            &changes[0]["change"],
            &changes[0]["from"]
        ),
        (&json!("/b.txt"), &json!("renamed"), &json!("/a.txt"))
    );
    assert_eq!(changes[1]["path"], "/edit.txt");
    assert_eq!(changes[1]["changed"], json!(["data"]));
    assert_eq!(
        (&changes[2]["path"], &changes[2]["changed"]),
        (&json!("/run.sh"), &json!(["metadata"]))
    );
    assert_eq!(
        (&changes[2]["old"]["mode"], &changes[2]["new"]["mode"]),
        (&json!(0o644), &json!(0o755))
    );

    let mut walked = Vec::new();
    let mut cursor = String::new();
    loop {
        let url = format!("/v1/disks/main/diff?from=v1&max_keys=1{cursor}");
        let (status, page) = server.json("GET", &url, None);
        assert_eq!(status, 200, "{page}");
        assert_eq!(page["changes"].as_array().unwrap().len(), 1, "{page}");
        walked.push(page["changes"][0]["path"].as_str().unwrap().to_string());
        match page["next_cursor"].as_str() {
            Some(next) => cursor = format!("&cursor={next}"),
            None => break,
        }
    }
    assert_eq!(walked, ["/b.txt", "/edit.txt", "/run.sh"]);
    let (status, _) = server.json("GET", "/v1/disks/main/diff?from=v1&path=/run.sh", None);
    assert_eq!(status, 200);
    let (_, only) = server.json("GET", "/v1/disks/main/diff?from=v1&path=/run.sh", None);
    assert_eq!(only["changes"].as_array().unwrap().len(), 1, "{only}");
    let (status, _) = server.json("GET", "/v1/disks/main/diff?from=v1&max_keys=0", None);
    assert_eq!(status, 400);
}

/// The patch of a diff turns a copy of the old tree into the new one with `git apply`: an edit,
/// a new file, a removal, a rename and a chmod.
#[test]
fn diff_patch_applies_with_git_apply() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/main", None).0, 201);
    let put = |path: &str, body: &[u8]| {
        let url = format!("/v1/disks/main/file?path={}", path.replace(' ', "%20"));
        assert_eq!(server.http("PUT", &url, Some(body), &[]).0, 200);
    };
    let old = [
        ("src/lib.rs", "fn a() {}\nfn b() {}\nfn c() {}\n"),
        ("gone.txt", "bye\n"),
        ("old name.txt", "same\n"),
        ("run.sh", "echo hi\n"),
        ("no-newline.txt", "last"),
    ];
    for (path, body) in old {
        put(&format!("/{path}"), body.as_bytes());
    }
    let v1 = Some(json!({ "name": "v1" }));
    assert_eq!(server.json("POST", "/v1/disks/main/snapshots", v1).0, 201);
    put("/src/lib.rs", b"fn a() {}\nfn bee() {}\nfn c() {}\n");
    put("/new.txt", b"hello\n");
    put("/no-newline.txt", b"last, still");
    assert_eq!(
        server
            .http("DELETE", "/v1/disks/main/file?path=/gone.txt", None, &[])
            .0,
        200
    );
    let moved = Some(json!({ "from": "/old name.txt", "to": "/new name.txt" }));
    assert_eq!(server.json("POST", "/v1/disks/main/rename", moved).0, 200);
    let chmod = "/v1/disks/main/file?path=/run.sh&mode=493";
    assert_eq!(server.http("PATCH", chmod, None, &[]).0, 200);

    let (status, patch) = server.http("GET", "/v1/disks/main/diff?from=v1&format=patch", None, &[]);
    assert_eq!(status, 200);
    let tree = tempfile::tempdir().unwrap();
    for (path, body) in old {
        let file = tree.path().join(path);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(&file, body).unwrap();
    }
    let script = tree.path().join("run.sh");
    let mut mode = std::fs::metadata(&script).unwrap().permissions();
    std::os::unix::fs::PermissionsExt::set_mode(&mut mode, 0o644);
    std::fs::set_permissions(&script, mode).unwrap();
    let patch_file = tree.path().join("changes.patch");
    std::fs::write(&patch_file, &patch).unwrap();
    let applied = Command::new("git")
        .args(["apply", "--exclude=changes.patch", "changes.patch"])
        .current_dir(tree.path())
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&patch);
    assert!(
        applied.status.success(),
        "{}\n{text}",
        String::from_utf8_lossy(&applied.stderr)
    );
    std::fs::remove_file(&patch_file).unwrap();
    let read = |path: &str| std::fs::read_to_string(tree.path().join(path)).unwrap();
    assert_eq!(read("src/lib.rs"), "fn a() {}\nfn bee() {}\nfn c() {}\n");
    assert_eq!(read("new.txt"), "hello\n");
    assert_eq!(read("new name.txt"), "same\n");
    assert_eq!(read("no-newline.txt"), "last, still");
    assert!(!tree.path().join("gone.txt").exists());
    assert!(!tree.path().join("old name.txt").exists());
    let mode = std::fs::metadata(&script).unwrap().permissions();
    assert_ne!(
        std::os::unix::fs::PermissionsExt::mode(&mode) & 0o100,
        0,
        "{text}"
    );
}

/// The archive of a disk is a tar stream with modes, owners and symlink targets; at a
/// checkpoint it holds the bytes the checkpoint has, and `prefix` keeps one directory.
#[test]
fn archive_streams_tar_of_snapshot() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/main?mode=493", None).0, 201);
    let mut client = server
        .connect(&server.token("main", true), "mount-a")
        .unwrap();
    client.numbers();
    client.commit(
        vec![
            create(ROOT_INO, "docs", 2, Kind::Dir),
            create(2, "readme", 3, Kind::File),
            write(3, 0, b"read me\n"),
            create(ROOT_INO, "shortcut", 4, Kind::Symlink),
        ],
        true,
    );
    drop(client);
    let put = |path: &str, body: &[u8]| {
        let url = format!("/v1/disks/main/file?path={path}");
        assert_eq!(server.http("PUT", &url, Some(body), &[]).0, 200);
    };
    put("/a.txt", b"first");
    put("/bin/tool&mode=493", b"#!/bin/sh\n");
    let v1 = Some(json!({ "name": "v1" }));
    assert_eq!(server.json("POST", "/v1/disks/main/snapshots", v1).0, 201);
    put("/a.txt", b"second version");

    let dir = tempfile::tempdir().unwrap();
    let tar = |query: &str, name: &str, args: &[&str]| {
        let (status, body) =
            server.http("GET", &format!("/v1/disks/main/archive{query}"), None, &[]);
        assert_eq!(status, 200);
        let file = dir.path().join(name);
        std::fs::write(&file, body).unwrap();
        let out = Command::new("tar")
            .arg("-f")
            .arg(&file)
            .args(args)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    let listing = tar("", "live.tar", &["-tv"]);
    let line = |name: &str| {
        listing
            .lines()
            .find(|line| line.split_whitespace().nth(5) == Some(name))
            .unwrap_or_else(|| panic!("no {name} in:\n{listing}"))
            .to_string()
    };
    assert!(line("bin/tool").starts_with("-rwxr-xr-x"), "{listing}");
    assert!(line("a.txt").starts_with("-rw-r--r--"), "{listing}");
    assert!(line("docs/").starts_with("drw"), "{listing}");
    assert!(
        line("shortcut").starts_with('l') && line("shortcut").ends_with("-> docs/readme"),
        "{listing}"
    );
    assert!(line("docs/readme").contains("1000/1000"), "{listing}");
    assert_eq!(tar("", "live2.tar", &["-xO", "a.txt"]), "second version");
    assert_eq!(tar("?at=v1", "v1.tar", &["-xO", "a.txt"]), "first");
    assert_eq!(
        tar("?at=v1", "v1b.tar", &["-xO", "docs/readme"]),
        "read me\n"
    );
    let only = tar("?prefix=/bin", "bin.tar", &["-t"]);
    assert_eq!(only, "bin/\nbin/tool\n");
    let (status, _) = server.http("GET", "/v1/disks/main/archive?at=nope", None, &[]);
    assert_eq!(status, 404);
}

/// A token with every claim spelled out, valid for ten minutes.
fn token_with(disk: &str, sub: Option<&str>, once: bool, anywhere: bool) -> String {
    mint_token(
        TOKEN_SECRET.as_bytes(),
        &Claims {
            aud: Audience::Mount,
            disk: disk.to_string(),
            exp: unix_now() + 600,
            iat_ms: unix_now_ms(),
            write: true,
            sub: sub.map(str::to_string),
            root: None,
            once: once,
            anywhere: anywhere,
        },
    )
}

/// An immutable disk lets mounts in read-only and refuses changes from them and the file API,
/// after a restart too; set mutable again, writes go through.
#[test]
fn immutable_disk_mounts_read_only_and_refuses_api_writes() {
    let mut server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/main", None).0, 201);
    let put = |server: &Harness| {
        server
            .http(
                "PUT",
                "/v1/disks/main/file?path=/a.txt",
                Some(b"bytes"),
                &[],
            )
            .0
    };
    assert_eq!(put(&server), 200);
    let mut writer = server
        .connect(&server.token("main", true), "writer")
        .unwrap();
    assert_eq!(writer.lease, Lease::Whole);
    let flushed = std::thread::scope(|scope| {
        let changing = scope.spawn(|| {
            let body = Some(json!({ "immutable": true }));
            server.json("PATCH", "/v1/disks/main", body)
        });
        writer.answer_flush();

        changing.join().unwrap()
    });
    assert_eq!(
        (flushed.0, &flushed.1["immutable"]),
        (200, &json!(true)),
        "{}",
        flushed.1
    );
    assert_ne!(
        writer.commit_error(vec![create(ROOT_INO, "late", 3, Kind::File)]),
        0
    );
    drop(writer);

    for round in ["before a restart", "after a restart"] {
        let mut reader = server
            .connect(&server.token("main", true), "later")
            .unwrap();
        assert_eq!(reader.lease, Lease::ReadOnly, "{round}");
        assert_ne!(
            reader.commit_error(vec![create(ROOT_INO, "new", 0, Kind::File)]),
            0
        );
        assert_eq!(reader.read(2, 0, 5), b"bytes", "{round}");
        assert_eq!(put(&server), 403, "{round}");
        assert_eq!(
            server.json("GET", "/v1/disks/main", None).1["immutable"],
            true
        );
        drop(reader);
        server.restart();
    }
    let body = Some(json!({ "immutable": false }));
    assert_eq!(server.json("PATCH", "/v1/disks/main", body).0, 200);
    assert_eq!(put(&server), 200);
    assert_eq!(
        server
            .connect(&server.token("main", true), "again")
            .unwrap()
            .lease,
        Lease::Whole
    );
}

/// A one-use token mounts once: the mount that used it may connect again, another is
/// refused, also after a restart.
#[test]
fn one_use_token_mounts_once() {
    let mut server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/main", None).0, 201);
    let once = token_with("main", Some("sandbox-1"), true, false);
    let first = server.connect(&once, "first-mount").unwrap();
    assert_eq!(first.lease, Lease::Whole);
    drop(first);
    assert!(
        server.connect(&once, "first-mount").is_ok(),
        "its own mount comes back"
    );
    assert_eq!(
        server.connect(&once, "second-mount").err(),
        Some(libc::EACCES)
    );
    let (_, status) = server.json("GET", "/v1/disks/main", None);
    assert_eq!(
        status["consumed"]["sandbox-1"]["client"], "first-mount",
        "{status}"
    );
    server.restart();
    assert_eq!(
        server.connect(&once, "second-mount").err(),
        Some(libc::EACCES)
    );
    assert!(server.connect(&once, "first-mount").is_ok());
    let no_session = token_with("main", None, true, false);
    assert_eq!(server.connect(&no_session, "any").err(), Some(libc::EINVAL));
}

/// A mount from outside the disk's allowlist is refused unless its token says `anywhere`, and
/// a live one outside a new list is dropped at once.
#[test]
fn mount_from_outside_allowlist_is_refused() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/main", None).0, 201);
    let mut live = server.connect(&server.token("main", true), "live").unwrap();
    let set = |list: serde_json::Value| {
        server.json(
            "PUT",
            "/v1/disks/main/network",
            Some(json!({ "allowed_ips": list })),
        )
    };
    assert_eq!(set(json!(["not a network"])).0, 400);
    let (status, answer) = set(json!(["10.0.0.0/8", "192.168.1.7"]));
    assert_eq!(
        (status, &answer["allowed_ips"]),
        (200, &json!(["10.0.0.0/8", "192.168.1.7/32"]))
    );
    let dropped = Instant::now();
    while let Some(Response::Usage(_)) = live.try_request(&Request::Usage) {
        assert!(
            dropped.elapsed() < Duration::from_secs(1),
            "the live mount stayed"
        );
        std::thread::sleep(Duration::from_millis(20));
    }
    assert_eq!(
        server.connect(&server.token("main", true), "outside").err(),
        Some(libc::EACCES)
    );
    let sandbox = token_with("main", None, false, true);
    assert!(server.connect(&sandbox, "sandbox").is_ok());
    assert_eq!(set(json!(["127.0.0.0/8"])).0, 200);
    assert!(
        server
            .connect(&server.token("main", true), "inside")
            .is_ok()
    );
    assert_eq!(set(json!([])).0, 200);
    assert_eq!(
        server.json("GET", "/v1/disks/main/network", None).1,
        json!({ "allowed_ips": [] })
    );
}

/// A client older than `--min-client-version`, or one that does not say its version, is
/// refused with a message that says to upgrade.
#[test]
fn old_client_is_refused_with_upgrade_message() {
    let server = Harness::start(&["--min-client-version", "0.2.0"]);
    assert_eq!(server.json("PUT", "/v1/disks/main", None).0, 201);
    let hello = |version: &str| {
        let mut stream = server.raw();
        let request = Request::Hello {
            token: server.token("main", true),
            client_id: "versioned".to_string(),
            identity: None,
            resume_at: None,
            delegated: Vec::new(),
            mode: file_system::proto::WriteMode::Auto,
            rules: Vec::new(),
            run: 0,
        };
        let mut greeting = Greeting::new(&request);
        greeting.version = version;
        write_frame(&mut stream, &greeting).unwrap();
        read_frame::<Response>(&mut stream).unwrap()
    };
    for version in ["", "0.1.9", "junk"] {
        let Response::Error { message, .. } = hello(version) else {
            panic!("{version:?} was let in");
        };
        assert!(
            message.contains("no longer supported") && message.contains("0.2.0"),
            "{message}"
        );
    }
    assert!(matches!(hello("0.2.0"), Response::Welcome { .. }));
    assert!(matches!(hello("1.0.0"), Response::Welcome { .. }));
}

/// A caller that asks for something this server does not know hears so, by name, and nothing is done: a
/// condition that was dropped would let through what it was there to stop.
#[test]
fn what_the_server_does_not_know_is_refused() {
    let server = Harness::start(&[]);
    let bucket = tempfile::tempdir().unwrap();
    let store = format!("file://{}", bucket.path().display());
    assert_eq!(server.json("PUT", "/v1/disks/d", None).0, 201);
    for (path, body) in [("/a", "one"), ("/b", "two")] {
        let path = format!("/v1/disks/d/file?path={path}");
        assert_eq!(server.http("PUT", &path, Some(body.as_bytes()), &[]).0, 200);
    }
    let made = server.json(
        "POST",
        "/v1/disks/d/snapshots",
        Some(json!({ "name": "s" })),
    );
    assert_eq!(made.0, 201, "{}", made.1);
    let before = server.json("GET", "/v1/disks/d", None).1;

    let refused = |method: &str, path: &str, body: Option<Value>| {
        let (status, answer) = server.json(method, path, body);
        let why = answer["error"].as_str().unwrap_or_default();
        assert!(
            status == 400 && why.contains("`new_rule`"),
            "{method} {path}: {status} {answer}"
        );
    };
    let queries = [
        ("GET", ""),
        ("PUT", "/new"),
        ("GET", "/d"),
        ("DELETE", "/d"),
        ("DELETE", "/d?purge=1"),
        ("GET", "/d/archive"),
        ("GET", "/d/changes?since=0"),
        ("GET", "/d/clients"),
        ("GET", "/d/delegations"),
        ("DELETE", "/d/delegations?path=/"),
        ("GET", "/d/diff?from=s"),
        ("GET", "/d/file?path=/a"),
        ("PUT", "/d/file?path=/a"),
        ("POST", "/d/file?path=/a&append=1"),
        ("PATCH", "/d/file?path=/a&mode=384"),
        ("DELETE", "/d/file?path=/a"),
        ("GET", "/d/files?path=/"),
        ("POST", "/d/gc"),
        ("GET", "/d/leases"),
        ("POST", "/d/relist"),
        ("DELETE", "/d/s3-keys/x"),
        ("GET", "/d/snapshots"),
        ("DELETE", "/d/snapshots/s"),
        ("POST", "/d/snapshots/s/restore"),
        ("POST", "/d/undelete"),
    ];
    for (method, path) in queries {
        let sign = if path.contains('?') { '&' } else { '?' };
        refused(method, &format!("/v1/disks{path}{sign}new_rule=1"), None);
    }
    // One that the call beside it knows is as unknown here.
    let other = server.json("PATCH", "/v1/disks/d/file?path=/a&mode=384&uid=1", None);
    assert_eq!(other.0, 400, "{}", other.1);

    let plain = json!({ "store": store });
    let bodies = [
        ("PATCH", "/d", json!({ "immutable": true })),
        ("PUT", "/new", json!({ "label": "l" })),
        (
            "PUT",
            "/new",
            json!({ "limits": { "bytes": 1, "new_rule": 1 } }),
        ),
        (
            "PUT",
            "/new",
            json!({ "plain": { "store": store, "new_rule": 1 } }),
        ),
        (
            "PUT",
            "/new",
            json!({ "plain": { "store": store, "credentials": { "new_rule": 1 } } }),
        ),
        ("PUT", "/d/credentials", plain),
        ("POST", "/d/branches", json!({ "new_disk": "new" })),
        ("POST", "/d/exclude", json!({ "add": ["x/"] })),
        (
            "POST",
            "/d/grep",
            json!({ "directory": "", "pattern": "x" }),
        ),
        ("POST", "/d/leases/release", json!({ "client": "c" })),
        (
            "PUT",
            "/d/network",
            json!({ "allowed_ips": ["10.0.0.0/8"] }),
        ),
        ("POST", "/d/prefetch", json!({ "ranges": [] })),
        (
            "POST",
            "/d/prefetch",
            json!({ "ranges": [{ "path": "/a", "new_rule": 1 }] }),
        ),
        ("PUT", "/d/principals", json!({ "principals": [] })),
        (
            "PUT",
            "/d/principals",
            json!({ "principals": [{ "type": "aws", "arn": "a", "new_rule": 1 }] }),
        ),
        ("POST", "/d/rename", json!({ "from": "/a", "to": "/b" })),
        ("POST", "/d/revoke", json!({ "sub": "s" })),
        ("POST", "/d/s3-keys", json!({ "read_only": true })),
        ("POST", "/d/snapshots", json!({ "name": "t" })),
    ];
    for (method, path, mut body) in bodies {
        if !body.to_string().contains("new_rule") {
            body["new_rule"] = json!(1);
        }
        refused(method, &format!("/v1/disks{path}"), Some(body));
    }

    let after = server.json("GET", "/v1/disks/d", None).1;
    for what in ["head_seq", "identity", "revoked", "immutable"] {
        assert_eq!(after[what], before[what], "{what}");
    }
    let listed = server.json("GET", "/v1/disks", None).1;
    assert_eq!(listed["disks"], json!(["d"]), "{listed}");
    assert_eq!(listed["trash"], json!({}), "{listed}");
    let read = server.http("GET", "/v1/disks/d/file?path=/b", None, &[]);
    assert_eq!(read, (200, b"two".to_vec()));
}

/// A key made read-only is read-only whether or not the request says that its body is JSON.
#[test]
fn a_key_request_without_a_content_type_counts() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/d", None).0, 201);
    let octets = [("Content-Type", "application/octet-stream")];
    for headers in [&[][..], &octets[..]] {
        let body = br#"{"read_only": true}"#;
        let made = server.http("POST", "/v1/disks/d/s3-keys", Some(body), headers);
        let key: Value = serde_json::from_slice(&made.1).unwrap();
        assert_eq!(
            (made.0, &key["read_only"]),
            (200, &json!(true)),
            "{headers:?}"
        );
    }
}

/// A mount of another protocol revision is told so in words. One from before there were revisions
/// hears that its session is revoked, which ends it, as it takes nothing else for an end.
#[test]
fn another_protocol_revision_is_refused_in_words() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/main", None).0, 201);
    let request = Request::Hello {
        token: server.token("main", true),
        client_id: "m".to_string(),
        identity: None,
        resume_at: None,
        delegated: Vec::new(),
        mode: file_system::proto::WriteMode::Auto,
        rules: Vec::new(),
        run: 0,
    };
    let refusal = |mut stream: std::net::TcpStream| match read_frame(&mut stream).unwrap() {
        Response::Error { code, message } => (code, message),
        other => panic!("{other:?}"),
    };
    let mut old = server.raw();
    write_frame(&mut old, &(&request, "0.1.0")).unwrap();
    let (code, message) = refusal(old);
    assert_eq!(code, REVOKED_FOR_GOOD);
    assert!(message.contains("mount again"), "{message}");
    for (protocol, todo) in [(1, "mount again"), (PROTOCOL + 1, "upgrade the server")] {
        let mut stream = server.raw();
        let mut greeting = Greeting::new(&request);
        greeting.protocol = protocol;
        write_frame(&mut stream, &greeting).unwrap();
        let (code, message) = refusal(stream);
        assert_eq!(code, libc::EPROTO);
        assert!(message.contains(todo), "{message}");
    }
}

/// A client older than `--warn-client-version` gets in with a warning after its `Welcome`,
/// which an older client reading only the `Welcome` never sees.
#[test]
fn deprecated_client_is_warned() {
    let server = Harness::start(&["--warn-client-version", "0.2.0"]);
    assert_eq!(server.json("PUT", "/v1/disks/main", None).0, 201);
    let hello = |version: &str| {
        let mut stream = server.raw();
        let request = Request::Hello {
            token: server.token("main", true),
            client_id: format!("client-{}", version.replace('.', "-")),
            identity: None,
            resume_at: None,
            delegated: Vec::new(),
            mode: file_system::proto::WriteMode::Auto,
            rules: Vec::new(),
            run: 0,
        };
        let mut greeting = Greeting::new(&request);
        greeting.version = version;
        write_frame(&mut stream, &greeting).unwrap();
        read_frame_and::<Response, String>(&mut stream).unwrap()
    };
    let (welcome, warning) = hello("0.1.0");
    assert!(matches!(welcome, Response::Welcome { .. }));
    assert!(
        warning.is_some_and(|warning| warning.contains("deprecated") && warning.contains("0.2.0"))
    );
    assert_eq!(hello("0.2.0").1, None);
    assert!(server.connect(&server.token("main", true), "old").is_ok());
}

/// Extended attributes ride commits: `XATTR_CREATE` and `XATTR_REPLACE` are checked, a full
/// inode is refused, and they come back after a restart, in a diff, and as a checkpoint held
/// them after a restore.
#[test]
fn xattrs_survive_restart_and_restore() {
    let mut server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/main", None).0, 201);
    let set = |name: &str, value: &[u8], flags: u32| Op::SetXattr {
        ino: 2,
        name: name.as_bytes().to_vec(),
        value: value.to_vec(),
        flags: flags,
    };
    let xattrs = |server: &Harness| {
        let mut reader = server.connect(&server.token("main", false), "r").unwrap();
        let answer = reader.request(&Request::Xattrs { ino: 2 });
        reader.bye();
        match answer {
            Response::Xattrs { xattrs } => xattrs
                .into_iter()
                .map(|(name, value)| (String::from_utf8(name).unwrap(), value))
                .collect::<Vec<_>>(),
            other => panic!("{other:?}"),
        }
    };
    let pair = |name: &str, value: &[u8]| (name.to_string(), value.to_vec());
    let mut writer = server.connect(&server.token("main", true), "w").unwrap();
    writer.numbers();
    writer.commit(
        vec![create(ROOT_INO, "f", 2, Kind::File), set("user.a", b"1", 0)],
        true,
    );
    assert_eq!(
        writer.commit_error(vec![set("user.a", b"2", 1)]),
        libc::EEXIST
    );
    assert_eq!(
        writer.commit_error(vec![set("user.b", b"2", 2)]),
        libc::ENODATA
    );
    let missing = Op::RemoveXattr {
        ino: 2,
        name: b"user.none".to_vec(),
    };
    assert_eq!(writer.commit_error(vec![missing]), libc::ENODATA);
    let big = vec![7u8; 70_000];
    assert_eq!(
        writer.commit_error(vec![set("user.big", &big, 0)]),
        libc::ENOSPC
    );
    writer.bye();
    assert_eq!(xattrs(&server), [pair("user.a", b"1")]);
    let body = Some(json!({ "name": "s1" }));
    assert_eq!(server.json("POST", "/v1/disks/main/snapshots", body).0, 201);

    let mut writer = server.connect(&server.token("main", true), "w").unwrap();
    writer.commit(vec![set("user.a", b"2", 2), set("user.b", b"x", 0)], true);
    writer.bye();
    server.restart();
    assert_eq!(
        xattrs(&server),
        [pair("user.a", b"2"), pair("user.b", b"x")]
    );
    let (_, diff) = server.json("GET", "/v1/disks/main/diff?from=s1", None);
    assert_eq!(diff["changes"][0]["path"], "/f");
    assert_eq!(diff["changes"][0]["changed"], json!(["xattrs"]));
    let restored = server.json("POST", "/v1/disks/main/snapshots/s1/restore", None);
    assert_eq!(restored.0, 200);
    assert_eq!(xattrs(&server), [pair("user.a", b"1")]);
    server.restart();
    assert_eq!(xattrs(&server), [pair("user.a", b"1")]);
}

/// With `ack: store` a durable commit is answered once the store holds it: after the server and
/// its whole data dir are gone, a fresh server on the same store has the file. A disk with the
/// default local ack, whose upload is held back, loses it the same way.
#[test]
fn store_ack_survives_losing_the_data_dir() {
    let mut server = Harness::start(&[]);
    let created = server.json("PUT", "/v1/disks/main", Some(json!({ "ack": "store" })));
    assert_eq!((created.0, &created.1["ack"]), (201, &json!("store")));
    assert_eq!(server.json("PUT", "/v1/disks/local", None).0, 201);
    server.wait_uploaded("local");
    server.kill();
    server.restart_with(&["--upload-delay-ms", "600000", "--checkpoint-secs", "600"]);
    for disk in ["main", "local"] {
        let path = format!("/v1/disks/{disk}/file?path=/kept.txt");
        assert_eq!(server.http("PUT", &path, Some(b"acknowledged"), &[]).0, 200);
    }
    let (_, status) = server.json("GET", "/v1/disks/main", None);
    assert_eq!(status["uploaded_seq"], status["head_seq"], "{status}");
    server.kill();
    std::fs::remove_dir_all(&server.data_dir).unwrap();
    server.restart();
    assert_eq!(
        server.http("GET", "/v1/disks/main/file?path=/kept.txt", None, &[]),
        (200, b"acknowledged".to_vec())
    );
    assert_eq!(
        server
            .http("GET", "/v1/disks/local/file?path=/kept.txt", None, &[])
            .0,
        404
    );
}

/// Only the request that makes a disk says when it acknowledges. An old one sent again, and a second
/// create at the same time, change nothing and hear what is in force; `PATCH` changes it.
#[test]
fn a_create_sets_the_ack_of_a_new_disk_alone() {
    let server = Harness::start(&[]);
    let put = |disk: &str, ack: &str| {
        let body = json!({ "ack": ack });
        let (status, made) = server.json("PUT", &format!("/v1/disks/{disk}"), Some(body));

        (status, made["ack"].as_str().unwrap_or_default().to_string())
    };
    for (first, second) in [("store", "local"), ("local", "store")] {
        assert_eq!(put(first, first), (201, first.to_string()));
        assert_eq!(put(first, second), (200, first.to_string()));
        let path = format!("/v1/disks/{first}");
        assert_eq!(server.json("GET", &path, None).1["ack"], first);
        let changed = server.json("PATCH", &path, Some(json!({ "ack": second })));
        assert_eq!((changed.0, &changed.1["ack"]), (200, &json!(second)));
        assert_eq!(put(first, first), (200, second.to_string()));
        // An answer to a create that says nothing of it shows the one in force too.
        let quiet = server.json("PUT", &path, None);
        assert_eq!((quiet.0, &quiet.1["ack"]), (200, &json!(second)));
    }
    let quiet = server.json("PUT", "/v1/disks/quiet", None);
    assert_eq!((quiet.0, &quiet.1["ack"]), (201, &json!("local")));
    let bucket = tempfile::tempdir().unwrap();
    let plain = json!({ "plain": { "store": format!("file://{}", bucket.path().display()) } });
    for status in [201, 200] {
        let made = server.json("PUT", "/v1/disks/plain", Some(plain.clone()));
        assert_eq!((made.0, &made.1["ack"]), (status, &json!("local")));
    }
    for round in 0..8 {
        let disk = format!("both-{round}");
        let answers: Vec<(&str, (u16, String))> = std::thread::scope(|scope| {
            let asked = ["store", "local", "store", "local"]
                .map(|ack| (ack, scope.spawn(|| put(&disk, ack))));

            asked.map(|(ack, made)| (ack, made.join().unwrap())).into()
        });
        let made: Vec<&str> = answers
            .iter()
            .filter(|(_, (status, _))| *status == 201)
            .map(|(ack, _)| *ack)
            .collect();
        assert_eq!(made.len(), 1, "{answers:?}");
        assert!(
            answers.iter().all(|(_, (_, ack))| ack == made[0]),
            "{answers:?}"
        );
    }
}

/// A server that ends right after it made a disk with `ack: store` made it so: the request sent again finds
/// the disk there and changes nothing.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn a_disk_cut_off_as_it_was_made_has_its_ack() {
    let mut server = Harness::start_with_env(&[], &[("FILE_SYSTEM_FAULT", "crash-after-create")]);
    let body = json!({ "ack": "store" });
    server.ask_and_hang_up("PUT", "/v1/disks/main", &body);
    let started = Instant::now();
    while !server.exited() {
        assert!(started.elapsed() < Duration::from_secs(10));
        std::thread::sleep(Duration::from_millis(20));
    }
    server.restart_with_env(&[]);
    let again = server.json("PUT", "/v1/disks/main", Some(body));
    assert_eq!((again.0, &again.1["ack"]), (200, &json!("store")));
}

/// Switching a live disk between the two rules loses nothing that was acknowledged by either: the server
/// is killed right after the switch is answered, and goes on with its store alone after the one to
/// `store`.
#[test]
fn a_switch_of_ack_keeps_what_was_acknowledged() {
    let mut server = Harness::start(&["--upload-delay-ms", "600000"]);
    assert_eq!(server.json("PUT", "/v1/disks/main", None).0, 201);
    let put = |server: &Harness, name: &str| {
        let path = format!("/v1/disks/main/file?path=/{name}");
        assert_eq!(server.http("PUT", &path, Some(name.as_bytes()), &[]).0, 200);
    };
    let switch = |server: &Harness, ack: &str| {
        let body = json!({ "ack": ack });
        assert_eq!(server.json("PATCH", "/v1/disks/main", Some(body)).0, 200);
    };
    let has = |server: &Harness, names: &[&str]| {
        for name in names {
            let path = format!("/v1/disks/main/file?path=/{name}");
            let read = server.http("GET", &path, None, &[]);
            assert_eq!(read, (200, name.as_bytes().to_vec()), "{name}");
        }
    };
    put(&server, "local");
    switch(&server, "store");
    server.kill();
    std::fs::remove_dir_all(&server.data_dir).unwrap();
    server.restart();
    has(&server, &["local"]);
    put(&server, "stored");
    switch(&server, "local");
    server.kill();
    std::fs::remove_dir_all(&server.data_dir).unwrap();
    server.restart();
    has(&server, &["local", "stored"]);
    put(&server, "local again");
    server.kill();
    server.restart();
    has(&server, &["local", "stored", "local again"]);
}

/// A switch to `ack: store` that was cut off is not answered when it is made again, until the store has
/// what was acknowledged before the first.
#[test]
fn a_switch_made_again_waits_for_the_store() {
    use std::os::unix::fs::PermissionsExt;
    let mut server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/main", None).0, 201);
    let put = "/v1/disks/main/file?path=/a";
    assert_eq!(server.http("PUT", put, Some(b"one"), &[]).0, 200);
    server.wait_uploaded("main");
    assert_eq!(server.http("PUT", put, Some(b"two"), &[]).0, 200);
    let store = std::path::PathBuf::from(server.store.strip_prefix("file://").unwrap());
    let segments = store.join("disks/main/seg");
    let allow = |mode| {
        std::fs::set_permissions(&segments, std::fs::Permissions::from_mode(mode)).unwrap();
    };
    allow(0o555);
    let to_store = json!({ "ack": "store" });
    server.ask_and_hang_up("PATCH", "/v1/disks/main", &to_store);
    let started = Instant::now();
    while server.json("GET", "/v1/disks/main", None).1["ack"] != "store" {
        assert!(started.elapsed() < Duration::from_secs(10));
        std::thread::sleep(Duration::from_millis(20));
    }
    server.kill();
    server.restart();
    std::thread::scope(|scope| {
        let again = scope.spawn(|| server.json("PATCH", "/v1/disks/main", Some(to_store.clone())));
        std::thread::sleep(Duration::from_secs(2));
        let early = again.is_finished();
        allow(0o755);
        assert_eq!(again.join().unwrap().0, 200);
        assert!(!early, "answered while the store had not taken the commit");
    });
    server.kill();
    std::fs::remove_dir_all(&server.data_dir).unwrap();
    server.restart();
    assert_eq!(server.http("GET", put, None, &[]), (200, b"two".to_vec()));
}

/// Another server takes the disk over while an upload that began under `ack: local` is under way: the
/// switch to `store` is not answered ok, for the commit in it is in nobody's history. The
/// `pause-segment` hook holds the upload before its put.
#[test]
fn a_switch_after_a_takeover_is_refused() {
    let hold = [("FILE_SYSTEM_FAULT", "pause-segment")];
    let first = Harness::start_with_env(&["--upload-delay-ms", "1"], &hold);
    assert_eq!(first.json("PUT", "/v1/disks/main", None).0, 201);
    let path = "/v1/disks/main/file?path=/a";
    assert_eq!(first.http("PUT", path, Some(b"kept here"), &[]).0, 200);
    std::thread::sleep(Duration::from_millis(500));
    let second = Harness::start_at(&first.store, &[], &[]);
    assert_eq!(second.http("GET", path, None, &[]).0, 404);
    let switched = first.json("PATCH", "/v1/disks/main", Some(json!({ "ack": "store" })));
    assert_eq!(second.http("GET", path, None, &[]).0, 404);
    assert_ne!(switched.0, 200, "{}", switched.1);
}

/// Ten writers that wait for the store share its puts: with a bucket 90 ms away their durable writes take
/// a few round trips, not ten each.
#[test]
fn writers_that_wait_for_the_store_share_its_puts() {
    const WRITERS: usize = 10;
    const WRITES: usize = 5;
    let s3 = common::s3::FakeS3::start();
    let env = s3.env();
    let env: Vec<(&str, &str)> = env.iter().map(|(name, at)| (*name, at.as_str())).collect();
    let server = Harness::start_at("s3://bucket/disks", &["--upload-delay-ms", "600000"], &env);
    let body = json!({ "ack": "store" });
    assert_eq!(server.json("PUT", "/v1/disks/main", Some(body)).0, 201);
    let put = |writer: usize, write: usize| {
        let path = format!("/v1/disks/main/file?path=/{writer}-{write}");
        assert_eq!(server.http("PUT", &path, Some(b"x"), &[]).0, 200);
    };
    s3.delay(Duration::from_millis(90));
    let timed = |writers: usize| {
        let before = s3.requests().len();
        let started = Instant::now();
        std::thread::scope(|scope| {
            for writer in 0..writers {
                scope.spawn(move || (0..WRITES).for_each(|write| put(writers + writer, write)));
            }
        });
        let asked = s3.requests().split_off(before);
        let puts = asked
            .iter()
            .filter(|request| request.method == "PUT" && request.key.contains("/seg/"))
            .count();

        (started.elapsed().as_millis() as usize / WRITES, puts)
    };
    let (alone_ms, alone_puts) = timed(1);
    let (together_ms, together_puts) = timed(WRITERS);
    println!(
        "1 writer: {alone_ms} ms a write, {alone_puts} puts for {WRITES} writes; {WRITERS} writers: \
         {together_ms} ms a write, {together_puts} puts for {} writes",
        WRITERS * WRITES
    );
    assert_eq!(alone_puts, WRITES);
    assert!(together_puts <= 3 * WRITES, "{together_puts} puts");
    assert!(together_ms <= 3 * alone_ms, "{together_ms} ms a write");
}

/// Two servers on one store: once the second opened a disk with `ack: store`, the first
/// acknowledges no more commits of it, and a third server on the store alone has every
/// commit that was acknowledged and none that was refused.
#[test]
fn store_ack_two_servers_never_both_commit() {
    let mut first = Harness::start(&["--upload-delay-ms", "600000"]);
    assert_eq!(
        first
            .json("PUT", "/v1/disks/main", Some(json!({ "ack": "store" })))
            .0,
        201
    );
    let put = |server: &Harness, name: &str| {
        let path = format!("/v1/disks/main/file?path=/{name}");
        server.http("PUT", &path, Some(name.as_bytes()), &[]).0
    };
    assert_eq!(put(&first, "one.txt"), 200);
    let mut second = Harness::start_at(&first.store, &["--upload-delay-ms", "600000"], &[]);
    assert_eq!(put(&second, "two.txt"), 200);
    assert_ne!(put(&first, "refused.txt"), 200);
    assert_eq!(put(&second, "three.txt"), 200);
    first.kill();
    second.kill();
    let third = Harness::start_at(&first.store, &[], &[]);
    let read = |name: &str| {
        let path = format!("/v1/disks/main/file?path=/{name}");
        third.http("GET", &path, None, &[])
    };
    for name in ["one.txt", "two.txt", "three.txt"] {
        assert_eq!(read(name), (200, name.as_bytes().to_vec()));
    }
    assert_eq!(read("refused.txt").0, 404);
}

/// The server never gives an inode number out twice, whatever it loses: the power of its machine again
/// and again, its whole data dir, or the disk to another server; also for a disk that its store does
/// not have yet, a branch, one whose files are a bucket's, and one that is restored in between.
#[test]
fn an_inode_number_is_never_given_out_twice() {
    let bucket = tempfile::tempdir().unwrap();
    let plain = json!({ "plain": { "store": format!("file://{}", bucket.path().display()) } });
    let mut server = Harness::start(&["--upload-delay-ms", "600000"]);
    for (disk, body) in [("main", None), ("new", None), ("own", Some(plain))] {
        let path = format!("/v1/disks/{disk}?mode=511");
        assert_eq!(server.json("PUT", &path, body).0, 201);
    }
    let mut given: HashMap<&str, Vec<u64>> = HashMap::new();
    let mut give = |server: &Harness, disk: &'static str, run: usize| {
        let mut client = server
            .connect(&server.token(disk, true), &format!("m{run}"))
            .unwrap_or_else(|code| panic!("{disk} {run}: {code}"));
        let mut made: Vec<u64> = (0..3)
            .map(|file| client.commit_create(ROOT_INO, &format!("{run}-{file}"), Kind::File))
            .collect();
        let answer = client.request(&Request::Commit {
            id: client.last_commit + 1,
            seen: client.head_seq,
            ops: vec![Op::Numbers],
            durable: false,
        });
        let Response::Committed {
            inos: Some((first, end)),
            ..
        } = answer
        else {
            panic!("{answer:?}");
        };
        made.extend([first, end - 1]);
        client.bye();
        let before = given.entry(disk).or_default();
        let above = before.last().copied().unwrap_or(ROOT_INO);
        assert!(made.is_sorted_by(|a, b| a < b), "{disk} {run}: {made:?}");
        assert!(made[0] > above, "{disk} {run}: {made:?} after {before:?}");
        before.extend(made);
    };
    give(&server, "main", 0);
    let flushed = server.json(
        "POST",
        "/v1/disks/main/snapshots",
        Some(json!({ "name": "one" })),
    );
    assert_eq!(flushed.0, 201, "{}", flushed.1);
    let branch = json!({ "new_disk": "branch", "from_snapshot": "one" });
    let branched = server.json("POST", "/v1/disks/main/branches", Some(branch));
    assert_eq!(branched.0, 201, "{}", branched.1);
    let copy = tempfile::tempdir().unwrap();
    for run in 1..4 {
        for disk in ["main", "new", "own", "branch"] {
            // Opens it, which is as far as the machine's disk gets in this run.
            assert_eq!(
                server
                    .json("GET", &format!("/v1/disks/{disk}/files?path=/"), None)
                    .0,
                200
            );
        }
        let kept = copy.path().join(run.to_string());
        let copied = |from: &Path, to: &Path| {
            let done = Command::new("cp").arg("-a").args([from, to]).status();
            assert!(done.unwrap().success());
        };
        copied(&server.data_dir, &kept);
        for disk in ["main", "new", "own", "branch"] {
            give(&server, disk, run);
        }
        server.kill();
        std::fs::remove_dir_all(&server.data_dir).unwrap();
        copied(&kept, &server.data_dir);
        server.restart();
    }
    server.kill();
    server.restart_with(&["--upload-delay-ms", "50"]);
    give(&server, "main", 4);
    server.wait_uploaded("main");
    server.kill();
    server.restart_with(&["--upload-delay-ms", "600000"]);
    let restored = server.json("POST", "/v1/disks/main/snapshots/one/restore", None);
    assert_eq!(restored.0, 200, "{}", restored.1);
    give(&server, "main", 5);
    let other = Harness::start_at(&server.store, &["--upload-delay-ms", "600000"], &[]);
    give(&other, "main", 6);
    server.kill();
    std::fs::remove_dir_all(&server.data_dir).unwrap();
    server.restart();
    give(&server, "main", 7);
}

/// Asks for `count` ranges of inode numbers, again when the server has none at the moment. The end of the
/// last one.
fn take_ranges(client: &mut Client, count: u64) -> u64 {
    let mut last = 0;
    let mut short = 0;
    for id in 1..=count {
        let numbers = Request::Commit {
            id: id,
            seen: client.head_seq,
            ops: vec![Op::Numbers],
            durable: false,
        };
        last = loop {
            match client.request(&numbers) {
                Response::Committed {
                    inos: Some((first, end)),
                    ..
                } => {
                    assert!(first >= last, "{first} after {last}");
                    break end;
                }
                Response::Error {
                    code: libc::EAGAIN, ..
                } => {
                    short += 1;
                    assert!(short < 1_000, "no numbers any more after {last}");
                    std::thread::sleep(Duration::from_millis(10));
                }
                other => panic!("{other:?}"),
            }
        };
    }

    last
}

/// The numbers go on past the first mark, and the marks after it hold as well.
#[test]
fn inode_numbers_go_on_past_a_mark() {
    let mut server = Harness::start(&["--upload-delay-ms", "50"]);
    assert_eq!(server.json("PUT", "/v1/disks/main", None).0, 201);
    let mut client = server.connect(&server.token("main", true), "m").unwrap();
    let last = take_ranges(&mut client, 9_000);
    assert!(last > 2 << 28, "{last}");
    server.kill();
    std::fs::remove_dir_all(&server.data_dir).unwrap();
    server.restart();
    let mut client = server.connect(&server.token("main", true), "m2").unwrap();
    assert!(client.commit_create(ROOT_INO, "next", Kind::File) >= last);
}

/// F5: a new disk that cannot be put in the store yet has inode numbers past the first mark as well.
#[test]
fn f5_a_new_disk_gets_numbers_while_the_store_is_down() {
    use std::os::unix::fs::PermissionsExt;
    let server = Harness::start(&["--upload-delay-ms", "50"]);
    let Some(store) = server.store.strip_prefix("file://") else {
        return;
    };
    if unsafe { libc::geteuid() } == 0 {
        return;
    }
    let up = |mode| {
        std::fs::set_permissions(store, std::fs::Permissions::from_mode(mode)).unwrap();
    };
    up(0o500);
    assert_eq!(server.json("PUT", "/v1/disks/main", None).0, 201);
    let mut client = server.connect(&server.token("main", true), "m").unwrap();
    let last = take_ranges(&mut client, 5_000);
    assert!(last > 1 << 28, "{last}");
    assert!(!PathBuf::from(store).join("disks/main/owner").exists());
    up(0o700);
    server.wait_uploaded("main");
}

/// H2: a mount never loses the inode numbers set aside for it to others, however many they take, and takes
/// none but those itself.
#[test]
fn h2_others_use_up_nobodys_inode_numbers() {
    let server = Harness::start(&["--upload-delay-ms", "50"]);
    assert_eq!(server.json("PUT", "/v1/disks/main", None).0, 201);
    let token = server.token("main", true);
    let mut mine = server.connect(&token, "mine").unwrap();
    let first = mine.numbers().0;
    mine.bye();
    let mut other = server.connect(&token, "other").unwrap();
    for _ in 0..10_050 {
        other.numbers();
    }
    let top = other.numbers().1 + (1 << 26);
    let mut said = |ops| match other.request(&Request::Commit {
        id: other.last_commit + 1,
        seen: other.head_seq,
        ops: ops,
        durable: false,
    }) {
        Response::Error { code, .. } => code,
        _ => {
            other.last_commit += 1;
            0
        }
    };
    let many = said(vec![Op::Numbers, Op::Numbers]);
    let far = said(vec![create(ROOT_INO, "far", top, Kind::File)]);
    let theirs = said(vec![create(ROOT_INO, "theirs", first, Kind::File)]);
    other.bye();
    let mut mine = server.connect(&token, "mine").unwrap();
    let made = mine.request(&Request::Commit {
        id: mine.last_commit + 1,
        seen: mine.head_seq,
        ops: vec![create(ROOT_INO, "mine", first, Kind::File)],
        durable: false,
    });
    let made = matches!(made, Response::Committed { .. });
    assert_eq!(
        (many, far, theirs, made),
        (libc::EINVAL, libc::EINVAL, libc::EINVAL, true)
    );
}

/// The logs that server `at` keeps of disk `main` under `folder`, by name.
fn logs(at: &Path, folder: &str) -> Vec<PathBuf> {
    let files = std::fs::read_dir(at.join("disks/main").join(folder));
    let mut files: Vec<PathBuf> = files
        .into_iter()
        .flatten()
        .map(|file| file.unwrap().path())
        .collect();
    files.sort();

    files
}

/// M2: a server comes back with commits that it had confirmed and not uploaded, after another one had
/// the disk, confirmed commits of its own and ended before its upload. Theirs are both lost, each mount
/// is told so, and what the first server kept is set aside.
#[test]
fn m2_a_server_that_comes_back_hides_no_loss() {
    let held = ["--upload-delay-ms", "600000"];
    let mut first = Harness::start(&["--upload-delay-ms", "50"]);
    assert_eq!(first.json("PUT", "/v1/disks/main", None).0, 201);
    let token = first.token("main", true);
    first
        .connect(&token, "m")
        .unwrap()
        .commit_create(ROOT_INO, "both", Kind::File);
    first.wait_uploaded("main");
    first.kill();
    first.restart_with(&held);
    let mut on_first = first.connect(&token, "one").unwrap();
    for file in 0..10 {
        on_first.commit_create(ROOT_INO, &format!("first-{file}"), Kind::File);
    }
    let one = (on_first.opened.run, on_first.head_seq + 10);
    first.kill();
    let mut second = Harness::start_at(&first.store, &held, &[]);
    let mut on_second = second.connect_after(&token, "two", None, one.0).unwrap();
    assert!(on_second.opened.seq < one.1, "{:?}", on_second.opened);
    let two = (on_second.opened.run, on_second.head_seq + 3);
    for file in 0..3 {
        on_second.commit_create(ROOT_INO, &format!("second-{file}"), Kind::File);
    }
    second.kill();
    first.restart();
    for (run, known) in [one, two] {
        let told = first.connect_after(&token, "back", None, run).unwrap();
        assert!(told.opened.seq < known, "{known}: {:?}", told.opened);
    }
    let names = first.json("GET", "/v1/disks/main/files?path=/", None).1;
    assert_eq!(names["files"].as_array().unwrap().len(), 1, "{names}");
    let kept = logs(&first.data_dir, "wal");
    let aside = |path: &PathBuf| path.extension().is_some_and(|end| end == "stale");
    assert_eq!(
        kept.iter().filter(|path| aside(path)).count(),
        1,
        "{kept:?}"
    );

    // What is set aside is no work of its own, so the next time it leaves the disk to who has it.
    first.kill();
    let third = Harness::start_at(&first.store, &held, &[]);
    assert_eq!(
        third.json("GET", "/v1/disks/main/files?path=/", None).0,
        200
    );
    if let Some(store) = first.store.clone().strip_prefix("file://") {
        let owner = || std::fs::read(Path::new(store).join("disks/main/owner")).unwrap();
        let before = owner();
        first.restart();
        std::thread::sleep(Duration::from_millis(500));
        assert_eq!(owner(), before);
    }
}

/// M2: a server is gone while its last upload is still on its way, which arrives after another one took
/// the disk. That one uploads all the same and goes on, and so does the next one when it could not.
#[test]
fn m2_a_late_upload_takes_nothing_from_the_next_server() {
    let s3 = FakeS3::start();
    let env = s3.env();
    let env: Vec<(&str, &str)> = env.iter().map(|(k, v)| (*k, v.as_str())).collect();
    let folder = tempfile::tempdir().unwrap();
    let file = format!("file://{}", folder.path().display());
    for (store, uploads) in [
        (format!("{file}/one"), true),
        (format!("{file}/two"), false),
        ("s3://bucket/one".to_string(), true),
        ("s3://bucket/two".to_string(), false),
    ] {
        let start = |delay| Harness::start_at(&store, &["--upload-delay-ms", delay], &env);
        let put = |server: &Harness, name: &str| {
            let path = format!("/v1/disks/main/file?path=/{name}");
            server.http("PUT", &path, Some(name.as_bytes()), &[]).0
        };
        let mut first = start("3000");
        assert_eq!(first.json("PUT", "/v1/disks/main", None).0, 201);
        assert_eq!(put(&first, "both"), 200);
        first.wait_uploaded("main");
        assert_eq!(put(&first, "late"), 200);
        first.kill();
        let second = start(if uploads { "3000" } else { "600000" });
        assert_eq!(put(&second, "saved"), 200);
        let late = logs(&first.data_dir, "wal").pop().unwrap();
        let name = late.file_name().unwrap().to_str().unwrap();
        let late = std::fs::read(&late).unwrap();
        put_segment(&store, &env, name, &late);
        if uploads {
            second.wait_uploaded("main");
        }
        drop(second);
        let third = start("50");
        assert_eq!(put(&third, "after"), 200, "{store}");
        third.wait_uploaded("main");
        drop(third);
        let looks = |server: &Harness| {
            let read = |name: &str| {
                let path = format!("/v1/disks/main/file?path=/{name}");
                server.http("GET", &path, None, &[])
            };
            for name in ["both", "after"] {
                assert_eq!(read(name), (200, name.as_bytes().to_vec()), "{store}");
            }
            assert_eq!(read("saved").0, if uploads { 200 } else { 404 }, "{store}");
            assert_eq!(read("late").0, 404, "{store}");
        };
        looks(&start("50"));
        first.restart();
        looks(&first);
    }
}

/// Puts `bytes` as segment `name` of disk main in `store`, as an upload that arrives late does.
fn put_segment(store: &str, env: &[(&str, &str)], name: &str, bytes: &[u8]) {
    match store.strip_prefix("file://") {
        Some(store) => {
            let folder = Path::new(store).join("disks/main/seg");
            std::fs::create_dir_all(&folder).unwrap();
            std::fs::write(folder.join(name), bytes).unwrap();
        }
        None => {
            let path = store.replace("s3://", &format!("{}/", env[0].1));
            let put = ureq::put(&format!("{path}/disks/main/seg/{name}"));
            put.send_bytes(bytes).unwrap();
        }
    }
}

/// A segment arrives in the store with more than the server's own log had left after a power loss. The disk
/// opens without the rest, also the time after that, whether the server ran on or stopped meanwhile.
#[test]
fn a_late_segment_with_more_keeps_no_disk_shut() {
    let s3 = FakeS3::start();
    let env = s3.env();
    let env: Vec<(&str, &str)> = env.iter().map(|(k, v)| (*k, v.as_str())).collect();
    let folder = tempfile::tempdir().unwrap();
    let file = format!("file://{}", folder.path().display());
    for (store, runs_on) in [
        (format!("{file}/one"), false),
        (format!("{file}/two"), true),
        ("s3://bucket/one".to_string(), false),
        ("s3://bucket/two".to_string(), true),
    ] {
        let delay = |ms: &str| vec!["--upload-delay-ms".to_string(), ms.to_string()];
        let path = |name: &str| format!("/v1/disks/main/file?path=/{name}");
        let put = |server: &Harness, name: &str| {
            server
                .http("PUT", &path(name), Some(name.as_bytes()), &[])
                .0
        };
        let holds = |server: &Harness, names: &[&str]| {
            for name in names {
                let read = server.http("GET", &path(name), None, &[]);
                assert_eq!(read, (200, name.as_bytes().to_vec()), "{store}");
            }
            assert_eq!(server.http("GET", &path("lost"), None, &[]).0, 404);
        };
        let mut server = Harness::start_at(&store, &["--upload-delay-ms", "50"], &env);
        assert_eq!(server.json("PUT", "/v1/disks/main", None).0, 201);
        assert_eq!(put(&server, "both"), 200);
        server.wait_uploaded("main");
        server.kill();
        server.extra = delay("600000");
        server.restart();
        assert_eq!(put(&server, "kept"), 200);
        let log = logs(&server.data_dir, "wal").pop().unwrap();
        let left = std::fs::read(&log).unwrap();
        assert_eq!(put(&server, "lost"), 200);
        server.kill();
        let mut more = std::fs::read(&log).unwrap();
        more.truncate(more.iter().rposition(|byte| *byte != 0).unwrap() + 1);
        std::fs::write(&log, left).unwrap();
        server.extra = delay(if runs_on { "1500" } else { "600000" });
        server.restart();
        assert_eq!(put(&server, "mine"), 200);
        put_segment(
            &store,
            &env,
            log.file_name().unwrap().to_str().unwrap(),
            &more,
        );
        if runs_on {
            std::thread::sleep(Duration::from_secs(3));
        }
        for name in ["after", "again"] {
            server.kill();
            server.extra = delay("50");
            server.restart();
            assert_eq!(put(&server, name), 200, "{store}");
            server.wait_uploaded("main");
            holds(&server, &["both", "kept", "mine", name]);
        }
        server.kill();
        let other = Harness::start_at(&store, &["--upload-delay-ms", "600000"], &env);
        holds(&other, &["both", "kept", "mine", "after", "again"]);
    }
}

/// What a mount made with the numbers set aside for it is taken also after the server started again and
/// forgot who was there, and nobody else can use them.
#[test]
fn a_mount_keeps_its_inode_numbers() {
    let flags = [
        "--checkpoint-secs",
        "1",
        "--upload-delay-ms",
        "50",
        "--evict-after-secs",
        "1",
    ];
    let mut server = Harness::start(&flags);
    assert_eq!(server.json("PUT", "/v1/disks/main", None).0, 201);
    let token = server.token("main", true);
    let mut client = server.connect(&token, "m").unwrap();
    let answer = client.request(&Request::Commit {
        id: 1,
        seen: client.head_seq,
        ops: vec![Op::Numbers],
        durable: true,
    });
    let Response::Committed {
        inos: Some((first, _)),
        ..
    } = answer
    else {
        panic!("{answer:?}");
    };
    server.restart();
    let mut other = server.connect(&token, "other").unwrap();
    let deadline = Instant::now() + Duration::from_secs(20);
    let mut made = 0;
    while server.connect(&token, "m").unwrap().last_commit > 0 {
        assert!(Instant::now() < deadline, "the mount was never forgotten");
        other.commit_create(ROOT_INO, &format!("other-{made}"), Kind::File);
        made += 1;
        std::thread::sleep(Duration::from_millis(1_200));
    }
    other.bye();
    let mut other = server.connect(&token, "third").unwrap();
    let taken = other.commit_error(vec![create(ROOT_INO, "taken", first, Kind::File)]);
    assert_eq!(taken, libc::EINVAL);
    other.bye();
    let mut client = server.connect(&token, "m").unwrap();
    client.commit(vec![create(ROOT_INO, "mine", first, Kind::File)], true);
    assert_eq!(listed(&server, "main", "/", "mine").0, first);
}

/// A plain disk keeps its log in the data dir, so it refuses `ack: store`.
#[test]
fn store_ack_is_refused_for_plain_disks() {
    let server = Harness::start(&[]);
    let bucket = tempfile::tempdir().unwrap();
    let body = json!({
        "plain": { "store": format!("file://{}", bucket.path().display()) },
        "ack": "store",
    });
    assert_eq!(server.json("PUT", "/v1/disks/p", Some(body)).0, 400);
    let body = json!({ "plain": { "store": format!("file://{}", bucket.path().display()) } });
    assert_eq!(server.json("PUT", "/v1/disks/p", Some(body)).0, 201);
    let changed = server.json("PATCH", "/v1/disks/p", Some(json!({ "ack": "store" })));
    assert_eq!(
        (changed.0, &changed.1["ack"]),
        (409, &serde_json::Value::Null)
    );
    assert_eq!(server.json("GET", "/v1/disks/p", None).1["ack"], "local");
}

/// A P-256 key that signs ES256 ID tokens, and its JWK with `kid`.
fn oidc_key(kid: &str) -> (ring::signature::EcdsaKeyPair, serde_json::Value) {
    use base64::Engine;
    use ring::signature::{ECDSA_P256_SHA256_FIXED_SIGNING, EcdsaKeyPair, KeyPair};
    let rng = ring::rand::SystemRandom::new();
    let pkcs8 = EcdsaKeyPair::generate_pkcs8(&ECDSA_P256_SHA256_FIXED_SIGNING, &rng).unwrap();
    let key =
        EcdsaKeyPair::from_pkcs8(&ECDSA_P256_SHA256_FIXED_SIGNING, pkcs8.as_ref(), &rng).unwrap();
    let point = key.public_key().as_ref().to_vec();
    let b64 = base64::engine::general_purpose::URL_SAFE_NO_PAD;
    let jwk = json!({
        "kty": "EC", "crv": "P-256", "kid": kid,
        "x": b64.encode(&point[1..33]), "y": b64.encode(&point[33..65]),
    });

    (key, jwk)
}

/// An ES256 ID token with `claims`, signed by `key`.
fn id_token(key: &ring::signature::EcdsaKeyPair, kid: &str, claims: serde_json::Value) -> String {
    let header = json!({ "alg": "ES256", "kid": kid, "typ": "JWT" });

    id_token_with(key, header, claims)
}

fn id_token_with(
    key: &ring::signature::EcdsaKeyPair,
    header: serde_json::Value,
    claims: serde_json::Value,
) -> String {
    use base64::Engine;
    let b64 = base64::engine::general_purpose::URL_SAFE_NO_PAD;
    let signed = format!(
        "{}.{}",
        b64.encode(header.to_string()),
        b64.encode(claims.to_string())
    );
    let signature = key
        .sign(&ring::rand::SystemRandom::new(), signed.as_bytes())
        .unwrap();

    format!("{signed}.{}", b64.encode(signature.as_ref()))
}

/// A disk trusts OIDC principals: an ID token of a trusted subject mounts it without a mount
/// token, writable or read-only as its principal says, and opens no other disk. A token for
/// another audience, issuer or subject, an expired one, one another key signed, a changed one,
/// one with `alg: none` and one with a `crit` are refused. The trust survives a restart, and a revocation by
/// issue time reaches identity mounts too.
#[test]
fn oidc_token_mounts_bound_disk_only() {
    use base64::Engine;
    let b64 = base64::engine::general_purpose::URL_SAFE_NO_PAD;
    let mut server = Harness::start(&[]);
    for disk in ["a", "b"] {
        assert_eq!(
            server.json("PUT", &format!("/v1/disks/{disk}"), None).0,
            201
        );
    }
    let (key, jwk) = oidc_key("k1");
    let (other_key, _) = oidc_key("k1");
    let issuer = "https://issuer.test";
    let subject = |name: &str| format!("system:serviceaccount:agents:{name}");
    let principal = |name: &str, write: bool| {
        json!({
            "type": "oidc", "issuer": issuer, "audience": "file-system", "subject": subject(name),
            "jwks": { "keys": [jwk.clone()] }, "write": write,
        })
    };
    let body = json!({ "principals": [principal("writer", true), principal("reader", false)] });
    assert_eq!(
        server.json("PUT", "/v1/disks/a/principals", Some(body)).0,
        200
    );
    let now = unix_now();
    let claims = |name: &str| json!({ "iss": issuer, "aud": "file-system", "sub": subject(name), "iat": now, "exp": now + 600 });
    let writer = id_token(&key, "k1", claims("writer"));
    let hello = |server: &Harness, disk: &str, jwt: &str| {
        server
            .connect(&file_system::identity::oidc(disk, jwt), "workload")
            .map(|client| client.lease)
    };
    let mut client = server
        .connect(&file_system::identity::oidc("a", &writer), "workload")
        .unwrap();
    assert_eq!(client.lease, Lease::Whole);
    client.numbers();
    client.commit(vec![create(ROOT_INO, "made.txt", 2, Kind::File)], true);
    client.bye();
    assert_eq!(hello(&server, "b", &writer), Err(libc::EACCES));
    let reader = id_token(&key, "k1", claims("reader"));
    assert_eq!(hello(&server, "a", &reader), Ok(Lease::ReadOnly));

    let mut refused = Vec::new();
    for (field, value) in [
        ("aud", json!("someone-else")),
        ("iss", json!("https://other.test")),
        ("sub", json!(subject("stranger"))),
        ("exp", json!(now - 1)),
    ] {
        let mut changed = claims("writer");
        changed[field] = value;
        refused.push(id_token(&key, "k1", changed));
    }
    let mut ahead = claims("writer");
    ahead["iat"] = json!(now + 120);
    refused.push(id_token(&key, "k1", ahead));
    let mut undated = claims("writer");
    undated.as_object_mut().unwrap().remove("iat");
    refused.push(id_token(&key, "k1", undated));
    refused.push(id_token(&other_key, "k1", claims("writer")));
    let (head, rest) = writer.split_once('.').unwrap();
    let signature = rest.split_once('.').unwrap().1;
    let stranger = b64.encode(claims("stranger").to_string());
    refused.push(format!("{head}.{stranger}.{signature}"));
    let none = b64.encode(json!({ "alg": "none" }).to_string());
    refused.push(format!(
        "{none}.{}.",
        b64.encode(claims("writer").to_string())
    ));
    for crit in [json!(["path"]), json!([]), json!(null)] {
        let header = json!({ "alg": "ES256", "kid": "k1", "crit": crit, "path": "/a" });
        refused.push(id_token_with(&key, header, claims("writer")));
    }
    for jwt in &refused {
        assert_eq!(hello(&server, "a", jwt), Err(libc::EACCES), "{jwt}");
    }

    let (status, listed) = server.json("GET", "/v1/disks/a/principals", None);
    assert_eq!(
        (status, listed["principals"].as_array().unwrap().len()),
        (200, 2)
    );
    let bad = json!({ "principals": [{ "type": "oidc", "issuer": "http://plain.test",
        "audience": "file-system", "subject": "x", "jwks": { "keys": [jwk.clone()] } }] });
    assert_eq!(
        server.json("PUT", "/v1/disks/a/principals", Some(bad)).0,
        400
    );
    server.kill();
    server.restart();
    assert_eq!(hello(&server, "a", &writer), Ok(Lease::Whole));
    let revoked = server.json(
        "POST",
        "/v1/disks/a/revoke",
        Some(json!({ "before": now * 1000 + 1000 })),
    );
    assert_eq!(revoked.0, 200);
    assert_eq!(hello(&server, "a", &writer), Err(libc::EACCES));
}

/// A fake STS: answers `GetCallerIdentity` with the ARN of the access key that signed, from
/// `callers`, and 403 for any other key or body. Returns its URL.
fn fake_sts(callers: &'static [(&'static str, &'static str)]) -> String {
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let url = format!("http://{}", listener.local_addr().unwrap());
    std::thread::spawn(move || {
        for stream in listener.incoming().flatten() {
            let mut reader = BufReader::new(stream);
            let mut head = String::new();
            loop {
                let mut line = String::new();
                if reader.read_line(&mut line).unwrap_or(0) == 0 || line == "\r\n" {
                    break;
                }
                head.push_str(&line);
            }
            let length: usize = head
                .lines()
                .find_map(|line| line.strip_prefix("content-length: "))
                .and_then(|value| value.trim().parse().ok())
                .unwrap_or(0);
            let mut body = vec![0; length];
            let _ = reader.read_exact(&mut body);
            let caller = callers.iter().find(|(key, _)| {
                head.contains(&format!("Credential={key}/"))
                    && body == file_system::identity::CALLER_IDENTITY.as_bytes()
            });
            let answer = match caller {
                Some((_, arn)) => {
                    let xml = format!(
                        "<GetCallerIdentityResponse><GetCallerIdentityResult><Arn>{arn}</Arn>\
                         </GetCallerIdentityResult></GetCallerIdentityResponse>"
                    );
                    format!(
                        "HTTP/1.1 200 OK\r\ncontent-length: {}\r\n\r\n{xml}",
                        xml.len()
                    )
                }
                None => "HTTP/1.1 403 Forbidden\r\ncontent-length: 0\r\n\r\n".to_string(),
            };
            let _ = reader.get_mut().write_all(answer.as_bytes());
        }
    });

    url
}

/// A disk trusts an IAM role: a mount whose signed `GetCallerIdentity` STS answers with a
/// session of that role gets in, and nothing else does: a role of that name in another
/// account, a request signed for another disk, an old signature, one STS refuses, and a disk
/// that trusts nobody.
#[test]
fn iam_hello_matches_principal() {
    static CALLERS: [(&str, &str); 2] = [
        (
            "AKIDAGENT",
            "arn:aws:sts::111122223333:assumed-role/agent/session-1",
        ),
        (
            "AKIDOTHER",
            "arn:aws:sts::444455556666:assumed-role/agent/session-1",
        ),
    ];
    let sts = fake_sts(&CALLERS);
    let server = Harness::start(&["--sts-endpoint", &sts]);
    for disk in ["a", "b"] {
        assert_eq!(
            server.json("PUT", &format!("/v1/disks/{disk}"), None).0,
            201
        );
    }
    let body = json!({ "principals": [
        { "type": "aws", "arn": "arn:aws:iam::111122223333:role/team/agent", "write": true },
    ] });
    assert_eq!(
        server.json("PUT", "/v1/disks/a/principals", Some(body)).0,
        200
    );
    let keys = |id: &str| file_system::identity::AwsKeys {
        access_key_id: id.to_string(),
        secret_access_key: "secret".to_string(),
        session_token: Some("session".to_string()),
    };
    let signed = |disk: &str, key: &str, at: u64| {
        file_system::identity::aws(disk, &keys(key), "eu-west-1", at).unwrap()
    };
    let hello = |token: &str| server.connect(token, "workload").map(|client| client.lease);
    let now = unix_now();
    let mut client = server
        .connect(&signed("a", "AKIDAGENT", now), "workload")
        .unwrap();
    assert_eq!(client.lease, Lease::Whole);
    client.numbers();
    client.commit(vec![create(ROOT_INO, "from-iam.txt", 2, Kind::File)], true);
    client.bye();
    assert_eq!(hello(&signed("b", "AKIDAGENT", now)), Err(libc::EACCES));
    assert_eq!(hello(&signed("a", "AKIDOTHER", now)), Err(libc::EACCES));
    assert_eq!(hello(&signed("a", "AKIDSTRANGER", now)), Err(libc::EACCES));
    assert_eq!(
        hello(&signed("a", "AKIDAGENT", now - 3600)),
        Err(libc::EACCES)
    );
    let for_b = signed("b", "AKIDAGENT", now);
    let moved = for_b.replacen("file-system-aws:b:", "file-system-aws:a:", 1);
    assert_eq!(hello(&moved), Err(libc::EACCES));
    let changed = |change: &dyn Fn(&mut Headers)| {
        use base64::Engine;
        let b64 = base64::engine::general_purpose::URL_SAFE_NO_PAD;
        let token = signed("a", "AKIDAGENT", now);
        let encoded = token.strip_prefix("file-system-aws:a:").unwrap();
        let mut request: file_system::identity::SignedRequest =
            serde_json::from_slice(&b64.decode(encoded).unwrap()).unwrap();
        change(&mut request.headers);

        format!(
            "file-system-aws:a:{}",
            b64.encode(serde_json::to_vec(&request).unwrap())
        )
    };
    assert!(hello(&changed(&|_| {})).is_ok());
    let header = |name: &str, value: &str| (name.to_string(), value.to_string());
    let extra = changed(&|headers| headers.push(header("transfer-encoding", "chunked")));
    assert_eq!(hello(&extra), Err(libc::EACCES));
    let twice = changed(&|headers| headers.push(header("Host", "sts.amazonaws.com")));
    assert_eq!(hello(&twice), Err(libc::EACCES));
    let unsigned_date = changed(&|headers| {
        for (_, value) in headers
            .iter_mut()
            .filter(|(name, _)| name == "authorization")
        {
            *value = value.replace("x-amz-date;", "");
        }
    });
    assert_eq!(hello(&unsigned_date), Err(libc::EACCES));
    let bad = json!({ "principals": [{ "type": "aws", "arn": "arn:aws:iam::1:role/x" }] });
    assert_eq!(
        server.json("PUT", "/v1/disks/a/principals", Some(bad)).0,
        400
    );
}

/// An identity is claimed by whoever connects, so one for a disk this server does not know never
/// makes it ask the store.
#[test]
fn an_identity_for_an_unknown_disk_asks_nothing_of_the_store() {
    let s3 = FakeS3::start();
    let env = s3.env();
    let env: Vec<(&str, &str)> = env.iter().map(|(k, v)| (*k, v.as_str())).collect();
    let server = Harness::start_at("s3://bucket/file-system", &[], &env);
    let before = s3.requests().len();
    for index in 0..5 {
        let token = file_system::identity::oidc(&format!("nobody-{index}"), "x");
        assert_eq!(
            server.connect(&token, "c").map(|client| client.lease),
            Err(libc::ENOENT)
        );
    }
    let asked = s3.requests().split_off(before);
    assert!(asked.is_empty(), "{asked:?}");
}

/// A disk that trusts no AWS identity refuses one before it asks STS who signed.
#[test]
fn a_disk_without_aws_principals_never_asks_sts() {
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    listener.set_nonblocking(true).unwrap();
    let sts = format!("http://{}", listener.local_addr().unwrap());
    let server = Harness::start(&["--sts-endpoint", &sts]);
    assert_eq!(server.json("PUT", "/v1/disks/a", None).0, 201);
    let keys = file_system::identity::AwsKeys {
        access_key_id: "AKID".to_string(),
        secret_access_key: "secret".to_string(),
        session_token: None,
    };
    let token = file_system::identity::aws("a", &keys, "eu-west-1", unix_now()).unwrap();
    assert_eq!(
        server.connect(&token, "c").map(|client| client.lease),
        Err(libc::EACCES)
    );
    assert!(listener.accept().is_err(), "the server asked STS");
}

/// Purging a disk that branches read is refused and names them.
#[test]
fn a_purge_names_the_branches_in_its_way() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/main", None).0, 201);
    for branch in ["b-two", "b-one"] {
        let body = json!({ "new_disk": branch });
        let made = server.json("POST", "/v1/disks/main/branches", Some(body));
        assert!(made.0 < 300, "{made:?}");
    }
    let (status, body) = server.json("DELETE", "/v1/disks/main?purge=1", None);
    assert_eq!(status, 409, "{body}");
    assert_eq!(body["branches"], json!(["b-one", "b-two"]));
    let said = body["error"].as_str().unwrap();
    assert!(said.contains("b-one, b-two"), "{said}");
}

/// A branch of a 1 GiB disk owns only what it writes: after a 1 MiB overwrite it owns 1 MiB and
/// shares the rest with its parent, which owns all of its own. The numbers hold after a restart
/// rebuilds them, and a removed file owns and shares nothing.
#[test]
fn branch_owned_bytes_counts_only_new_writes() {
    const MIB: u64 = 1 << 20;
    let mut server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/main", None).0, 201);
    let mut client = server
        .connect(&server.token("main", true), "writer")
        .unwrap();
    client.numbers();
    client.commit(vec![create(ROOT_INO, "big.bin", 2, Kind::File)], false);
    let chunk = vec![7u8; 32 * MIB as usize];
    for index in 0..32u64 {
        client.commit(vec![write(2, index * 32 * MIB, &chunk)], index == 31);
    }
    client.bye();
    let usage = |server: &Harness, disk: &str| {
        let (_, status) = server.json("GET", &format!("/v1/disks/{disk}"), None);
        (
            status["bytes"].as_u64().unwrap(),
            status["owned_bytes"].as_u64().unwrap(),
            status["shared_bytes"].as_u64().unwrap(),
        )
    };
    assert_eq!(usage(&server, "main"), (1024 * MIB, 1024 * MIB, 0));
    let branch = json!({ "new_disk": "fork" });
    assert_eq!(
        server
            .json("POST", "/v1/disks/main/branches", Some(branch))
            .0,
        201
    );
    assert_eq!(usage(&server, "fork"), (1024 * MIB, 0, 1024 * MIB));
    let mut fork = server
        .connect(&server.token("fork", true), "forker")
        .unwrap();
    fork.commit(vec![write(2, 0, &chunk[..MIB as usize])], true);
    fork.bye();
    let expected = (1024 * MIB, MIB, 1023 * MIB);
    assert_eq!(usage(&server, "fork"), expected);
    assert_eq!(usage(&server, "main"), (1024 * MIB, 1024 * MIB, 0));
    server.kill();
    server.restart();
    assert_eq!(usage(&server, "fork"), expected);
    let removed = server.http("DELETE", "/v1/disks/fork/file?path=/big.bin", None, &[]);
    assert_eq!(removed.0, 200);
    assert_eq!(usage(&server, "fork"), (0, 0, 0));
}

/// The change feed names what the commits after a seq created, changed and removed, with the
/// version each path has now, page by page, and answers 410 once the server no longer keeps
/// commits that far back, so the caller walks the disk again.
#[test]
fn change_feed_lists_paths_and_says_when_to_walk_again() {
    let mut server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/main", None).0, 201);
    let put = |path: &str| {
        let url = format!("/v1/disks/main/file?path={path}");
        assert_eq!(server.http("PUT", &url, Some(b"x"), &[]).0, 200);
    };
    put("/kept.txt");
    let since = server.json("GET", "/v1/disks/main", None).1["head_seq"]
        .as_u64()
        .unwrap();
    put("/a/x.txt");
    put("/a/y.txt");
    put("/kept.txt");
    let rename = json!({ "from": "/a/y.txt", "to": "/a/z.txt" });
    assert_eq!(
        server.json("POST", "/v1/disks/main/rename", Some(rename)).0,
        200
    );
    let deleted = server.http("DELETE", "/v1/disks/main/file?path=/a/x.txt", None, &[]);
    assert_eq!(deleted.0, 200);
    let (status, feed) = server.json(
        "GET",
        &format!("/v1/disks/main/changes?since={since}"),
        None,
    );
    assert_eq!(status, 200, "{feed}");
    assert_eq!(
        (&feed["more"], &feed["to"]),
        (&json!(false), &feed["head_seq"])
    );
    let listed: std::collections::BTreeMap<String, (String, String)> = feed["changes"]
        .as_array()
        .unwrap()
        .iter()
        .map(|change| {
            let path = change["path"].as_str().unwrap().to_string();
            let what = change["change"].as_str().unwrap().to_string();
            (path, (what, change["kind"].as_str().unwrap().to_string()))
        })
        .collect();
    let expected = [
        ("/", "changed", "dir"),
        ("/a", "created", "dir"),
        ("/a/x.txt", "removed", "file"),
        ("/a/y.txt", "removed", "file"),
        ("/a/z.txt", "created", "file"),
        ("/kept.txt", "changed", "file"),
    ];
    let expected: std::collections::BTreeMap<String, (String, String)> = expected
        .iter()
        .map(|(path, what, kind)| (path.to_string(), (what.to_string(), kind.to_string())))
        .collect();
    assert_eq!(listed, expected, "{feed}");
    let version = feed["changes"]
        .as_array()
        .unwrap()
        .iter()
        .find(|change| change["path"] == "/a/z.txt")
        .unwrap()["version"]
        .clone();
    let read = versioned(&server, "GET", "/v1/disks/main/file?path=/a/z.txt");
    assert_eq!(
        (read.0, read.1.map(serde_json::Value::from)),
        (200, Some(version))
    );

    let mut at = since;
    let mut pages = 0;
    let mut paged = std::collections::BTreeSet::new();
    loop {
        let path = format!("/v1/disks/main/changes?since={at}&limit=1");
        let (status, page) = server.json("GET", &path, None);
        assert_eq!(status, 200, "{page}");
        for change in page["changes"].as_array().unwrap() {
            paged.insert(change["path"].as_str().unwrap().to_string());
        }
        pages += 1;
        at = page["to"].as_u64().unwrap();
        if page["more"] == false {
            break;
        }
        assert!(pages < 20, "{page}");
    }
    assert!(pages > 2, "{pages} pages");
    assert_eq!(paged, expected.keys().cloned().collect());
    let head = feed["head_seq"].as_u64().unwrap();
    let after = format!("/v1/disks/main/changes?since={}", head + 1);
    assert_eq!(server.json("GET", &after, None).0, 400);
    server.restart();
    let (status, gone) = server.json(
        "GET",
        &format!("/v1/disks/main/changes?since={since}"),
        None,
    );
    assert_eq!((status, &gone["oldest"]), (410, &json!(head)), "{gone}");
    let (status, empty) = server.json("GET", &format!("/v1/disks/main/changes?since={head}"), None);
    assert_eq!((status, &empty["changes"]), (200, &json!([])));
}
