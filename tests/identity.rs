//! A disk's identity: drawn when it is made, kept for its life, and another one for a disk made
//! again under the same id. What was for the old disk does not reach the new one.

mod common;

use common::{Client, Harness, write};
use file_system::proto::{
    Audience, Claims, DISK_REPLACED, Greeting, Kind, ROOT_INO, Request, Response, WriteMode,
    mint_token, read_frame, unix_now, write_frame,
};
use serde_json::{Value, json};
use std::time::Duration;

const TOKEN_SECRET: &str = common::TOKEN_SECRET;

fn identity(server: &Harness, disk: &str) -> String {
    let (status, answer) = server.json("GET", &format!("/v1/disks/{disk}"), None);
    assert_eq!(status, 200, "{answer}");

    answer["identity"].as_str().unwrap().to_string()
}

fn make(server: &Harness, disk: &str, body: Option<Value>) -> String {
    let (status, answer) = server.json("PUT", &format!("/v1/disks/{disk}?mode=511"), body);
    assert_eq!(status, 201, "{answer}");

    identity(server, disk)
}

fn purge(server: &Harness, disk: &str) {
    // Refused while a writer that hung up without a goodbye may come back.
    for _ in 0..100 {
        let path = format!("/v1/disks/{disk}?purge=1");
        if server.json("DELETE", &path, None).0 == 204 {
            return;
        }
        std::thread::sleep(Duration::from_millis(100));
    }
    panic!("{disk} was never purged");
}

fn put(server: &Harness, path: &str, body: &[u8]) -> (u16, Value) {
    let (status, answer) = server.http("PUT", path, Some(body), &[]);

    (status, serde_json::from_slice(&answer).unwrap_or_default())
}

/// The first answer to `request`, on a connection of its own.
fn first_answer(server: &Harness, request: &Request) -> Response {
    let mut stream = server.raw();
    write_frame(&mut stream, &Greeting::new(request)).unwrap();

    read_frame(&mut stream).unwrap()
}

fn token_from(disk: &str, iat: u64) -> String {
    let claims = Claims {
        aud: Audience::Mount,
        disk: disk.to_string(),
        exp: iat + 3600,
        iat: iat,
        write: true,
        sub: None,
        root: None,
        once: false,
        anywhere: false,
    };

    mint_token(TOKEN_SECRET.as_bytes(), &claims)
}

fn find(client: &mut Client, name: &str) -> u64 {
    let tree = client.tree();
    let root = tree.iter().find(|node| node.attr.ino == ROOT_INO).unwrap();
    let entries = root.entries.as_ref().unwrap().iter();

    entries
        .clone()
        .find(|(entry, _)| entry == name.as_bytes())
        .unwrap()
        .1
}

/// Every kind of disk has an identity of its own and keeps it through a restore, the trash, an
/// idle close, a restart and the loss of the server's data dir; made again it has another.
#[test]
fn a_disk_keeps_its_identity_and_one_made_again_gets_another() {
    let bucket = tempfile::tempdir().unwrap();
    for name in ["plain", "import"] {
        std::fs::create_dir(bucket.path().join(name)).unwrap();
        std::fs::write(bucket.path().join(name).join("a.txt"), "in the bucket").unwrap();
    }
    let store =
        |name: &str| json!({ "store": format!("file://{}/{name}", bucket.path().display()) });
    let kinds = [
        ("empty", None),
        ("own", Some(json!({ "plain": store("plain") }))),
        ("imported", Some(json!({ "import": store("import") }))),
    ];
    let mut server = Harness::start(&["--disk-idle-secs", "1"]);
    let mut seen = Vec::new();
    for (disk, body) in &kinds {
        seen.push((disk.to_string(), make(&server, disk, body.clone())));
    }
    let branch = json!({ "new_disk": "branched" });
    assert_eq!(
        server
            .json("POST", "/v1/disks/empty/branches", Some(branch))
            .0,
        201
    );
    seen.push(("branched".to_string(), identity(&server, "branched")));
    let same = |server: &Harness, when: &str| {
        for (disk, had) in &seen {
            assert_eq!(&identity(server, disk), had, "{disk} {when}");
        }
    };
    let named = json!({ "name": "one" });
    assert_eq!(
        server
            .json("POST", "/v1/disks/empty/snapshots", Some(named))
            .0,
        201
    );
    let restored = server.json("POST", "/v1/disks/empty/snapshots/one/restore", None);
    assert_eq!(restored.0, 200, "{}", restored.1);
    same(&server, "after a restore");
    server.wait_uploaded("empty");
    server.wait_uploaded("branched");
    std::thread::sleep(Duration::from_secs(3));
    same(&server, "after an idle close");
    for (disk, _) in &seen {
        assert_eq!(
            server.json("DELETE", &format!("/v1/disks/{disk}"), None).0,
            204
        );
    }
    server.kill();
    server.restart();
    for (disk, _) in &seen {
        let undelete = format!("/v1/disks/{disk}/undelete");
        assert_eq!(server.json("POST", &undelete, None).0, 204);
    }
    same(&server, "after the trash and a restart");

    purge(&server, "branched");
    let mut all: Vec<String> = seen.iter().map(|(_, had)| had.clone()).collect();
    for (disk, body) in kinds {
        purge(&server, disk);
        all.push(make(&server, disk, body));
    }
    let count = all.len();
    all.sort();
    all.dedup();
    assert_eq!(all.len(), count, "two disks share an identity");
}

/// A mount that comes back with what it held is refused before it gets anything, its extra
/// connections too, and leaves the new disk free for others at once.
#[test]
fn a_mount_of_the_old_disk_gets_nothing_back() {
    let server = Harness::start(&[]);
    let old = make(&server, "d", None);
    let mut mount = server.connect(&server.token("d", true), "m").unwrap();
    mount.commit_create(ROOT_INO, "f", Kind::File);
    mount.bye();
    purge(&server, "d");
    let new = make(&server, "d", None);
    let token = server.token("d", true);
    let hello = |identity: &str| Request::Hello {
        token: token.clone(),
        client_id: "m".to_string(),
        identity: Some(identity.to_string()),
        resume_at: Some(1),
        delegated: vec![2],
        mode: WriteMode::Auto,
        rules: Vec::new(),
        run: 0,
    };
    let reader = Request::Reader {
        token: token.clone(),
        client_id: "m".to_string(),
        identity: Some(old.clone()),
    };
    for request in [hello(&old), reader] {
        let answer = first_answer(&server, &request);
        assert!(
            matches!(
                answer,
                Response::Error {
                    code: DISK_REPLACED,
                    ..
                }
            ),
            "{answer:?}"
        );
    }
    let status = server.json("GET", "/v1/disks/d", None).1;
    assert_eq!(
        (&status["writers"], &status["identity"]),
        (&json!(0), &json!(new))
    );
    // The commits of the old disk's client are not taken for the new one's.
    let answer = first_answer(&server, &hello(&new));
    assert!(
        matches!(answer, Response::Welcome { last_commit: 0, .. }),
        "{answer:?}"
    );
}

/// A connection of a mount that only reads does not hold a purge up. It ends with the disk, and
/// a read under way brings nothing of the disk made since.
#[test]
fn a_live_reader_is_cut_off_from_a_deleted_disk() {
    let server = Harness::start(&[]);
    make(&server, "d", None);
    put(&server, "/v1/disks/d/file?path=/a", b"old bytes");
    let mut reader = server.connect(&server.token("d", false), "r").unwrap();
    let ino = find(&mut reader, "a");
    assert_eq!(reader.read(ino, 0, 9), b"old bytes");
    purge(&server, "d");
    make(&server, "d", None);
    put(&server, "/v1/disks/d/file?path=/b", b"new bytes");
    let answer = reader.try_request(&Request::Read {
        ino: ino,
        offset: 0,
        len: 9,
    });
    assert!(
        matches!(answer, None | Some(Response::Error { .. })),
        "{answer:?}"
    );
}

/// `if_version` of a file on the old disk never matches one on the new, though the new file has
/// the same path and inode number.
#[test]
fn a_version_of_the_old_disk_never_matches() {
    let server = Harness::start(&[]);
    make(&server, "d", None);
    let file = "/v1/disks/d/file?path=/a";
    let old = put(&server, file, b"old").1["version"]
        .as_str()
        .unwrap()
        .to_string();
    purge(&server, "d");
    make(&server, "d", None);
    let new = put(&server, file, b"new").1["version"]
        .as_str()
        .unwrap()
        .to_string();
    let ino = |version: &str| version.split('-').next().unwrap().to_string();
    assert_eq!(ino(&old), ino(&new), "the test needs the same inode number");
    for (method, body) in [("PUT", Some(&b"stale edit"[..])), ("DELETE", None)] {
        let path = format!("{file}&if_version={old}");
        assert_eq!(server.http(method, &path, body, &[]).0, 412, "{method}");
    }
    assert_eq!(server.http("GET", file, None, &[]).1, b"new");
    assert_eq!(
        put(&server, &format!("{file}&if_version={new}"), b"fresh edit").0,
        200
    );
}

/// Tokens of the old disk stay dead: one of its last minute through the purge, an older one also
/// on a server that restarted in between. A token made just before its disk works.
#[test]
fn a_token_of_the_old_disk_stays_dead() {
    let mut server = Harness::start(&[]);
    make(&server, "d", None);
    let now = unix_now();
    let (recent, old) = (token_from("d", now), token_from("d", now - 90));
    assert_eq!(server.connect(&old, "o").err(), Some(libc::EACCES));
    server.connect(&recent, "m").unwrap().bye();
    assert_eq!(
        server
            .json("POST", "/v1/disks/d/revoke", Some(json!({ "sub": "gone" })))
            .0,
        200
    );
    while unix_now() == now {
        std::thread::sleep(Duration::from_millis(20));
    }
    purge(&server, "d");
    make(&server, "d", None);
    assert_eq!(server.connect(&recent, "m").err(), Some(libc::EACCES));
    server.connect(&server.token("d", true), "m").unwrap().bye();
    server.wait_uploaded("d");
    server.restart();
    assert_eq!(server.connect(&recent, "m").err(), Some(libc::EACCES));
    let early = token_from("later", unix_now() - 20);
    make(&server, "later", None);
    server.connect(&early, "m").unwrap().bye();
}

/// The server knows of a purge after a restart, and forgets that a purge of long ago ever was: a
/// disk made then refuses tokens older than a minute, not only those from before the purge.
#[test]
fn a_purge_is_known_after_a_restart_and_only_for_a_minute() {
    let mut server = Harness::start(&[]);
    make(&server, "d", None);
    let recent = token_from("d", unix_now());
    server.connect(&recent, "m").unwrap().bye();
    let now = unix_now();
    while unix_now() == now {
        std::thread::sleep(Duration::from_millis(20));
    }
    purge(&server, "d");
    server.kill();
    server.restart();
    make(&server, "d", None);
    assert_eq!(server.connect(&recent, "m").err(), Some(libc::EACCES));
    server.connect(&server.token("d", true), "m").unwrap().bye();

    server.kill();
    let long_ago = json!({ "e": unix_now() - 3600 }).to_string();
    std::fs::write(server.data_dir.join("purged"), long_ago).unwrap();
    server.restart();
    make(&server, "e", None);
    let old = token_from("e", unix_now() - 90);
    assert_eq!(server.connect(&old, "m").err(), Some(libc::EACCES));
}

/// A token of the old disk does not revoke its session on the new one either.
#[test]
fn a_token_of_the_old_disk_revokes_nothing() {
    let server = Harness::start(&[]);
    make(&server, "d", None);
    let mut claims = Claims {
        aud: Audience::Mount,
        disk: "d".to_string(),
        exp: unix_now() + 3600,
        iat: unix_now() - 90,
        write: true,
        sub: Some("one".to_string()),
        root: None,
        once: false,
        anywhere: false,
    };
    let revoke = |claims: &Claims| {
        let token = mint_token(TOKEN_SECRET.as_bytes(), claims);
        first_answer(&server, &Request::RevokeSelf { token: token })
    };
    let answer = revoke(&claims);
    assert!(
        matches!(
            answer,
            Response::Error {
                code: libc::EACCES,
                ..
            }
        ),
        "{answer:?}"
    );
    let subs = || server.json("GET", "/v1/disks/d", None).1["revoked"]["subs"].clone();
    assert_eq!(subs(), json!([]));
    claims.iat = unix_now();
    revoke(&claims);
    assert_eq!(subs(), json!(["one"]));
}

/// The old disk's revocations, label, limits and commits go with it, and its segments, cached or
/// stored, are not read for the new disk's, which have the same names.
#[test]
fn nothing_the_server_kept_of_the_old_disk_shows() {
    let server = Harness::start(&[]);
    for round in 0..4u8 {
        let body = json!({ "label": format!("round {round}") });
        make(&server, "d", Some(body));
        let bytes = vec![round; 3 << 20];
        assert_eq!(put(&server, "/v1/disks/d/file?path=/a", &bytes).0, 200);
        server.wait_uploaded("d");
        let status = server.json("GET", "/v1/disks/d", None).1;
        assert_eq!(status["label"], format!("round {round}"));
        assert_eq!(status["revoked"]["subs"], json!([]), "{status}");
        let read = server.http("GET", "/v1/disks/d/file?path=/a", None, &[]).1;
        assert!(read == bytes, "round {round} reads another round's bytes");
        let revoke = json!({ "sub": format!("s{round}") });
        assert_eq!(
            server.json("POST", "/v1/disks/d/revoke", Some(revoke)).0,
            200
        );
        let mut client = server.connect(&server.token("d", true), "same").unwrap();
        assert_eq!(client.last_commit, 0);
        let ino = client.commit_create(ROOT_INO, "b", Kind::File);
        client.commit(vec![write(ino, 0, &[round; 9])], true);
        client.bye();
        purge(&server, "d");
    }
}
