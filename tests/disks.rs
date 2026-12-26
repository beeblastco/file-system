//! Making, listing and emptying disks over the admin API: what one disk's bucket may cost the
//! others, listing caps, settings that did not change, and calls that take a whole tree.

mod common;

use common::s3::FakeS3;
use common::{Client, Harness, create};
use file_system::proto::{FileLock, Kind, Op, ROOT_INO, Request, Response};
use serde_json::{Value, json};
use std::collections::BTreeSet;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpListener;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

const EMPTY_LISTING: &str = "<?xml version=\"1.0\" encoding=\"UTF-8\"?><ListBucketResult><IsTruncated>false</IsTruncated></ListBucketResult>";

/// An HTTP endpoint that answers each request, by its method and target, with what `answer`
/// returns: a status line's rest, extra header lines and a body. With None it never answers.
struct Endpoint {
    url: String,
    hits: Arc<AtomicUsize>,
    seen: Arc<Mutex<Vec<String>>>,
}

impl Endpoint {
    fn start(
        answer: impl Fn(&str, &str) -> Option<(&'static str, String, String)> + Send + Sync + 'static,
    ) -> Endpoint {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}", listener.local_addr().unwrap());
        let endpoint = Endpoint {
            url: url,
            hits: Arc::default(),
            seen: Arc::default(),
        };
        let (hits, seen) = (endpoint.hits.clone(), endpoint.seen.clone());
        let answer = Arc::new(answer);
        std::thread::spawn(move || {
            for stream in listener.incoming().flatten() {
                hits.fetch_add(1, Ordering::SeqCst);
                let (seen, answer) = (seen.clone(), answer.clone());
                std::thread::spawn(move || {
                    let mut reader = BufReader::new(stream);
                    loop {
                        let mut head = Vec::new();
                        loop {
                            let mut line = String::new();
                            if reader.read_line(&mut line).unwrap_or(0) == 0 {
                                return;
                            }
                            if line == "\r\n" {
                                break;
                            }
                            head.push(line);
                        }
                        let length = head
                            .iter()
                            .find_map(|line| {
                                line.to_lowercase()
                                    .strip_prefix("content-length:")?
                                    .trim()
                                    .parse()
                                    .ok()
                            })
                            .unwrap_or(0);
                        let mut body = vec![0u8; length];
                        reader.read_exact(&mut body).unwrap();
                        let mut words = head[0].split_whitespace();
                        let (method, target) = (words.next().unwrap(), words.next().unwrap());
                        seen.lock().unwrap().push(format!("{method} {target}"));
                        let Some((status, extra, body)) = answer(method, target) else {
                            std::thread::sleep(Duration::from_secs(60));
                            return;
                        };
                        let length = body.len();
                        let head =
                            format!("HTTP/1.1 {status}\r\n{extra}content-length: {length}\r\n\r\n");
                        let sent = reader
                            .get_mut()
                            .write_all(format!("{head}{body}").as_bytes());
                        if sent.is_err() {
                            return;
                        }
                    }
                });
            }
        });

        endpoint
    }

    fn bucket(&self) -> Value {
        json!({
            "store": "s3://bucket/own", "region": "us-east-1", "endpoint": self.url,
            "credentials": { "access_key_id": "id", "secret_access_key": "secret" },
        })
    }
}

/// A `file://` bucket with `names`, each holding its own name.
fn bucket(names: &[&str]) -> (tempfile::TempDir, Value) {
    let dir = tempfile::tempdir().unwrap();
    for name in names {
        let path = dir.path().join("b").join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, name).unwrap();
    }
    let store = json!({ "store": format!("file://{}", dir.path().join("b").display()) });

    (dir, store)
}

fn put_disk(server: &Harness, disk: &str, body: Value) -> (u16, Value) {
    server.json("PUT", &format!("/v1/disks/{disk}"), Some(body))
}

fn commit_files(client: &mut Client, parent: u64, first: u64, count: u64) {
    let ops: Vec<Op> = (first..first + count)
        .map(|ino| create(parent, &format!("f{ino:06}"), ino, Kind::File))
        .collect();
    client.commit(ops, false);
}

/// A bucket that never answers holds up the create of its own disk and no other call: other
/// disks are made, asked for again and deleted meanwhile.
#[test]
fn a_slow_bucket_holds_up_its_own_disk_only() {
    let slow = Endpoint::start(|_, _| None);
    let server = Harness::start(&["--allow-private-endpoints"]);
    assert_eq!(put_disk(&server, "old", json!({})).0, 201);
    let hits = slow.hits.clone();
    std::thread::scope(|scope| {
        let (server, body) = (&server, json!({ "import": slow.bucket() }));
        let admin = server.admin_address();
        scope.spawn(move || {
            let _ = ureq::put(&format!("http://{admin}/v1/disks/slow"))
                .set("Authorization", &format!("Bearer {}", common::ADMIN_SECRET))
                .timeout(Duration::from_secs(8))
                .send_string(&body.to_string());
        });
        while hits.load(Ordering::SeqCst) == 0 {
            std::thread::sleep(Duration::from_millis(10));
        }
        let started = Instant::now();
        assert_eq!(put_disk(server, "new", json!({ "label": "n" })).0, 201);
        assert_eq!(put_disk(server, "old", json!({ "label": "o" })).0, 200);
        let made = server.json(
            "POST",
            "/v1/disks/old/branches",
            Some(json!({ "new_disk": "branch" })),
        );
        assert_eq!(made.0, 201);
        assert_eq!(server.json("DELETE", "/v1/disks/new", None).0, 204);
        assert_eq!(server.json("POST", "/v1/disks/new/undelete", None).0, 204);
        let took = started.elapsed();
        assert!(took < Duration::from_secs(5), "other disks waited {took:?}");
    });
}

/// A listing stops at the most objects the server takes in, with 413, and at its time limit,
/// with 504, and says which flag that was. Objects the disk knows do not count again.
#[test]
fn listings_are_capped_by_objects_and_time() {
    let server = Harness::start(&["--max-listed-objects", "3", "--plain-relist-secs", "600"]);
    let (_big, big) = bucket(&["a", "b", "c", "d/e"]);
    for kind in ["import", "plain"] {
        let (status, answer) = put_disk(&server, kind, json!({ kind: big }));
        assert_eq!(status, 413, "{kind}: {answer}");
        let said = answer["error"].as_str().unwrap();
        assert!(said.contains("more than 3 new objects"), "{said}");
    }
    let (dir, fits) = bucket(&["a", "b", "c"]);
    assert_eq!(put_disk(&server, "fits", json!({ "plain": fits })).0, 201);
    std::fs::write(dir.path().join("b/d"), "d").unwrap();
    let (status, answer) = server.json("POST", "/v1/disks/fits/relist", None);
    assert_eq!(status, 200, "{answer}");

    let hangs = Endpoint::start(|_, target| {
        let whole = !target.contains("delimiter=");
        (!whole).then(|| ("200 OK", String::new(), EMPTY_LISTING.to_string()))
    });
    let server = Harness::start(&["--allow-private-endpoints", "--listing-secs", "1"]);
    let started = Instant::now();
    let (status, answer) = put_disk(&server, "slow", json!({ "import": hangs.bucket() }));
    assert_eq!(status, 504, "{answer}");
    assert!(started.elapsed() < Duration::from_secs(10));
    assert!(answer.to_string().contains("--listing-secs"), "{answer}");
}

/// A PUT of a disk with the label, limits and ack it has already writes nothing to the store.
#[test]
fn settings_that_did_not_change_are_not_written_again() {
    let s3 = FakeS3::start();
    let env = s3.env();
    let env: Vec<(&str, &str)> = env
        .iter()
        .map(|(name, value)| (*name, value.as_str()))
        .collect();
    let server = Harness::start_at("s3://bucket/data", &[], &env);
    let body =
        json!({ "label": "mine", "limits": { "bytes": 1000, "inodes": 10 }, "ack": "local" });
    assert_eq!(put_disk(&server, "d", body.clone()).0, 201);
    let settings = || {
        let puts = s3
            .requests()
            .into_iter()
            .filter(|request| request.method == "PUT");
        puts.filter(|request| {
            ["label", "limits", "access"]
                .iter()
                .any(|name| request.key.ends_with(name))
        })
        .count()
    };
    let before = settings();
    assert_eq!(before, 2);
    for _ in 0..3 {
        assert_eq!(put_disk(&server, "d", body.clone()).0, 200);
    }
    assert_eq!(settings(), before, "settings in force were written again");
    let (_, status) = put_disk(&server, "d", json!({ "label": "other" }));
    assert_eq!(
        (settings(), &status["label"]),
        (before + 1, &json!("other"))
    );
}

fn lock(client: &mut Client, ino: u64, owner: u64, typ: i32, test: bool) -> i32 {
    let range = FileLock {
        start: 0,
        end: 9,
        typ: typ,
        pid: 1,
    };
    match client.request(&Request::Lock {
        ino: ino,
        owner: owner,
        lock: range,
        test: test,
    }) {
        Response::Lock { conflict: None, .. } => 0,
        Response::Lock { .. } => libc::EAGAIN,
        Response::Error { code, .. } => code,
        other => panic!("{other:?}"),
    }
}

/// A read-only mount takes read locks and asks what is in the way, but takes no write lock; a
/// lock type the server does not know is refused; and a mount holds only so many locks.
#[test]
fn locks_are_checked_by_mount_and_type_and_capped() {
    let server = Harness::start(&[]);
    assert_eq!(put_disk(&server, "d", json!({})).0, 201);
    let mut writer = server.connect(&server.token("d", true), "w").unwrap();
    writer.numbers();
    writer.commit(vec![create(ROOT_INO, "f", 2, Kind::File)], false);
    let mut reader = server.connect(&server.token("d", false), "r").unwrap();
    assert_eq!(lock(&mut reader, 2, 1, libc::F_WRLCK, false), libc::EROFS);
    assert_eq!(lock(&mut writer, 2, 1, libc::F_WRLCK, false), 0);
    assert_eq!(lock(&mut writer, 2, 1, libc::F_UNLCK, false), 0);
    assert_eq!(lock(&mut reader, 2, 1, libc::F_WRLCK, true), 0);
    assert_eq!(lock(&mut reader, 2, 1, libc::F_RDLCK, false), 0);
    assert_eq!(lock(&mut writer, 2, 1, 7, false), libc::EINVAL);
    for owner in 0..10_000 {
        assert_eq!(
            lock(&mut writer, 2, owner, libc::F_RDLCK, false),
            0,
            "{owner}"
        );
    }
    assert_eq!(
        lock(&mut writer, 2, 10_000, libc::F_RDLCK, false),
        libc::ENOLCK
    );
    assert_eq!(lock(&mut writer, 2, 3, libc::F_UNLCK, false), 0);
    assert_eq!(lock(&mut writer, 2, 10_000, libc::F_RDLCK, false), 0);
}

/// No request to a customer's bucket follows a redirect: not a listing, the question for the
/// bucket's region, or the signed write of a `dir/` object.
#[test]
fn bucket_redirects_are_not_followed() {
    let inner = Endpoint::start(|_, _| Some(("200 OK", String::new(), EMPTY_LISTING.to_string())));
    let to = inner.url.clone();
    let away = move || {
        let location = format!("location: {to}/latest/meta-data\r\n");
        Some(("307 Temporary Redirect", location, String::new()))
    };
    let everywhere = away.clone();
    let redirects = Endpoint::start(move |_, _| everywhere());
    let server = Harness::start(&["--allow-private-endpoints", "--plain-quiet-secs", "0"]);
    let mut body = redirects.bucket();
    assert_eq!(put_disk(&server, "a", json!({ "plain": body })).0, 502);
    body["region"] = Value::Null;
    assert_eq!(put_disk(&server, "b", json!({ "import": body })).0, 502);

    let lists = Endpoint::start(move |method, _| match method {
        "GET" => Some(("200 OK", String::new(), EMPTY_LISTING.to_string())),
        _ => away(),
    });
    let (status, answer) = put_disk(&server, "c", json!({ "plain": lists.bucket() }));
    assert_eq!(status, 201, "{answer}");
    let mut mount = server.connect(&server.token("c", true), "m").unwrap();
    mount.commit(vec![create(ROOT_INO, "empty", 0, Kind::Dir)], true);
    mount.bye();
    let deadline = Instant::now() + Duration::from_secs(10);
    let marker = |seen: &String| seen.starts_with("PUT ") && seen.ends_with("/empty/");
    while !lists.seen.lock().unwrap().iter().any(marker) {
        assert!(
            Instant::now() < deadline,
            "the dir/ object was never written"
        );
        std::thread::sleep(Duration::from_millis(50));
    }
    std::thread::sleep(Duration::from_millis(200));
    assert_eq!(
        inner.hits.load(Ordering::SeqCst),
        0,
        "a redirect was followed"
    );
}

/// An import whose listing failed is listed again by the next create, which then answers 201.
#[test]
fn an_import_that_was_not_listed_is_listed_on_retry() {
    let fails = Arc::new(AtomicBool::new(true));
    let failing = fails.clone();
    let bucket = Endpoint::start(move |_, target| {
        let whole = !target.contains("delimiter=");
        if whole && failing.load(Ordering::SeqCst) {
            return Some(("403 Forbidden", String::new(), String::new()));
        }
        Some(("200 OK", String::new(), EMPTY_LISTING.to_string()))
    });
    let mut server = Harness::start(&["--allow-private-endpoints"]);
    let body = json!({ "import": bucket.bucket(), "label": "kept" });
    assert_eq!(put_disk(&server, "imp", body.clone()).0, 502);
    let (_, status) = server.json("GET", "/v1/disks/imp", None);
    assert_eq!(status["import"]["state"], "listing", "{status}");
    server.wait_uploaded("imp");
    server.restart();
    assert_eq!(put_disk(&server, "imp", body.clone()).0, 502);
    fails.store(false, Ordering::SeqCst);
    // With the credentials there the server tries again too, and may be first.
    let (status, answer) = put_disk(&server, "imp", body.clone());
    assert!([200, 201].contains(&status), "{status} {answer}");
    assert_ne!(answer["import"]["state"], "listing", "{answer}");
    assert_eq!(put_disk(&server, "imp", body).0, 200);
}

/// An import leaves the key prefixes in `exclude` out: they are not on the disk, not copied
/// and not deleted from the bucket.
#[test]
fn an_import_leaves_excluded_prefixes_out() {
    let (dir, mut source) = bucket(&[
        "top",
        "chat/k1/a",
        "chat/k1/deep/b",
        "chat/k2/c",
        "chat/k10",
    ]);
    source["exclude"] = json!(["chat/k1/"]);
    let server = Harness::start(&[]);
    let (status, answer) = put_disk(&server, "base", json!({ "import": source }));
    assert_eq!(status, 201, "{answer}");
    assert_eq!(answer["import"]["files"], 3, "{answer}");
    assert_eq!(answer["import"]["exclude"], json!(["chat/k1/"]));
    assert_eq!(
        tree(&server, "base", "/", 100).0,
        ["/chat", "/chat/k10", "/chat/k2", "/chat/k2/c", "/top"]
    );
    let deadline = Instant::now() + Duration::from_secs(20);
    while server.json("GET", "/v1/disks/base", None).1["import"]["state"] != "complete" {
        assert!(Instant::now() < deadline, "the import never completed");
        std::thread::sleep(Duration::from_millis(50));
    }
    let (status, deleted) = server.json("POST", "/v1/disks/base/import/delete-source", None);
    assert_eq!((status, &deleted["deleted"]), (200, &json!(3)), "{deleted}");
    assert!(dir.path().join("b/chat/k1/deep/b").exists());
    assert!(!dir.path().join("b/chat/k2/c").exists());
    let mut bad = source.clone();
    bad["exclude"] = json!(["../"]);
    assert_eq!(put_disk(&server, "bad", json!({ "import": bad })).0, 400);
}

/// The disk list answers for a prefix, with what each disk holds: of open disks, of closed
/// ones, and after a restart that opened none.
#[test]
fn disks_are_listed_by_prefix_with_what_they_hold() {
    let mut server = Harness::start(&["--disk-idle-secs", "1"]);
    for disk in ["fs-a", "fs-a-1", "fs-b"] {
        assert_eq!(put_disk(&server, disk, json!({ "label": disk })).0, 201);
    }
    let path = "/v1/disks/fs-a-1/file?path=/dir/f";
    assert_eq!(server.http("PUT", path, Some(&[7; 1234]), &[]).0, 200);
    assert_eq!(server.json("DELETE", "/v1/disks/fs-a", None).0, 204);
    let expect = |server: &Harness, when: &str| {
        let (status, listed) = server.json("GET", "/v1/disks?prefix=fs-a&usage=1", None);
        assert_eq!(status, 200);
        assert_eq!(listed["disks"], json!(["fs-a-1"]), "{when}");
        assert_eq!(
            listed["labels"],
            json!({ "fs-a": "fs-a", "fs-a-1": "fs-a-1" }),
            "{when}"
        );
        assert!(
            listed["trash"]["fs-a"]["deleted_at"].is_u64(),
            "{when}: {listed}"
        );
        let held = json!({ "bytes": 1234, "owned_bytes": 1234, "shared_bytes": 0, "inodes": 3 });
        assert_eq!(listed["usage"]["fs-a-1"], held, "{when}: {listed}");
        assert_eq!(listed["usage"]["fs-a"]["bytes"], 0, "{when}: {listed}");
        assert_eq!(listed["usage"].as_object().unwrap().len(), 2, "{when}");
    };
    expect(&server, "open");
    let open = |server: &Harness| {
        let text = String::from_utf8(server.http("GET", "/metrics", None, &[]).1).unwrap();
        let line = text
            .lines()
            .find(|line| line.starts_with("file_system_open_disks "));
        line.unwrap().ends_with(" 0")
    };
    let deadline = Instant::now() + Duration::from_secs(20);
    while !open(&server) {
        assert!(Instant::now() < deadline, "the disks never closed");
        std::thread::sleep(Duration::from_millis(50));
    }
    expect(&server, "closed");
    // What a disk holds is noted in the store as it closes, which may take a moment longer.
    if let Some(store) = server.store.strip_prefix("file://") {
        let noted = |disk| {
            std::path::Path::new(store)
                .join("disks")
                .join(disk)
                .join("usage")
        };
        while !["fs-a", "fs-a-1"].iter().all(|disk| noted(disk).exists()) {
            assert!(Instant::now() < deadline, "the usage was never noted");
            std::thread::sleep(Duration::from_millis(20));
        }
    }
    server.restart();
    expect(&server, "after a restart");
    assert!(open(&server), "listing opened a disk");
    let (_, all) = server.json("GET", "/v1/disks", None);
    assert_eq!(all["disks"], json!(["fs-a-1", "fs-b"]));
    assert!(all.get("usage").is_none());
}

/// Every path of a recursive listing taken `limit` at a time, and how many pages that took.
fn tree(server: &Harness, disk: &str, dir: &str, limit: usize) -> (Vec<String>, usize) {
    let (mut paths, mut pages, mut cursor) = (Vec::new(), 0, String::new());
    loop {
        let path = format!("/v1/disks/{disk}/files?path={dir}&recursive=1&limit={limit}{cursor}");
        let (status, page) = server.json("GET", &path, None);
        assert_eq!(status, 200, "{page}");
        let files = page["files"].as_array().unwrap();
        assert!(files.len() <= limit);
        paths.extend(
            files
                .iter()
                .map(|file| file["path"].as_str().unwrap().to_string()),
        );
        pages += 1;
        match page["next_cursor"].as_str() {
            Some(next) => cursor = format!("&cursor={next}"),
            None => return (paths, pages),
        }
    }
}

/// A recursive listing brings every entry once, whatever the page size, a directory before
/// what is in it, also when the entry a page ended with is gone.
#[test]
fn a_tree_is_listed_page_by_page() {
    let server = Harness::start(&[]);
    assert_eq!(put_disk(&server, "d", json!({})).0, 201);
    let files = [
        "a/1", "a/b/2", "a/b/c/3", "a.txt", "a/z", "b", "x/y/w", "x/y-w",
    ];
    for file in files {
        let path = format!("/v1/disks/d/file?path=/{file}");
        assert_eq!(server.http("PUT", &path, Some(file.as_bytes()), &[]).0, 200);
    }
    let whole = [
        "/a", "/a/1", "/a/b", "/a/b/2", "/a/b/c", "/a/b/c/3", "/a/z", "/a.txt", "/b", "/x", "/x/y",
        "/x/y/w", "/x/y-w",
    ];
    for limit in [1, 2, 3, 5, 100] {
        let (paths, pages) = tree(&server, "d", "/", limit);
        assert_eq!(paths, whole, "limit {limit}");
        assert_eq!(pages, whole.len().div_ceil(limit), "limit {limit}");
    }
    assert_eq!(
        tree(&server, "d", "/a/b", 2).0,
        ["/a/b/2", "/a/b/c", "/a/b/c/3"]
    );
    let (_, page) = server.json("GET", "/v1/disks/d/files?path=/&recursive=1&limit=6", None);
    let last = &page["files"][5];
    assert_eq!(
        (&last["path"], &last["size"]),
        (&json!("/a/b/c/3"), &json!(7))
    );
    assert_eq!(
        server
            .http(
                "DELETE",
                "/v1/disks/d/file?path=/a/b&recursive=1",
                None,
                &[]
            )
            .0,
        200
    );
    let next = format!(
        "/v1/disks/d/files?path=/&recursive=1&limit=2&cursor={}",
        page["next_cursor"].as_str().unwrap()
    );
    let (_, page) = server.json("GET", &next, None);
    assert_eq!(
        (&page["files"][0]["path"], &page["files"][1]["path"]),
        (&json!("/a/z"), &json!("/a.txt"))
    );
    for bad in ["limit=0", "limit=10001", "cursor=%21"] {
        let path = format!("/v1/disks/d/files?path=/&recursive=1&{bad}");
        assert_eq!(server.json("GET", &path, None).0, 400, "{bad}");
    }
}

/// One call deletes a directory with everything in it, one with more entries than a commit
/// takes too, and nothing beside it.
#[test]
fn a_tree_is_deleted_in_one_call() {
    let server = Harness::start(&[]);
    assert_eq!(put_disk(&server, "d", json!({})).0, 201);
    let mut mount = server.connect(&server.token("d", true), "m").unwrap();
    let dirs = vec![
        create(ROOT_INO, "big", 2, Kind::Dir),
        create(2, "in", 3, Kind::Dir),
        create(ROOT_INO, "bigger", 4, Kind::File),
        create(3, "link", 5, Kind::Symlink),
    ];
    mount.numbers();
    mount.commit(dirs, false);
    commit_files(&mut mount, 3, 10, 12_000);
    commit_files(&mut mount, 2, 20_000, 9_000);
    mount.bye();
    let delete = |path: &str| server.json("DELETE", &format!("/v1/disks/d/file?path={path}"), None);
    assert_eq!(delete("/big").0, 409);
    assert_eq!(delete("/big&recursive=1&if_version=2-1").0, 400);
    let (status, answer) = delete("/big&recursive=1");
    assert_eq!(
        (status, &answer["deleted"]),
        (200, &json!(21_003)),
        "{answer}"
    );
    assert_eq!(tree(&server, "d", "/", 100).0, ["/bigger"]);
    assert_eq!(delete("/big&recursive=1").0, 404);
    assert_eq!(delete("/&recursive=1").0, 400);
    assert_eq!(delete("/bigger&recursive=1").1["deleted"], 1);
}

/// With `--max-snapshots` a disk keeps that many named checkpoints and refuses one more with
/// 507, also one a restore would save; without it there is no cap. The status says how many
/// bytes only checkpoints still hold, once a collection measured it.
#[test]
fn checkpoints_are_capped_and_their_bytes_counted() {
    let mut server = Harness::start(&["--max-snapshots", "2"]);
    assert_eq!(put_disk(&server, "d", json!({})).0, 201);
    let snapshot = |server: &Harness, name: &str| {
        server
            .json(
                "POST",
                "/v1/disks/d/snapshots",
                Some(json!({ "name": name })),
            )
            .0
    };
    let file = "/v1/disks/d/file?path=/f";
    assert_eq!(server.http("PUT", file, Some(&[1; 200_000]), &[]).0, 200);
    server.wait_uploaded("d");
    assert_eq!(
        (snapshot(&server, "one"), snapshot(&server, "two")),
        (201, 201)
    );
    assert_eq!(snapshot(&server, "three"), 507);
    let restore = "/v1/disks/d/snapshots/one/restore";
    assert_eq!(
        server
            .json("POST", &format!("{restore}?save_as=three"), None)
            .0,
        507
    );
    assert_eq!(server.json("POST", restore, None).0, 200);
    server.wait_uploaded("d");
    let held = |server: &Harness| {
        assert_eq!(server.json("POST", "/v1/disks/d/gc", None).0, 200);
        server.json("GET", "/v1/disks/d", None).1["checkpoint_bytes"]
            .as_u64()
            .unwrap()
    };
    assert!(held(&server) < 50_000, "bytes the head reads were counted");
    assert_eq!(server.http("DELETE", file, None, &[]).0, 200);
    server.wait_uploaded("d");
    let bytes = held(&server);
    assert!((200_000..250_000).contains(&bytes), "{bytes}");
    assert_eq!(
        server.json("DELETE", "/v1/disks/d/snapshots/one", None).0,
        204
    );
    assert_eq!(snapshot(&server, "three"), 201);
    server.restart_with(&[]);
    assert_eq!(snapshot(&server, "four"), 201);
}

/// A directory renamed onto the parent of an excluded prefix may not bring a file to the
/// prefix's place: the refused rename leaves both where they were.
#[test]
fn a_rename_puts_no_file_at_an_excluded_prefix() {
    let (_dir, mut store) = bucket(&[]);
    store["exclude"] = json!(["chat/k1/"]);
    let server = Harness::start(&[]);
    assert_eq!(put_disk(&server, "base", json!({ "plain": store })).0, 201);
    for file in ["other/k1", "fine/k2"] {
        let path = format!("/v1/disks/base/file?path=/{file}");
        assert_eq!(server.http("PUT", &path, Some(b"x"), &[]).0, 200);
    }
    let rename = |from: &str, to: &str| {
        server
            .json(
                "POST",
                "/v1/disks/base/rename",
                Some(json!({ "from": from, "to": to })),
            )
            .0
    };
    assert_eq!(rename("/other", "/chat"), 403);
    assert_eq!(rename("/fine", "/chat"), 200);
    let paths: BTreeSet<String> = tree(&server, "base", "/", 100).0.into_iter().collect();
    let left = ["/chat", "/chat/k2", "/other", "/other/k1"];
    assert_eq!(paths, left.map(str::to_string).into());
}

/// A file the API makes without a mode can be used by whoever the disk's root lets write: it
/// gets the root's read and write bits, in folders made for it too, which take their parent's
/// mode. A file that exists keeps its own.
#[test]
fn a_new_file_takes_its_mode_from_the_root() {
    let server = Harness::start(&[]);
    for (disk, root, file, dir) in [
        ("open", 0o777, 0o666, 0o777),
        ("usual", 0o755, 0o644, 0o755),
        ("closed", 0o700, 0o600, 0o700),
    ] {
        let made = server.json("PUT", &format!("/v1/disks/{disk}?mode={root}"), None);
        assert_eq!(made.0, 201);
        let send = |method: &str, query: &str| {
            let path = format!("/v1/disks/{disk}/file?path={query}");
            assert_eq!(
                server.http(method, &path, Some(b"x"), &[]).0,
                200,
                "{query}"
            );
        };
        let mode = |dir: &str, name: &str| {
            let path = format!("/v1/disks/{disk}/files?path={dir}");
            let listed = server.json("GET", &path, None).1;
            let entry = listed["files"].as_array().unwrap().iter();
            let mut entry = entry.filter(|entry| entry["name"] == name);
            entry.next().unwrap()["mode"].as_u64().unwrap()
        };
        send("PUT", "/put");
        send("PUT", "/made/for/it");
        send("POST", "/appended&append=1&create=1");
        send("PUT", "/asked&mode=384");
        send("PUT", "/asked");
        assert_eq!(mode("/", "put"), file, "{disk}");
        assert_eq!(mode("/", "appended"), file, "{disk}");
        assert_eq!(mode("/made/for", "it"), file, "{disk}");
        assert_eq!(mode("/", "made"), dir, "{disk}");
        assert_eq!(mode("/made", "for"), dir, "{disk}");
        assert_eq!(mode("/", "asked"), 0o600, "{disk}");
    }
}
