//! Plain disks: files kept as ordinary objects in a bucket of the disk's own. The fast tests use
//! a `file://` bucket. `real_bucket_round_trip` and the tests that use `Bucket::from_env` run
//! against S3 or R2 when `BYEOL_PLAIN_TEST_STORE` names a prefix there; credentials come from
//! `AWS_*`.

mod common;
mod support;

use byeol::proto::{Kind, Lease, Node, ROOT_INO, Request, Response, unix_now};
use common::s3::FakeS3;
use common::{Harness, create};
use serde_json::json;
use std::fs;
use std::io::Write;
use std::os::unix::fs::{MetadataExt, symlink};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};
use support::Mount;

const FAST: [&str; 4] = ["--plain-quiet-secs", "1", "--plain-relist-secs", "2"];
const SLOW_QUIET: [&str; 4] = ["--plain-quiet-secs", "600", "--plain-relist-secs", "600"];

/// A `file://` bucket in a temporary directory, with the prefix `plain-test`. From
/// `Bucket::from_env` it is instead a prefix of its own below `BYEOL_PLAIN_TEST_STORE`.
struct Bucket {
    dir: tempfile::TempDir,
    s3: Option<S3>,
}

/// A prefix in a real bucket, emptied when the test ends. Keys come from `AWS_*`.
struct S3 {
    store: String,
    region: String,
    endpoint: Option<String>,
}

impl Bucket {
    fn new() -> Bucket {
        Bucket {
            dir: tempfile::tempdir().unwrap(),
            s3: None,
        }
    }

    /// A real bucket when `BYEOL_PLAIN_TEST_STORE` is set, a `file://` one otherwise.
    fn from_env() -> Bucket {
        let mut bucket = Bucket::new();
        let Ok(base) = std::env::var("BYEOL_PLAIN_TEST_STORE") else {
            return bucket;
        };
        let unique = bucket
            .dir
            .path()
            .file_name()
            .unwrap()
            .to_string_lossy()
            .trim_start_matches('.')
            .to_lowercase();
        bucket.s3 = Some(S3 {
            store: format!("{}/{unique}", base.trim_end_matches('/')),
            region: std::env::var("BYEOL_PLAIN_TEST_REGION").unwrap(),
            endpoint: std::env::var("BYEOL_PLAIN_TEST_ENDPOINT").ok(),
        });

        bucket
    }

    /// A credentials PUT for a real bucket after a restart: its keys with the store they are for.
    fn credentials_update(&self) -> Option<serde_json::Value> {
        let s3 = self.s3.as_ref()?;
        let mut update = self.credentials()?;
        update["store"] = json!(s3.store);
        update["region"] = json!(s3.region);
        update["endpoint"] = json!(s3.endpoint);

        Some(update)
    }

    /// The keys a real bucket needs.
    fn credentials(&self) -> Option<serde_json::Value> {
        self.s3.as_ref()?;

        Some(json!({
            "access_key_id": std::env::var("AWS_ACCESS_KEY_ID").unwrap(),
            "secret_access_key": std::env::var("AWS_SECRET_ACCESS_KEY").unwrap(),
            "session_token": std::env::var("AWS_SESSION_TOKEN").ok(),
            "expires_at": unix_now() + 3600,
        }))
    }

    fn object(&self, key: &str) -> Option<Vec<u8>> {
        match &self.s3 {
            Some(s3) => s3.aws(&["s3", "cp", &format!("{}/{key}", s3.store), "-"], b""),
            None => fs::read(self.root().join(key)).ok(),
        }
    }

    /// Every object below the prefix with its bytes, as sorted `key=content` lines. `file://`
    /// only.
    fn objects(&self) -> Vec<String> {
        let mut found = Vec::new();
        walk(&self.root(), "", &mut found);
        found.sort();

        found
    }

    /// The `plain` part of a disk create for this bucket.
    fn plain(&self) -> serde_json::Value {
        let Some(s3) = &self.s3 else {
            return json!({ "store": self.url() });
        };
        let mut plain = json!({
            "store": s3.store,
            "region": s3.region,
            "credentials": self.credentials(),
        });
        if let Some(endpoint) = &s3.endpoint {
            plain["endpoint"] = json!(endpoint);
        }

        plain
    }

    fn root(&self) -> PathBuf {
        self.dir.path().join("plain-test")
    }

    fn url(&self) -> String {
        format!("file://{}", self.root().display())
    }

    fn write(&self, key: &str, body: &[u8]) {
        if let Some(s3) = &self.s3 {
            let wrote = s3.aws(&["s3", "cp", "-", &format!("{}/{key}", s3.store)], body);
            assert!(wrote.is_some(), "aws s3 cp to {key} failed");
            return;
        }
        let path = self.root().join(key);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, body).unwrap();
    }
}

impl S3 {
    /// Runs the aws CLI in this bucket's region with `input` on stdin. None when it fails.
    fn aws(&self, args: &[&str], input: &[u8]) -> Option<Vec<u8>> {
        let mut command = Command::new("aws");
        command.args(args).args(["--region", &self.region]);
        if let Some(endpoint) = &self.endpoint {
            command.args(["--endpoint-url", endpoint]);
        }
        let mut child = command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .unwrap();
        child.stdin.take().unwrap().write_all(input).unwrap();
        let output = child.wait_with_output().unwrap();

        output.status.success().then_some(output.stdout)
    }
}

impl Drop for S3 {
    fn drop(&mut self) {
        let prefix = format!("{}/", self.store);
        self.aws(&["s3", "rm", "--recursive", "--quiet", &prefix], b"");
    }
}

fn create_plain(server: &Harness, disk: &str, plain: serde_json::Value) -> serde_json::Value {
    let (status, body) = server.json(
        "PUT",
        &format!("/v1/disks/{disk}?mode=511"),
        Some(json!({ "plain": plain })),
    );
    assert_eq!(status, 201, "{body}");

    body
}

fn eventually(what: &str, limit: Duration, mut check: impl FnMut() -> bool) -> Duration {
    let started = Instant::now();
    while !check() {
        assert!(started.elapsed() < limit, "{what}: not within {limit:?}");
        std::thread::sleep(Duration::from_millis(50));
    }

    started.elapsed()
}

fn head_seq(server: &Harness, disk: &str) -> u64 {
    let (_, status) = server.json("GET", &format!("/v1/disks/{disk}"), None);

    status["head_seq"].as_u64().unwrap()
}

/// The inode of `name` in the root directory of `tree`.
fn ino_of(tree: &[Node], name: &str) -> u64 {
    let root = tree.iter().find(|node| node.attr.ino == ROOT_INO).unwrap();
    let entries = root.entries.as_ref().unwrap();

    entries
        .iter()
        .find(|(entry, _)| entry == name.as_bytes())
        .unwrap()
        .1
}

fn pending(server: &Harness, disk: &str) -> u64 {
    let (_, status) = server.json("GET", &format!("/v1/disks/{disk}"), None);

    status["plain"]["pending"].as_u64().unwrap()
}

fn put_file(server: &Harness, disk: &str, path: &str, body: &[u8]) {
    let (status, answer) = server.http(
        "PUT",
        &format!("/v1/disks/{disk}/file?path={path}"),
        Some(body),
        &[],
    );
    assert_eq!(status, 200, "{}", String::from_utf8_lossy(&answer));
}

fn read_file(server: &Harness, disk: &str, path: &str) -> (u16, Vec<u8>) {
    server.http(
        "GET",
        &format!("/v1/disks/{disk}/file?path={path}"),
        None,
        &[],
    )
}

fn walk(dir: &Path, prefix: &str, found: &mut Vec<String>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let key = format!("{prefix}{}", entry.file_name().to_string_lossy());
        match (entry.file_type(), fs::read(entry.path())) {
            (Ok(kind), _) if kind.is_dir() => walk(&entry.path(), &format!("{key}/"), found),
            (_, Ok(body)) => found.push(format!("{key}={}", String::from_utf8_lossy(&body))),
            // The store renames its temporary files into place while the test looks.
            _ => {}
        }
    }
}

#[test]
fn files_reach_the_bucket_as_plain_objects() {
    let bucket = Bucket::new();
    let server = Harness::start(&FAST);
    let created = create_plain(&server, "own", json!({ "store": bucket.url() }));
    assert_eq!(created["plain"]["store"], bucket.url());
    assert_eq!(created["plain"]["credentials"], "valid");

    put_file(&server, "own", "/docs/api.txt", b"written through the api");
    let took = eventually(
        "the api write in the bucket",
        Duration::from_secs(10),
        || bucket.object("docs/api.txt").as_deref() == Some(&b"written through the api"[..]),
    );
    assert!(
        took >= Duration::from_millis(500),
        "went up before the file was quiet: {took:?}"
    );

    let Some(mount) = Mount::start(&server.mounts_address(), &server.token("own", true), &[])
    else {
        return;
    };
    let root = mount.path();
    fs::create_dir_all(root.join("notes")).unwrap();
    fs::write(root.join("notes/one.txt"), b"first note").unwrap();
    fs::write(root.join("notes/two.txt"), b"second note").unwrap();
    fs::write(root.join("big.bin"), vec![7u8; 3 << 20]).unwrap();
    symlink("notes/one.txt", root.join("latest")).unwrap();
    fs::hard_link(root.join("notes/two.txt"), root.join("two-again.txt")).unwrap();
    eventually(
        "the mount's files in the bucket",
        Duration::from_secs(15),
        || {
            bucket.object("notes/two.txt").as_deref() == Some(&b"second note"[..])
                && bucket.object("two-again.txt").as_deref() == Some(&b"second note"[..])
                && bucket.object("latest").as_deref() == Some(&b"notes/one.txt"[..])
                && bucket
                    .object("big.bin")
                    .is_some_and(|body| body == vec![7u8; 3 << 20])
        },
    );

    fs::rename(root.join("notes/one.txt"), root.join("notes/renamed.txt")).unwrap();
    fs::remove_file(root.join("docs/api.txt")).unwrap();
    fs::write(root.join("notes/two.txt"), b"second note, edited").unwrap();
    eventually(
        "rename, delete and edit in the bucket",
        Duration::from_secs(15),
        || {
            bucket.objects()
                == vec![
                    format!("big.bin={}", String::from_utf8_lossy(&vec![7u8; 3 << 20])),
                    "latest=notes/one.txt".to_string(),
                    "notes/renamed.txt=first note".to_string(),
                    "notes/two.txt=second note, edited".to_string(),
                    "two-again.txt=second note, edited".to_string(),
                ]
        },
    );
    assert_eq!(
        fs::read_link(root.join("latest")).unwrap(),
        PathBuf::from("notes/one.txt")
    );
    assert_eq!(pending(&server, "own"), 0);
}

#[test]
fn swapped_files_reach_the_bucket_swapped() {
    let bucket = Bucket::new();
    let server = Harness::start(&FAST);
    create_plain(&server, "own", json!({ "store": bucket.url() }));
    put_file(&server, "own", "/a.txt", b"content of a");
    put_file(&server, "own", "/b.txt", b"content of b");
    eventually("both files in the bucket", Duration::from_secs(10), || {
        bucket.objects()
            == vec![
                "a.txt=content of a".to_string(),
                "b.txt=content of b".to_string(),
            ]
    });

    for (from, to) in [
        ("/a.txt", "/t.txt"),
        ("/b.txt", "/a.txt"),
        ("/t.txt", "/b.txt"),
    ] {
        let (status, _) = server.json(
            "POST",
            "/v1/disks/own/rename",
            Some(json!({ "from": from, "to": to })),
        );
        assert_eq!(status, 200);
    }
    eventually("the swap in the bucket", Duration::from_secs(15), || {
        bucket.objects()
            == vec![
                "a.txt=content of b".to_string(),
                "b.txt=content of a".to_string(),
            ]
    });
    assert_eq!(read_file(&server, "own", "/a.txt").1, b"content of b");
    assert_eq!(pending(&server, "own"), 0);
}

/// Files swapped by renames form a cycle that the mirror breaks by copying one of them to the
/// data dir. Both files are edited while that copy holds their old bytes: the copy stops instead
/// of writing them over an acknowledged edit, and the edits reach the bucket. The
/// `pause-localize` hook holds the copy for 6 s before its first commit.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn edit_during_a_cycle_copy_is_kept() {
    let bucket = Bucket::new();
    let server = Harness::start_with_env(&FAST, &[("BYEOL_FAULT", "pause-localize")]);
    create_plain(&server, "own", json!({ "store": bucket.url() }));
    put_file(&server, "own", "/a.txt", b"content of a");
    put_file(&server, "own", "/b.txt", b"content of b");
    eventually("both files in the bucket", Duration::from_secs(10), || {
        bucket.objects()
            == vec![
                "a.txt=content of a".to_string(),
                "b.txt=content of b".to_string(),
            ]
    });
    for (from, to) in [
        ("/a.txt", "/t.txt"),
        ("/b.txt", "/a.txt"),
        ("/t.txt", "/b.txt"),
    ] {
        let renamed = server.json(
            "POST",
            "/v1/disks/own/rename",
            Some(json!({ "from": from, "to": to })),
        );
        assert_eq!(renamed.0, 200);
    }
    std::thread::sleep(Duration::from_millis(3500));
    put_file(
        &server,
        "own",
        "/a.txt",
        b"a edited while the cycle was copied",
    );
    put_file(
        &server,
        "own",
        "/b.txt",
        b"b edited while the cycle was copied",
    );

    let took = eventually("the edits in the bucket", Duration::from_secs(20), || {
        bucket.objects()
            == vec![
                "a.txt=a edited while the cycle was copied".to_string(),
                "b.txt=b edited while the cycle was copied".to_string(),
            ]
    });
    assert_eq!(
        read_file(&server, "own", "/a.txt").1,
        b"a edited while the cycle was copied"
    );
    assert_eq!(
        read_file(&server, "own", "/b.txt").1,
        b"b edited while the cycle was copied"
    );
    assert_eq!(pending(&server, "own"), 0);
    println!("the edits were in the bucket {took:?} after they were made");
}

/// A base disk that excludes `agent/` neither lists nor makes anything there, and mounts on it
/// never work ahead, so the refusal reaches them; a second disk at `agent/` sees and owns those
/// keys. Sending the config again with another `exclude` changes it.
#[test]
fn excluded_prefix_belongs_to_another_disk() {
    let bucket = Bucket::new();
    bucket.write("top.txt", b"base file");
    bucket.write("agent/x.txt", b"agent file");
    let server = Harness::start(&FAST);
    let base = json!({ "store": bucket.url(), "exclude": ["agent/"] });
    let status = create_plain(&server, "base", base);
    assert_eq!(status["plain"]["exclude"], json!(["agent/"]));
    let names = |disk: &str| {
        let (_, listing) = server.json("GET", &format!("/v1/disks/{disk}/files?path=/"), None);
        let files = listing["files"].as_array().unwrap().iter();
        let names = files.map(|file| file["name"].as_str().unwrap().to_string());

        names.collect::<Vec<String>>()
    };
    assert_eq!(names("base"), vec!["top.txt"]);
    assert_eq!(read_file(&server, "base", "/agent/x.txt").0, 404);
    let refused = server.http(
        "PUT",
        "/v1/disks/base/file?path=/agent/y.txt",
        Some(b"no"),
        &[],
    );
    assert_eq!(
        (refused.0, String::from_utf8(refused.1).unwrap()),
        (
            403,
            r#"{"error":"that path belongs to another disk"}"#.to_string()
        )
    );

    let mut mount = server
        .connect(&server.token("base", true), "mount")
        .unwrap();
    assert_eq!(mount.lease, Lease::Shared);
    let file = create(ROOT_INO, "agent", 0, Kind::File);
    assert_eq!(mount.commit_error(vec![file]), libc::EACCES);
    let point = mount.commit_create(ROOT_INO, "agent", Kind::Dir);
    let inside = create(point, "y.txt", 0, Kind::File);
    assert_eq!(mount.commit_error(vec![inside]), libc::EACCES);
    mount.bye();

    create_plain(
        &server,
        "iso",
        json!({ "store": format!("{}/agent", bucket.url()) }),
    );
    assert_eq!(read_file(&server, "iso", "/x.txt").1, b"agent file");
    put_file(&server, "iso", "/y.txt", b"made by the agent disk");
    put_file(&server, "base", "/top.txt", b"base file, changed");
    eventually("both disks in the bucket", Duration::from_secs(15), || {
        bucket.objects()
            == vec![
                "agent/x.txt=agent file".to_string(),
                "agent/y.txt=made by the agent disk".to_string(),
                "top.txt=base file, changed".to_string(),
            ]
    });
    std::thread::sleep(Duration::from_secs(3));
    assert_eq!(bucket.objects().len(), 3);
    assert_eq!(names("base"), vec!["agent", "top.txt"]);
    assert_eq!(pending(&server, "base"), 0);

    let bad = json!({ "plain": { "store": bucket.url(), "exclude": ["../"] } });
    assert_eq!(server.json("PUT", "/v1/disks/base", Some(bad)).0, 400);
    let open = json!({ "plain": { "store": bucket.url(), "exclude": [] } });
    let (status, answer) = server.json("PUT", "/v1/disks/base", Some(open));
    assert_eq!((status, &answer["plain"]["exclude"]), (200, &json!([])));
    eventually(
        "agent/ listed on the base disk",
        Duration::from_secs(10),
        || read_file(&server, "base", "/agent/y.txt") == (200, b"made by the agent disk".to_vec()),
    );
}

#[test]
fn unmount_sends_files_up_without_waiting_for_quiet() {
    let bucket = Bucket::new();
    let server = Harness::start(&SLOW_QUIET);
    create_plain(&server, "own", json!({ "store": bucket.url() }));
    let Some(mount) = Mount::start(&server.mounts_address(), &server.token("own", true), &[])
    else {
        return;
    };
    fs::write(mount.path().join("draft.md"), b"not quiet for ten minutes").unwrap();
    std::thread::sleep(Duration::from_secs(3));
    assert_eq!(
        bucket.object("draft.md"),
        None,
        "went up before the quiet delay"
    );
    assert_eq!(pending(&server, "own"), 1);

    let (clean, printed) = mount.stop();
    assert!(clean, "{printed}");
    let took = eventually(
        "the file in the bucket after unmount",
        Duration::from_secs(10),
        || bucket.object("draft.md").as_deref() == Some(&b"not quiet for ten minutes"[..]),
    );
    println!("in the bucket {took:?} after unmount");
}

#[test]
fn existing_objects_are_imported_and_followed() {
    let bucket = Bucket::new();
    let big: Vec<u8> = (0..(2u32 << 20)).map(|at| (at % 251) as u8).collect();
    bucket.write("readme.md", b"from before");
    bucket.write("data/big.bin", &big);
    bucket.write("data/deep/leaf.txt", b"leaf");
    let server = Harness::start(&FAST);
    create_plain(&server, "own", json!({ "store": bucket.url() }));

    let (_, listing) = server.json("GET", "/v1/disks/own/files?path=/data", None);
    let names: Vec<(&str, &str, u64, u64)> = listing["files"]
        .as_array()
        .unwrap()
        .iter()
        .map(|entry| {
            (
                entry["name"].as_str().unwrap(),
                entry["kind"].as_str().unwrap(),
                entry["size"].as_u64().unwrap(),
                entry["mode"].as_u64().unwrap(),
            )
        })
        .collect();
    assert_eq!(
        names,
        vec![
            ("big.bin", "file", big.len() as u64, 0o666),
            ("deep", "dir", 0, 0o777)
        ]
    );
    let ranged = server.http(
        "GET",
        "/v1/disks/own/file?path=/data/big.bin",
        None,
        &[("Range", "bytes=1000000-1000009")],
    );
    assert_eq!(
        (ranged.0, ranged.1.as_slice()),
        (206, &big[1_000_000..1_000_010])
    );
    assert_eq!(read_file(&server, "own", "/readme.md").1, b"from before");
    let (_, top) = server.json("GET", "/v1/disks/own/files?path=/", None);
    let readme = top["files"]
        .as_array()
        .unwrap()
        .iter()
        .find(|entry| entry["name"] == "readme.md")
        .unwrap();
    let object = fs::metadata(bucket.root().join("readme.md")).unwrap();
    assert_eq!(
        readme["mtime_ns"].as_i64().unwrap(),
        object.mtime() * 1_000_000_000 + object.mtime_nsec()
    );
    assert_eq!(pending(&server, "own"), 0, "imported objects went up again");

    let Some(mount) = Mount::start(&server.mounts_address(), &server.token("own", true), &[])
    else {
        return;
    };
    let root = mount.path();
    assert_eq!(fs::read(root.join("data/big.bin")).unwrap(), big);
    assert_eq!(
        fs::metadata(root.join("readme.md")).unwrap().mode() & 0o7777,
        0o666
    );
    bucket.write("readme.md", b"changed in the bucket by another tool");
    bucket.write("added.txt", b"new in the bucket");
    fs::remove_file(bucket.root().join("data/deep/leaf.txt")).unwrap();
    let took = eventually(
        "the bucket's changes on the live mount",
        Duration::from_secs(20),
        || {
            fs::read(root.join("readme.md")).ok().as_deref()
                == Some(&b"changed in the bucket by another tool"[..])
                && fs::read(root.join("added.txt")).ok().as_deref()
                    == Some(&b"new in the bucket"[..])
                && !root.join("data/deep").exists()
        },
    );
    println!("bucket changes seen on the mount after {took:?}");
    assert_eq!(pending(&server, "own"), 0);
}

#[test]
fn newer_change_wins_between_a_mount_and_the_bucket() {
    let bucket = Bucket::new();
    bucket.write("shared.txt", b"version one");
    let server = Harness::start(&["--plain-quiet-secs", "600", "--plain-relist-secs", "3"]);
    create_plain(&server, "own", json!({ "store": bucket.url() }));

    put_file(&server, "own", "/shared.txt", b"local edit, not up yet");
    std::thread::sleep(Duration::from_millis(1100));
    bucket.write("shared.txt", b"newer write in the bucket");
    eventually(
        "the newer bucket write wins",
        Duration::from_secs(15),
        || read_file(&server, "own", "/shared.txt").1 == b"newer write in the bucket",
    );

    bucket.write("other.txt", b"older write in the bucket");
    std::thread::sleep(Duration::from_millis(20));
    put_file(&server, "own", "/other.txt", b"newer local edit");
    std::thread::sleep(Duration::from_secs(7));
    assert_eq!(
        read_file(&server, "own", "/other.txt").1,
        b"newer local edit"
    );
    assert_eq!(
        bucket.object("other.txt").as_deref(),
        Some(&b"older write in the bucket"[..])
    );
    let (status, _) = server.json("DELETE", "/v1/disks/own?purge=1", None);
    assert_eq!(status, 204);
    assert_eq!(
        bucket.object("other.txt").as_deref(),
        Some(&b"newer local edit"[..])
    );
}

#[test]
fn expired_credentials_pause_uploads_until_new_ones_come() {
    let bucket = Bucket::new();
    bucket.write("old.txt", b"needs the bucket to be read");
    let server = Harness::start(&FAST);
    let keys = |expires_at: u64| {
        json!({
            "access_key_id": "test-key",
            "secret_access_key": "test-secret",
            "expires_at": expires_at,
        })
    };
    create_plain(
        &server,
        "own",
        json!({ "store": bucket.url(), "credentials": keys(unix_now() + 2) }),
    );
    let config = fs::read_to_string(server.data_dir.join("disks/own/plain.json")).unwrap();
    assert_eq!(
        config,
        format!(
            r#"{{"store":"{}","region":null,"endpoint":null}}"#,
            bucket.url()
        )
    );
    std::thread::sleep(Duration::from_secs(3));
    put_file(
        &server,
        "own",
        "/while-expired.txt",
        b"kept on the data dir",
    );
    let (_, status) = server.json("GET", "/v1/disks/own", None);
    assert_eq!(status["plain"]["credentials"], "expired");
    let mut client = server
        .connect(&server.token("own", false), "reader")
        .unwrap();
    let old = client
        .tree()
        .iter()
        .find(|node| node.attr.size == 27)
        .unwrap()
        .attr
        .ino;
    let refused = client.request(&Request::Read {
        ino: old,
        offset: 0,
        len: 100,
    });
    assert!(
        matches!(
            refused,
            Response::Error {
                code: libc::EIO,
                ..
            }
        ),
        "{refused:?}"
    );
    std::thread::sleep(Duration::from_secs(3));
    assert_eq!(bucket.object("while-expired.txt"), None);
    assert_eq!(pending(&server, "own"), 1);

    let mut update = keys(unix_now() + 600);
    let refused = server.json("PUT", "/v1/disks/own/credentials", Some(update.clone()));
    assert_eq!(refused, (409, json!({ "error": "store mismatch" })));
    update["store"] = json!(bucket.url());
    for (store, region) in [
        ("file:///somewhere/else", None),
        (bucket.url().as_str(), Some("eu-west-1")),
    ] {
        let mut elsewhere = update.clone();
        elsewhere["store"] = json!(store);
        elsewhere["region"] = json!(region);
        let refused = server.json("PUT", "/v1/disks/own/credentials", Some(elsewhere));
        assert_eq!(refused, (409, json!({ "error": "store mismatch" })));
    }
    let (status, _) = server.json("PUT", "/v1/disks/own/credentials", Some(update));
    assert_eq!(status, 204);
    let took = eventually(
        "the paused upload after new credentials",
        Duration::from_secs(10),
        || bucket.object("while-expired.txt").as_deref() == Some(&b"kept on the data dir"[..]),
    );
    println!("uploaded {took:?} after the credentials PUT");
    assert_eq!(client.read(old, 0, 100), b"needs the bucket to be read");
}

#[test]
fn checkpoints_are_refused_on_plain_disks() {
    let bucket = Bucket::new();
    let server = Harness::start(&FAST);
    create_plain(&server, "own", json!({ "store": bucket.url() }));
    let message = "checkpoints are not available on a workspace in your own bucket";
    let calls = [
        (
            "POST",
            "/v1/disks/own/snapshots",
            Some(json!({ "name": "s1" })),
        ),
        ("GET", "/v1/disks/own/snapshots", None),
        (
            "POST",
            "/v1/disks/own/branches",
            Some(json!({ "new_disk": "copy" })),
        ),
        ("POST", "/v1/disks/own/snapshots/s1/restore", None),
        ("DELETE", "/v1/disks/own/snapshots/s1", None),
        ("GET", "/v1/disks/own/diff?from=s1", None),
    ];
    for (method, path, body) in calls {
        let (status, answer) = server.json(method, path, body);
        assert_eq!(
            (status, answer["error"].as_str()),
            (409, Some(message)),
            "{method} {path}"
        );
    }
    let (status, answer) = server.json(
        "PUT",
        "/v1/disks/own",
        Some(json!({ "plain": { "store": "file:///somewhere/else" } })),
    );
    assert_eq!(status, 409, "{answer}");
    assert_eq!(server.json("PUT", "/v1/disks/own", None).0, 200);
}

#[test]
fn killed_server_reopens_the_plain_disk_and_finishes_uploads() {
    let bucket = Bucket::new();
    let mut server = Harness::start(&SLOW_QUIET);
    create_plain(&server, "own", json!({ "store": bucket.url() }));
    put_file(&server, "own", "/a/one.txt", b"one");
    put_file(&server, "own", "/a/two.txt", b"two");
    let (status, _) = server.json(
        "POST",
        "/v1/disks/own/rename",
        Some(json!({ "from": "/a/two.txt", "to": "/b/two.txt" })),
    );
    assert_eq!(status, 200);
    std::thread::sleep(Duration::from_secs(1));
    assert_eq!(bucket.objects(), Vec::<String>::new());

    server.kill();
    server.restart_with(&FAST);
    let (_, disks) = server.json("GET", "/v1/disks", None);
    assert_eq!(disks["disks"], json!(["own"]));
    let took = eventually(
        "pending uploads after the restart",
        Duration::from_secs(15),
        || bucket.objects() == vec!["a/one.txt=one".to_string(), "b/two.txt=two".to_string()],
    );
    println!("pending uploads in the bucket {took:?} after the restart");
    assert_eq!(read_file(&server, "own", "/b/two.txt").1, b"two");
    assert_eq!(pending(&server, "own"), 0);
}

/// A removed file that a mount still holds reads as it was: its object is not deleted while the
/// mount holds it, and its bytes move to the data dir before another file overwrites the object.
/// Runs against a real bucket too, see `Bucket::from_env`.
#[test]
fn removed_file_stays_readable_while_a_mount_holds_it() {
    let bucket = Bucket::from_env();
    bucket.write("gone.txt", b"deleted while held");
    bucket.write("over.txt", b"renamed over while held");
    let server = Harness::start(&FAST);
    create_plain(&server, "own", bucket.plain());
    put_file(&server, "own", "/new.txt", b"takes the place of over.txt");
    let mut reader = server
        .connect(&server.token("own", false), "reader")
        .unwrap();
    let tree = reader.tree();
    let (gone, over) = (ino_of(&tree, "gone.txt"), ino_of(&tree, "over.txt"));

    let (status, _) = server.http("DELETE", "/v1/disks/own/file?path=/gone.txt", None, &[]);
    assert_eq!(status, 200);
    let (status, _) = server.json(
        "POST",
        "/v1/disks/own/rename",
        Some(json!({ "from": "/new.txt", "to": "/over.txt" })),
    );
    assert_eq!(status, 200);
    let took = eventually(
        "over.txt replaced in the bucket",
        Duration::from_secs(30),
        || {
            bucket.object("over.txt").as_deref() == Some(&b"takes the place of over.txt"[..])
                && bucket.object("new.txt").is_none()
        },
    );
    std::thread::sleep(Duration::from_secs(3));
    assert_eq!(reader.read(gone, 0, 100), b"deleted while held");
    assert_eq!(reader.read(over, 0, 100), b"renamed over while held");
    assert_eq!(
        bucket.object("gone.txt").as_deref(),
        Some(&b"deleted while held"[..])
    );

    reader.pull(head_seq(&server, "own"), false);
    let released = eventually(
        "gone.txt deleted once no mount holds it",
        Duration::from_secs(30),
        || bucket.object("gone.txt").is_none() && pending(&server, "own") == 0,
    );
    println!("over.txt replaced after {took:?}, gone.txt deleted {released:?} after the release");
}

/// A crash between an upload and its bookkeeping leaves an object in the bucket that is newer
/// than a durable edit made during the upload: after the restart the edit wins and goes up.
/// The `crash-in-upload` hook holds the upload for 6 s before its PUT and crashes after it.
/// Runs against a real bucket too, see `Bucket::from_env`.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn crash_after_an_upload_keeps_the_later_edit() {
    let bucket = Bucket::from_env();
    let mut server = Harness::start_with_env(&FAST, &[("BYEOL_FAULT", "crash-in-upload")]);
    create_plain(&server, "own", bucket.plain());
    let (first, later) = (
        &b"first version"[..],
        &b"second version, durable before the crash"[..],
    );
    put_file(&server, "own", "/log.txt", first);
    std::thread::sleep(Duration::from_millis(3500));
    put_file(&server, "own", "/log.txt", later);
    eventually(
        "the server stopped by the fault",
        Duration::from_secs(30),
        || server.exited(),
    );
    assert_eq!(
        bucket.object("log.txt").as_deref(),
        Some(first),
        "the upload did not hold the first version"
    );

    server.restart_with(&FAST);
    if let Some(credentials) = bucket.credentials_update() {
        let (status, _) = server.json("PUT", "/v1/disks/own/credentials", Some(credentials));
        assert_eq!(status, 204);
    }
    let took = eventually(
        "the later edit on the disk and in the bucket",
        Duration::from_secs(30),
        || {
            read_file(&server, "own", "/log.txt").1 == later
                && bucket.object("log.txt").as_deref() == Some(later)
        },
    );
    assert_eq!(pending(&server, "own"), 0);
    println!("the later edit was in the bucket {took:?} after the restart");
}

/// A file that reads its first bytes from an imported object, appended to, is caught by a crash
/// after its upload replaced that object while a later append was durable. After the restart
/// the bytes it never changed are read from the new object, which holds them at the same
/// offsets, and the whole file with the later append reaches the bucket. The `crash-in-upload`
/// hook holds the upload for 6 s before its PUT and crashes after it. Runs against a real bucket
/// too, see `Bucket::from_env`.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn crash_after_an_upload_keeps_the_bytes_the_file_never_changed() {
    let bucket = Bucket::from_env();
    bucket.write("log.txt", b"imported\n");
    let mut server = Harness::start_with_env(&FAST, &[("BYEOL_FAULT", "crash-in-upload")]);
    create_plain(&server, "own", bucket.plain());
    let append = |server: &Harness, body: &[u8]| {
        let path = "/v1/disks/own/file?path=/log.txt&append=1";
        assert_eq!(server.http("POST", path, Some(body), &[]).0, 200);
    };
    append(&server, b"first append\n");
    std::thread::sleep(Duration::from_millis(3500));
    append(&server, b"second append, durable before the crash\n");
    eventually(
        "the server stopped by the fault",
        Duration::from_secs(30),
        || server.exited(),
    );
    assert_eq!(
        bucket.object("log.txt").as_deref(),
        Some(&b"imported\nfirst append\n"[..]),
        "the upload did not hold the first append"
    );

    server.restart_with(&FAST);
    if let Some(credentials) = bucket.credentials_update() {
        let (status, _) = server.json("PUT", "/v1/disks/own/credentials", Some(credentials));
        assert_eq!(status, 204);
    }
    let whole = &b"imported\nfirst append\nsecond append, durable before the crash\n"[..];
    let took = eventually(
        "the whole file in the bucket",
        Duration::from_secs(30),
        || bucket.object("log.txt").as_deref() == Some(whole),
    );
    assert_eq!(read_file(&server, "own", "/log.txt"), (200, whole.to_vec()));
    assert_eq!(pending(&server, "own"), 0);
    println!("the whole file was in the bucket {took:?} after the restart");
}

/// Runs against a real bucket. `BYEOL_PLAIN_TEST_STORE` is `s3://bucket/prefix`, with
/// `BYEOL_PLAIN_TEST_REGION` and, for R2, `BYEOL_PLAIN_TEST_ENDPOINT`. Keys come from
/// `AWS_ACCESS_KEY_ID`, `AWS_SECRET_ACCESS_KEY` and `AWS_SESSION_TOKEN` and are never printed.
#[test]
fn real_bucket_round_trip() {
    let Ok(store) = std::env::var("BYEOL_PLAIN_TEST_STORE") else {
        eprintln!("skipped: BYEOL_PLAIN_TEST_STORE is not set");
        return;
    };
    let region = std::env::var("BYEOL_PLAIN_TEST_REGION").unwrap();
    let endpoint = std::env::var("BYEOL_PLAIN_TEST_ENDPOINT").ok();
    let credentials = json!({
        "access_key_id": std::env::var("AWS_ACCESS_KEY_ID").unwrap(),
        "secret_access_key": std::env::var("AWS_SECRET_ACCESS_KEY").unwrap(),
        "session_token": std::env::var("AWS_SESSION_TOKEN").ok(),
        "expires_at": unix_now() + 3600,
    });
    let aws = |args: &[&str]| -> String {
        let mut command = Command::new("aws");
        command.args(args).args(["--region", &region]);
        if let Some(endpoint) = &endpoint {
            command.args(["--endpoint-url", endpoint]);
        }
        let output = command.output().unwrap();
        assert!(
            output.status.success(),
            "aws {}: {}",
            args[..2].join(" "),
            String::from_utf8_lossy(&output.stderr)
        );

        String::from_utf8_lossy(&output.stdout).into_owned()
    };
    let (bucket_name, prefix) = store
        .strip_prefix("s3://")
        .unwrap()
        .split_once('/')
        .unwrap();
    let key = |name: &str| format!("{prefix}/{name}");
    let seed = tempfile::tempdir().unwrap();
    fs::write(seed.path().join("before.txt"), b"was here before the disk").unwrap();
    fs::write(seed.path().join("target"), b"before.txt").unwrap();
    aws(&[
        "s3",
        "cp",
        &seed.path().join("before.txt").to_string_lossy(),
        &format!("{store}/seed/before.txt"),
    ]);
    aws(&[
        "s3api",
        "put-object",
        "--bucket",
        bucket_name,
        "--key",
        &key("seed/link"),
        "--body",
        &seed.path().join("target").to_string_lossy(),
        "--metadata",
        "byeol-symlink=1",
    ]);
    aws(&[
        "s3api",
        "put-object",
        "--bucket",
        bucket_name,
        "--key",
        &key("seed/empty/"),
    ]);

    let server = Harness::start(&["--plain-quiet-secs", "2", "--plain-relist-secs", "3"]);
    let mut plain = json!({ "store": store, "region": region, "credentials": credentials });
    if let Some(endpoint) = &endpoint {
        plain["endpoint"] = json!(endpoint);
    }
    let started = Instant::now();
    create_plain(&server, "real", plain.clone());
    println!("created and imported in {:?}", started.elapsed());
    let Some(mount) = Mount::start(&server.mounts_address(), &server.token("real", true), &[])
    else {
        return;
    };
    let root = mount.path();
    assert_eq!(
        fs::read(root.join("seed/before.txt")).unwrap(),
        b"was here before the disk"
    );
    assert_eq!(
        fs::read_link(root.join("seed/link")).unwrap(),
        PathBuf::from("before.txt")
    );
    assert!(
        fs::read_dir(root.join("seed/empty"))
            .unwrap()
            .next()
            .is_none()
    );

    let big: Vec<u8> = (0..(80u32 << 20)).map(|at| (at % 253) as u8).collect();
    fs::create_dir_all(root.join("work/empty-dir")).unwrap();
    fs::write(root.join("work/notes.txt"), b"plain bytes").unwrap();
    fs::write(root.join("work/big.bin"), &big).unwrap();
    fs::write(root.join("work/old-name.txt"), b"to be renamed").unwrap();
    fs::write(root.join("work/doomed.txt"), b"to be deleted").unwrap();
    symlink("notes.txt", root.join("work/notes-link")).unwrap();
    eventually(
        "first files in the bucket",
        Duration::from_secs(120),
        || read_file(&server, "real", "/work/doomed.txt").0 == 200 && pending(&server, "real") == 0,
    );
    println!("aws s3 ls --recursive {store}/work/ before the rename and delete:");
    print!(
        "{}",
        aws(&["s3", "ls", "--recursive", &format!("{store}/work/")])
    );
    fs::rename(
        root.join("work/old-name.txt"),
        root.join("work/new-name.txt"),
    )
    .unwrap();
    fs::remove_file(root.join("work/doomed.txt")).unwrap();
    let (clean, printed) = mount.stop();
    assert!(clean, "{printed}");
    eventually(
        "everything in the bucket after unmount",
        Duration::from_secs(60),
        || pending(&server, "real") == 0,
    );
    println!("aws s3 ls --recursive {store}/ after unmount:");
    print!(
        "{}",
        aws(&["s3", "ls", "--recursive", &format!("{store}/")])
    );
    let fetched = |name: &str| {
        let local = seed.path().join("fetched");
        aws(&[
            "s3",
            "cp",
            &format!("{store}/{name}"),
            &local.to_string_lossy(),
        ]);
        fs::read(local).unwrap()
    };
    assert_eq!(fetched("work/notes.txt"), b"plain bytes");
    assert_eq!(fetched("work/new-name.txt"), b"to be renamed");
    assert_eq!(fetched("work/big.bin"), big);
    let head = aws(&[
        "s3api",
        "head-object",
        "--bucket",
        bucket_name,
        "--key",
        &key("work/notes-link"),
    ]);
    assert!(head.contains("\"byeol-symlink\": \"1\""), "{head}");
    let listing = aws(&["s3", "ls", "--recursive", &format!("{store}/")]);
    assert!(listing.contains("work/empty-dir/"), "{listing}");
    assert!(
        !listing.contains("old-name") && !listing.contains("doomed"),
        "{listing}"
    );

    let Some(mount) = Mount::start(&server.mounts_address(), &server.token("real", true), &[])
    else {
        return;
    };
    fs::write(seed.path().join("changed"), b"changed by another tool").unwrap();
    aws(&[
        "s3",
        "cp",
        &seed.path().join("changed").to_string_lossy(),
        &format!("{store}/work/notes.txt"),
    ]);
    let took = eventually(
        "a bucket change on the live mount",
        Duration::from_secs(30),
        || {
            fs::read(mount.path().join("work/notes.txt"))
                .ok()
                .as_deref()
                == Some(&b"changed by another tool"[..])
        },
    );
    println!("bucket change seen on the live mount after {took:?}");
    drop(mount);

    let started = Instant::now();
    create_plain(&server, "again", plain);
    println!(
        "second disk on the same prefix imported in {:?}",
        started.elapsed()
    );
    let (_, link) = server.json("GET", "/v1/disks/again/files?path=/work", None);
    let kinds: Vec<(String, String)> = link["files"]
        .as_array()
        .unwrap()
        .iter()
        .map(|entry| {
            (
                entry["name"].as_str().unwrap().to_string(),
                entry["kind"].as_str().unwrap().to_string(),
            )
        })
        .collect();
    println!("reimported /work: {kinds:?}");
    assert!(kinds.contains(&("notes-link".to_string(), "symlink".to_string())));
    assert!(kinds.contains(&("empty-dir".to_string(), "dir".to_string())));
    let started = Instant::now();
    assert_eq!(read_file(&server, "again", "/work/big.bin").1, big);
    println!(
        "80 MiB read lazily from the bucket in {:?}",
        started.elapsed()
    );
    let started = Instant::now();
    assert_eq!(server.json("DELETE", "/v1/disks/real?purge=1", None).0, 204);
    assert_eq!(
        server.json("DELETE", "/v1/disks/again?purge=1", None).0,
        204
    );
    println!("both disks deleted in {:?}", started.elapsed());
}

/// `POST /v1/disks/{id}/exclude` adds and removes prefixes in one change: two changes at once
/// both land, the list in force is answered, multi-level prefixes work, thousands of them do
/// not slow a commit down, and a plain disk keeps its label too.
#[test]
fn exclude_changes_add_and_remove_in_one_step() {
    let bucket = tempfile::tempdir().unwrap();
    let url = format!("file://{}", bucket.path().join("p").display());
    let mut server = Harness::start(&FAST);
    let made = json!({ "plain": { "store": url }, "label": "agent/x/" });
    assert_eq!(server.json("PUT", "/v1/disks/ex", Some(made)).0, 201);
    let change = |server: &Harness, body: serde_json::Value| {
        server.json("POST", "/v1/disks/ex/exclude", Some(body))
    };
    let (first, second) = std::thread::scope(|scope| {
        let first = scope.spawn(|| change(&server, json!({ "add": ["chat/a/"] })));
        let second = scope.spawn(|| change(&server, json!({ "add": ["chat/b/"] })));

        (first.join().unwrap(), second.join().unwrap())
    });
    assert_eq!((first.0, second.0), (200, 200));
    let status = server.json("GET", "/v1/disks/ex", None).1;
    assert_eq!(status["plain"]["exclude"], json!(["chat/a/", "chat/b/"]));
    let removed = change(
        &server,
        json!({ "remove": ["chat/a/"], "add": ["deep/x/y/"] }),
    );
    assert_eq!(
        removed,
        (200, json!({ "exclude": ["chat/b/", "deep/x/y/"] }))
    );
    let put = |path: &str| {
        server
            .http(
                "PUT",
                &format!("/v1/disks/ex/file?path={path}"),
                Some(b"x"),
                &[],
            )
            .0
    };
    assert_eq!(put("/chat/b/x"), 403);
    assert_eq!(put("/deep/x/y/z"), 403);
    assert_eq!(put("/chat/a/x"), 200);
    assert_eq!(put("/deep/x/other"), 200);
    assert_eq!(change(&server, json!({ "add": ["../"] })).0, 400);
    assert_eq!(server.json("PUT", "/v1/disks/managed", None).0, 201);
    assert_eq!(
        server
            .json(
                "POST",
                "/v1/disks/managed/exclude",
                Some(json!({ "add": ["a/"] }))
            )
            .0,
        409
    );

    let many: Vec<String> = (0..3000).map(|n| format!("chat/k{n}/")).collect();
    assert_eq!(change(&server, json!({ "add": many })).0, 200);
    let mut mount = server.connect(&server.token("ex", true), "m").unwrap();
    let started = Instant::now();
    for n in 0..200 {
        mount.commit_create(ROOT_INO, &format!("f{n}"), Kind::File);
    }
    let took = started.elapsed();
    assert!(took < Duration::from_secs(5), "200 creates took {took:?}");
    let chat = listed_ino(&server, "ex", "/", "chat");
    let refused = mount.commit_error(vec![create(chat, "k17", 0, Kind::File)]);
    mount.commit_create(chat, "k18", Kind::Dir);
    assert_eq!(refused, libc::EACCES);
    mount.bye();
    server.kill();
    server.restart();
    let status = server.json("GET", "/v1/disks/ex", None).1;
    assert_eq!(status["label"].as_str(), Some("agent/x/"));
    assert_eq!(
        status["plain"]["exclude"].as_array().map(Vec::len),
        Some(3002)
    );
}

/// The inode of the entry `name` in directory `dir` of disk `disk`.
fn listed_ino(server: &Harness, disk: &str, dir: &str, name: &str) -> u64 {
    let listing = server
        .json("GET", &format!("/v1/disks/{disk}/files?path={dir}"), None)
        .1;
    let files = listing["files"].as_array().unwrap();
    let entry = files.iter().find(|file| file["name"] == name).unwrap();

    entry["ino"].as_u64().unwrap()
}

/// `POST /v1/disks/{id}/prefetch` on a plain disk keeps the bucket bytes on the server: reading
/// them after it, and prefetching them again, asks the bucket for nothing.
#[test]
fn prefetch_warms_bucket_bytes() {
    let s3 = FakeS3::start();
    let body: Vec<u8> = (0..2_500_000u32).map(|at| (at % 241) as u8).collect();
    let put = ureq::put(&format!("http://{}/bucket/own/data.bin", s3.address)).send_bytes(&body);
    assert!(put.is_ok());
    let server = Harness::start(&[
        "--allow-private-endpoints",
        "--plain-quiet-secs",
        "1",
        "--plain-relist-secs",
        "600",
    ]);
    let plain = json!({
        "store": "s3://bucket/own",
        "region": "us-east-1",
        "endpoint": format!("http://{}", s3.address),
        "credentials": {"access_key_id": "test", "secret_access_key": "test", "expires_at": unix_now() + 3600},
    });
    create_plain(&server, "own", plain);
    let gets = || {
        let requests = s3.requests().into_iter();
        requests
            .filter(|request| request.method == "GET" && request.key == "own/data.bin")
            .count()
    };
    assert_eq!(gets(), 0);

    let ranges = json!({"ranges": [{"path": "/data.bin"}]});
    let (status, answer) = server.json("POST", "/v1/disks/own/prefetch", Some(ranges.clone()));
    assert_eq!(status, 200, "{answer}");
    assert_eq!(answer["ranges"][0]["bytes_warmed"], 2_500_000, "{answer}");
    let warmed = gets();
    assert_eq!(warmed, 3, "one GET per block of 1 MiB");
    let mut reader = server
        .connect(&server.token("own", false), "reader")
        .unwrap();
    let root = reader.request(&Request::List {
        dir: ROOT_INO,
        after: None,
    });
    let Response::Listed { entries, .. } = root else {
        panic!("listing refused: {root:?}");
    };
    let ino = entries[0].1.attr.ino;
    let mut read = Vec::new();
    while read.len() < body.len() {
        read.extend(reader.read(ino, read.len() as u64, 700_000));
    }
    assert!(read == body);
    assert_eq!(
        server
            .json("POST", "/v1/disks/own/prefetch", Some(ranges))
            .0,
        200
    );
    assert_eq!(
        gets(),
        warmed,
        "reads after the prefetch went to the bucket"
    );
}
