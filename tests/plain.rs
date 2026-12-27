//! Plain disks: files kept as ordinary objects in a bucket of the disk's own. The fast tests use
//! a `file://` bucket. `real_bucket_round_trip` and the tests that use `Bucket::from_env` run
//! against S3 or R2 when `FILE_SYSTEM_PLAIN_TEST_STORE` names a prefix there; credentials come from
//! `AWS_*`. The tests named `..._on_minio`, `..._on_azurite` and `..._on_fake_gcs` run emulators
//! in containers pinned by digest, and skip when docker cannot start them.

mod common;
mod support;

use common::s3::FakeS3;
use common::{Harness, create, rename};
use file_system::proto::{Kind, Lease, Node, Op, ROOT_INO, Request, Response, unix_now};
use serde_json::json;
use std::fs;
use std::io::Write;
use std::os::unix::fs::{MetadataExt, symlink};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};
use support::{Mount, Proxy};

const FAST: [&str; 4] = ["--plain-quiet-secs", "1", "--plain-relist-secs", "2"];
const SLOW_QUIET: [&str; 4] = ["--plain-quiet-secs", "600", "--plain-relist-secs", "600"];
/// Uploads soon, and lists the bucket only at create and when something makes it.
const ONE_LISTING: [&str; 4] = ["--plain-quiet-secs", "1", "--plain-relist-secs", "600"];
/// FAST for a bucket on this host: an emulator in a container.
const LOCAL_FAST: [&str; 5] = [
    "--allow-private-endpoints",
    "--plain-quiet-secs",
    "1",
    "--plain-relist-secs",
    "2",
];
const AZURITE: &str = "mcr.microsoft.com/azure-storage/azurite@sha256:0a47e12e3693483cef5c71f35468b91d751611f172d2f97414e9c69113b106d9";
/// Azurite's well-known development account and key.
const AZURITE_ACCOUNT: &str = "devstoreaccount1";
const AZURITE_KEY: &str =
    "Eby8vdM02xNOcqFlqUwJPLlmEtlCDXJ1OUzFT50uSRZ6IFsuFq2UVErCz4I6tq/K1SZFPTOtr/KBHBeksoGMGw==";
const FAKE_GCS: &str = "tustvold/fake-gcs-server@sha256:dcd3aeacc07c731f1336e90c2889be2af8626ae993ee1fe2c0ba042ebbeb5a04";
const MINIO: &str =
    "chainguard/minio@sha256:8f5871e8b468f4495c6c25abd7823e8b41dd8e74eb3c6befc0447a22bcb24ad5";
const MINIO_KEYS: (&str, &str) = ("file-system-test", "file-system-test-secret");
/// MinIO runs in this region, so a request signed for another one is refused.
const MINIO_REGION: &str = "eu-central-1";

/// A `file://` bucket in a temporary directory, with the prefix `plain-test`. From
/// `Bucket::from_env` it is instead a prefix of its own below `FILE_SYSTEM_PLAIN_TEST_STORE`.
struct Bucket {
    dir: tempfile::TempDir,
    s3: Option<S3>,
}

/// A prefix in a real bucket, emptied when the test ends. Keys are `keys`, else from `AWS_*`.
struct S3 {
    store: String,
    region: String,
    endpoint: Option<String>,
    keys: Option<(&'static str, &'static str)>,
}

impl Bucket {
    fn new() -> Bucket {
        Bucket {
            dir: tempfile::tempdir().unwrap(),
            s3: None,
        }
    }

    /// A real bucket when `FILE_SYSTEM_PLAIN_TEST_STORE` is set, a `file://` one otherwise.
    fn from_env() -> Bucket {
        let mut bucket = Bucket::new();
        let Ok(base) = std::env::var("FILE_SYSTEM_PLAIN_TEST_STORE") else {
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
            region: std::env::var("FILE_SYSTEM_PLAIN_TEST_REGION").unwrap(),
            endpoint: std::env::var("FILE_SYSTEM_PLAIN_TEST_ENDPOINT").ok(),
            keys: None,
        });

        bucket
    }

    /// A prefix of its own in the bucket `file-system` of a MinIO container, made here.
    fn minio(minio: &Container) -> Bucket {
        let mut bucket = Bucket::new();
        let mut s3 = S3 {
            store: "s3://file-system".to_string(),
            region: MINIO_REGION.to_string(),
            endpoint: Some(minio.url()),
            keys: Some(MINIO_KEYS),
        };
        s3.aws(&["s3api", "create-bucket", "--bucket", "file-system"], b"");
        s3.store = "s3://file-system/own".to_string();
        bucket.s3 = Some(s3);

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
        let s3 = self.s3.as_ref()?;
        if let Some((id, secret)) = s3.keys {
            return Some(json!({ "access_key_id": id, "secret_access_key": secret }));
        }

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
        if let Some((id, secret)) = self.keys {
            command
                .env("AWS_ACCESS_KEY_ID", id)
                .env("AWS_SECRET_ACCESS_KEY", secret)
                .env_remove("AWS_SESSION_TOKEN")
                .env_remove("AWS_PROFILE");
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

/// A store emulator in a container, on a free port of this host, removed when dropped.
struct Container {
    id: String,
    port: u16,
}

impl Container {
    /// Runs `image` with its `port` on `host_port` of this host, and waits until `ready` answers
    /// true. None, with the reason printed, when docker cannot run it.
    fn start(
        image: &str,
        (port, host_port): (u16, u16),
        env: &[(&str, &str)],
        args: &[&str],
        ready: impl Fn(&Container) -> bool,
    ) -> Option<Container> {
        let mut command = Command::new("docker");
        command.args(["run", "-d", "--rm", "-p"]);
        command.arg(format!("127.0.0.1:{host_port}:{port}"));
        for (name, value) in env {
            command.args(["-e", &format!("{name}={value}")]);
        }
        let output = match command.arg(image).args(args).output() {
            Ok(output) if output.status.success() => output,
            Ok(output) => {
                let why = String::from_utf8_lossy(&output.stderr);
                eprintln!("skipped: docker cannot run {image}: {why}");
                return None;
            }
            Err(error) => {
                eprintln!("skipped: no docker: {error}");
                return None;
            }
        };
        let container = Container {
            id: String::from_utf8_lossy(&output.stdout).trim().to_string(),
            port: host_port,
        };
        eventually("the emulator up", Duration::from_secs(60), || {
            ready(&container)
        });

        Some(container)
    }

    fn url(&self) -> String {
        format!("http://127.0.0.1:{}", self.port)
    }
}

impl Drop for Container {
    fn drop(&mut self) {
        let _ = Command::new("docker")
            .args(["rm", "-f", &self.id])
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
    }
}

/// Signs a Blob service request with Azurite's account key (Shared Key) and sends it. `path`
/// starts with the container.
fn azure(azurite: &Container, method: &str, path: &str, body: &[u8]) -> (u16, Vec<u8>) {
    use base64::Engine;
    use hmac::{Hmac, Mac};
    let engine = base64::engine::general_purpose::STANDARD;
    let (path, query) = path.split_once('?').unwrap_or((path, ""));
    let date = chrono::Utc::now()
        .format("%a, %d %b %Y %H:%M:%S GMT")
        .to_string();
    let mut headers = vec![("x-ms-date", date.as_str()), ("x-ms-version", "2021-08-06")];
    if method == "PUT" && query.is_empty() {
        headers.push(("x-ms-blob-type", "BlockBlob"));
    }
    headers.sort();
    let length = match body.len() {
        0 => String::new(),
        len => len.to_string(),
    };
    let canonical_headers: String = headers
        .iter()
        .map(|(name, value)| format!("{name}:{value}\n"))
        .collect();
    let mut resource = format!("/{AZURITE_ACCOUNT}/{AZURITE_ACCOUNT}/{path}");
    for pair in query.split('&').filter(|pair| !pair.is_empty()) {
        let (name, value) = pair.split_once('=').unwrap();
        resource.push_str(&format!("\n{name}:{value}"));
    }
    let to_sign = format!("{method}\n\n\n{length}\n\n\n\n\n\n\n\n\n{canonical_headers}{resource}");
    let mut mac =
        Hmac::<sha2::Sha256>::new_from_slice(&engine.decode(AZURITE_KEY).unwrap()).unwrap();
    mac.update(to_sign.as_bytes());
    let signature = engine.encode(mac.finalize().into_bytes());
    let url = format!("{}/{AZURITE_ACCOUNT}/{path}", azurite.url());
    let url = match query.is_empty() {
        true => url,
        false => format!("{url}?{query}"),
    };
    let mut request = ureq::request(method, &url).set(
        "Authorization",
        &format!("SharedKey {AZURITE_ACCOUNT}:{signature}"),
    );
    for (name, value) in &headers {
        request = request.set(name, value);
    }
    let answer = match request.send_bytes(body) {
        Ok(answer) | Err(ureq::Error::Status(_, answer)) => answer,
        Err(error) => panic!("{method} {path}: {error}"),
    };
    let status = answer.status();
    let mut read = Vec::new();
    std::io::Read::read_to_end(&mut answer.into_reader(), &mut read).unwrap();

    (status, read)
}

/// Azurite's Blob service with the container `file-system`.
fn azurite() -> Option<Container> {
    let azurite = Container::start(
        AZURITE,
        (10000, free_port()),
        &[],
        &[
            "azurite-blob",
            "--blobHost",
            "0.0.0.0",
            "--skipApiVersionCheck",
        ],
        |azurite| {
            let probe = ureq::get(&azurite.url()).call();
            matches!(probe, Ok(_) | Err(ureq::Error::Status(..)))
        },
    )?;
    let (status, body) = azure(&azurite, "PUT", "file-system?restype=container", b"");
    assert_eq!(status, 201, "{}", String::from_utf8_lossy(&body));

    Some(azurite)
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

/// fake-gcs-server with the bucket `file-system`.
fn fake_gcs() -> Option<Container> {
    let port = free_port();
    let external = format!("http://127.0.0.1:{port}");
    let gcs = Container::start(
        FAKE_GCS,
        (port, port),
        &[],
        &[
            "-scheme",
            "http",
            "-port",
            &port.to_string(),
            "-external-url",
            &external,
            "-public-host",
            &format!("127.0.0.1:{port}"),
        ],
        |gcs| {
            ureq::get(&format!("{}/storage/v1/b", gcs.url()))
                .call()
                .is_ok()
        },
    )?;
    let made = ureq::post(&format!("{}/storage/v1/b", gcs.url()))
        .set("Content-Type", "application/json")
        .send_string(&json!({"name": "file-system"}).to_string());
    assert!(made.is_ok(), "{made:?}");

    Some(gcs)
}

/// The files kept beside `name` because another change took its name, by name.
fn conflicts(server: &Harness, disk: &str, name: &str) -> Vec<Vec<u8>> {
    let (status, listed) = server.json("GET", &format!("/v1/disks/{disk}/files?path=/"), None);
    assert_eq!(status, 200, "{listed}");
    let names = listed["files"].as_array().unwrap().iter();
    let names = names.map(|file| file["name"].as_str().unwrap());
    let kept = names.filter(|found| found.starts_with(&format!("{name}.conflict-")));

    kept.map(|found| read_file(server, disk, &format!("/{found}")).1)
        .collect()
}

fn eventually(what: &str, limit: Duration, mut check: impl FnMut() -> bool) -> Duration {
    let started = Instant::now();
    while !check() {
        assert!(started.elapsed() < limit, "{what}: not within {limit:?}");
        std::thread::sleep(Duration::from_millis(50));
    }

    started.elapsed()
}

/// A port of this host that nothing listens on now.
fn free_port() -> u16 {
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();

    listener.local_addr().unwrap().port()
}

/// Reads `key` of the bucket `file-system` from fake-gcs-server. None when it has none.
fn gcs_object(gcs: &Container, key: &str) -> Option<Vec<u8>> {
    let name: String =
        percent_encoding::utf8_percent_encode(key, percent_encoding::NON_ALPHANUMERIC).to_string();
    let url = format!("{}/storage/v1/b/file-system/o/{name}?alt=media", gcs.url());
    let answer = ureq::get(&url).call().ok()?;
    let mut read = Vec::new();
    std::io::Read::read_to_end(&mut answer.into_reader(), &mut read).unwrap();

    Some(read)
}

fn head_seq(server: &Harness, disk: &str) -> u64 {
    let (_, status) = server.json("GET", &format!("/v1/disks/{disk}"), None);

    status["head_seq"].as_u64().unwrap()
}

/// The call that purges the disk and its files if it is as it is now.
fn purge_path(server: &Harness, disk: &str) -> String {
    let (_, status) = server.json("GET", &format!("/v1/disks/{disk}"), None);
    let (seq, identity) = (&status["head_seq"], status["identity"].as_str().unwrap());

    format!("/v1/disks/{disk}?purge=1&files=1&if_seq={seq}&if_identity={identity}")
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

/// MinIO with `MINIO_KEYS` as its root user, in `MINIO_REGION`.
fn minio() -> Option<Container> {
    Container::start(
        MINIO,
        (9000, free_port()),
        &[
            ("MINIO_ROOT_USER", MINIO_KEYS.0),
            ("MINIO_ROOT_PASSWORD", MINIO_KEYS.1),
            ("MINIO_SITE_REGION", MINIO_REGION),
        ],
        &["server", "/tmp/data"],
        |minio| {
            ureq::get(&format!("{}/minio/health/ready", minio.url()))
                .call()
                .is_ok()
        },
    )
}

fn pending(server: &Harness, disk: &str) -> u64 {
    let (_, status) = server.json("GET", &format!("/v1/disks/{disk}"), None);

    status["plain"]["pending"].as_u64().unwrap()
}

/// Waits until every upload is noted as done, a moment after its object is there to see.
fn settles(server: &Harness, disk: &str) {
    eventually("the end of the uploads", Duration::from_secs(20), || {
        pending(server, disk) == 0
    });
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
    settles(&server, "own");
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
    settles(&server, "own");
}

/// Files swapped by renames form a cycle that the mirror breaks by copying one of them to the
/// data dir. Both files are edited while that copy holds their old bytes: the copy stops instead
/// of writing them over an acknowledged edit, and the edits reach the bucket. The
/// `pause-localize` hook holds the copy for 6 s before its first commit.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn edit_during_a_cycle_copy_is_kept() {
    let bucket = Bucket::new();
    let server = Harness::start_with_env(&FAST, &[("FILE_SYSTEM_FAULT", "pause-localize")]);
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
    settles(&server, "own");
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
    settles(&server, "base");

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
    settles(&server, "own");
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
    // The change that lost each name is kept beside it, on the disk and in the bucket.
    let kept: [(&str, &[u8]); 2] = [
        ("shared.txt", b"local edit, not up yet"),
        ("other.txt", b"older write in the bucket"),
    ];
    for (name, body) in kept {
        assert_eq!(conflicts(&server, "own", name), [body], "{name}");
    }
    let (status, _) = server.json("DELETE", "/v1/disks/own?purge=1", None);
    assert_eq!(status, 204);
    assert_eq!(
        bucket.object("other.txt").as_deref(),
        Some(&b"newer local edit"[..])
    );
    for (name, body) in kept {
        let line = format!("={}", String::from_utf8_lossy(body));
        let copy = |object: &String| {
            object.starts_with(&format!("{name}.conflict-")) && object.ends_with(&line)
        };
        assert!(bucket.objects().iter().any(copy), "{:?}", bucket.objects());
    }
}

/// The customer may serve the objects of a plain disk: a new one says what its name makes of it, in one
/// put or in parts. One that is replaced keeps the type it had where the server looks at it anyway, else it
/// goes by its name too, and a rename inside the bucket takes the type along.
#[test]
fn an_uploaded_file_says_what_it_is() {
    let s3 = FakeS3::start();
    for (key, says) in [
        ("own/page.html", Some("text/html; charset=latin1")),
        ("own/untyped.html", None),
        ("own/moves.txt", Some("text/x-own")),
    ] {
        s3.set(key, Some(b"theirs"));
        if let Some(says) = says {
            s3.set_type(key, says);
        }
    }
    let flags = ["--allow-private-endpoints", "--plain-quiet-secs", "1"];
    let server = Harness::start(&flags);
    create_plain(&server, "own", fake_bucket(&s3));
    for name in ["new.css", "data.json", "noext", "page.html", "untyped.html"] {
        put_file(&server, "own", &format!("/{name}"), b"ours");
    }
    put_large(&server, "own", "/large.png", &pattern(70 << 20, 3));
    let body = json!({ "from": "/moves.txt", "to": "/moved.bin" });
    assert_eq!(
        server.json("POST", "/v1/disks/own/rename", Some(body)).0,
        200
    );
    settles(&server, "own");
    for (key, says) in [
        ("new.css", "text/css"),
        ("data.json", "application/json"),
        ("noext", "application/octet-stream"),
        ("page.html", "text/html; charset=latin1"),
        ("untyped.html", "text/html"),
        ("large.png", "image/png"),
        ("moved.bin", "text/x-own"),
    ] {
        let found = s3.content_type(&format!("own/{key}"));
        assert_eq!(found.as_deref(), Some(says), "{key}");
    }
}

/// On a plain disk a rename that may not replace sees what the disk knows of the bucket. An object that came
/// since the last listing it cannot see: the rename goes through, and both files stay, one of them beside
/// the name.
#[test]
fn a_rename_that_may_not_replace_on_a_plain_disk() {
    let s3 = FakeS3::start();
    for key in ["own/a.txt", "own/b.txt", "own/known.txt"] {
        s3.set(key, Some(key.as_bytes()));
    }
    let flags = ["--allow-private-endpoints", "--plain-quiet-secs", "1"];
    let server = Harness::start(&flags);
    create_plain(&server, "own", fake_bucket(&s3));
    let rename = |from: &str, to: &str| {
        let body = json!({ "from": from, "to": to, "replace": false });
        server.json("POST", "/v1/disks/own/rename", Some(body))
    };
    let refused = rename("/a.txt", "/known.txt");
    assert_eq!((refused.0, &refused.1["code"]), (409, &json!("exists")));
    assert_eq!(rename("/a.txt", "/free.txt").0, 200);
    s3.set("own/unseen.txt", Some(b"theirs, since the listing"));
    assert_eq!(rename("/b.txt", "/unseen.txt").0, 200);
    let all = |body: &[u8]| s3.objects().values().any(|object| object == body);
    eventually("both files", Duration::from_secs(30), || {
        all(b"theirs, since the listing")
            && all(b"own/b.txt")
            && s3.object("own/b.txt").is_none()
            && pending(&server, "own") == 0
    });
    assert_eq!(
        s3.object("own/free.txt").as_deref(),
        Some(&b"own/a.txt"[..])
    );
    assert_eq!(
        s3.object("own/known.txt").as_deref(),
        Some(&b"own/known.txt"[..])
    );
    println!("{:?}", s3.objects().keys());
}

/// A purge with `files=1` also deletes the files of the disk from the customer's bucket: not what a rule
/// hides, not what is outside its prefix, and not an object that someone changed or made since the disk
/// last looked. Cut off half way, it is finished by the next one or by the server itself, and what someone
/// put there meanwhile stays.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn a_purge_takes_the_files_of_the_disk_with_it() {
    for cut in [None, Some("crash-mid-files"), Some("crash-mid-purge")] {
        let bucket = Bucket::new();
        for key in [
            "old.txt",
            "dir/deep.txt",
            "changed.txt",
            "hidden/keep.txt",
            "a/node_modules/x",
        ] {
            bucket.write(key, b"theirs");
        }
        let outside = bucket.root().parent().unwrap().join("outside.txt");
        fs::write(&outside, b"theirs").unwrap();
        let fault: Vec<(&str, &str)> = cut.iter().map(|at| ("FILE_SYSTEM_FAULT", *at)).collect();
        let mut server = Harness::start_with_env(&ONE_LISTING, &fault);
        let plain = json!({
            "store": bucket.url(),
            "exclude": ["hidden/"],
            "exclude_patterns": ["*/node_modules/"],
        });
        create_plain(&server, "own", plain);
        put_file(&server, "own", "/ours.txt", b"ours");
        settles(&server, "own");
        assert_eq!(bucket.object("ours.txt").as_deref(), Some(&b"ours"[..]));
        bucket.write("changed.txt", b"theirs, after the listing");
        bucket.write("new.txt", b"theirs, after the listing");
        let before = purge_path(&server, "own");
        put_file(&server, "own", "/unsent.txt", b"ours");
        let refused = server.json("DELETE", &before, None);
        assert_eq!((refused.0, &refused.1["code"]), (409, &json!("changed")));
        assert!(bucket.object("old.txt").is_some());
        let purge = purge_path(&server, "own");
        match cut {
            None => assert_eq!(server.json("DELETE", &purge, None).0, 204),
            Some(point) => {
                server.ask_and_hang_up("DELETE", &purge, &json!({}));
                eventually("the crash", Duration::from_secs(10), || server.exited());
                bucket.write("later.txt", b"theirs, after the crash");
                server.restart_with_env(&[]);
                let again = server.json("DELETE", "/v1/disks/own?purge=1", None).0;
                assert!([204, 404].contains(&again), "{point}: {again}");
                assert!(bucket.object("later.txt").is_some(), "{point}");
                fs::remove_file(bucket.root().join("later.txt")).unwrap();
            }
        }
        assert_eq!(
            bucket.objects(),
            [
                "a/node_modules/x=theirs",
                "changed.txt=theirs, after the listing",
                "hidden/keep.txt=theirs",
                "new.txt=theirs, after the listing",
            ],
            "{cut:?}"
        );
        assert_eq!(fs::read(&outside).unwrap(), b"theirs");
        assert_eq!(server.json("GET", "/v1/disks/own", None).0, 404);
    }
}

/// Someone puts another object at a key right after the purge looked at it: the delete carries the etag the
/// disk knows, and the object stays.
#[test]
fn a_purge_deletes_each_object_on_its_condition() {
    let s3 = FakeS3::start();
    s3.set("own/a.txt", Some(b"theirs"));
    s3.set("own/b.txt", Some(b"theirs"));
    s3.set("own/dir/", Some(b""));
    s3.set("owner/a.txt", Some(b"another prefix"));
    let server = Harness::start(&["--allow-private-endpoints"]);
    create_plain(&server, "own", fake_bucket(&s3));
    let path = purge_path(&server, "own");
    s3.meddle("DELETE", "own/a.txt", b"newer");
    let purged = server.json("DELETE", &path, None);
    assert_eq!(purged.0, 204, "{}", purged.1);
    let left: Vec<(String, Vec<u8>)> = s3.objects().into_iter().collect();
    assert_eq!(
        left,
        [
            ("own/a.txt".to_string(), b"newer".to_vec()),
            ("owner/a.txt".to_string(), b"another prefix".to_vec()),
        ]
    );
}

/// The bucket refuses a delete in the middle: the purge has begun, says that it is not done, and the next
/// one ends it, with new keys when the old ones ran out.
#[test]
fn a_purge_goes_on_when_the_bucket_takes_deletes_again() {
    let s3 = FakeS3::start();
    for key in ["own/a.txt", "own/b.txt"] {
        s3.set(key, Some(b"theirs"));
    }
    let server = Harness::start(&["--allow-private-endpoints"]);
    let plain = fake_bucket(&s3);
    create_plain(&server, "own", plain.clone());
    let mut keys = plain["credentials"].clone();
    for name in ["store", "region", "endpoint"] {
        keys[name] = plain[name].clone();
    }
    let path = purge_path(&server, "own");
    s3.refuse_deletes(true);
    assert_eq!(server.json("DELETE", &path, None).0, 503);
    let halfway = server.json("GET", "/v1/disks/own", None);
    assert_eq!(
        (halfway.0, &halfway.1["code"]),
        (404, &json!("purging")),
        "until the same call ends it"
    );
    s3.set("own/later.txt", Some(b"theirs"));
    s3.refuse_deletes(false);
    assert_eq!(
        server
            .json("PUT", "/v1/disks/own/credentials", Some(keys))
            .0,
        204
    );
    assert_eq!(server.json("DELETE", &path, None).0, 204);
    let left: Vec<String> = s3.objects().into_keys().collect();
    assert_eq!(left, ["own/later.txt"]);
}

/// `files=1` needs a bucket that it can delete from before anything goes, and changes nothing on a managed
/// disk, whose files go in any case.
#[test]
fn files_go_only_where_they_can() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/managed", None).0, 201);
    put_file(&server, "managed", "/a", b"a");
    let path = purge_path(&server, "managed");
    assert_eq!(server.json("DELETE", &path, None).0, 204);

    let s3 = FakeS3::start();
    s3.set("own/a.txt", Some(b"theirs"));
    let mut server = Harness::start(&["--allow-private-endpoints"]);
    let mut open = fake_bucket(&s3);
    open.as_object_mut().unwrap().remove("credentials");
    open["anonymous"] = json!(true);
    create_plain(&server, "own", fake_bucket(&s3));
    create_plain(&server, "open", open);
    server.restart();
    for (disk, status) in [("open", 403), ("own", 503)] {
        let path = purge_path(&server, disk);
        assert_eq!(server.json("DELETE", &path, None).0, status, "{disk}");
        assert_eq!(
            server.json("GET", &format!("/v1/disks/{disk}"), None).0,
            200
        );
    }
    assert!(s3.object("own/a.txt").is_some());
}

/// Another tool changes or makes an object after the listing and before this server's upload to
/// the key: the upload does not overwrite it, and both changes stay. The `pause-upload` hook holds
/// the upload for 6 s before its first request.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn an_upload_never_overwrites_a_change_it_has_not_seen() {
    for listed in [true, false] {
        let bucket = Bucket::new();
        if listed {
            bucket.write("f.txt", b"as listed");
        }
        let server =
            Harness::start_with_env(&ONE_LISTING, &[("FILE_SYSTEM_FAULT", "pause-upload")]);
        create_plain(&server, "own", json!({ "store": bucket.url() }));
        put_file(&server, "own", "/f.txt", b"ours");
        std::thread::sleep(Duration::from_millis(3500));
        bucket.write("f.txt", b"theirs, during the upload");
        eventually("both changes", Duration::from_secs(30), || {
            conflicts(&server, "own", "f.txt") == [b"ours"] && pending(&server, "own") == 0
        });
        let theirs = b"theirs, during the upload";
        assert_eq!(bucket.object("f.txt").as_deref(), Some(&theirs[..]));
        assert_eq!(read_file(&server, "own", "/f.txt").1, theirs);
    }
}

/// A file deleted on the disk whose object another tool changed since the listing comes back.
#[test]
fn a_delete_never_drops_a_change_it_has_not_seen() {
    let bucket = Bucket::new();
    bucket.write("f.txt", b"as listed");
    let server = Harness::start(&ONE_LISTING);
    create_plain(&server, "own", json!({ "store": bucket.url() }));
    bucket.write("f.txt", b"still in use elsewhere");
    let path = "/v1/disks/own/file?path=/f.txt";
    assert_eq!(server.http("DELETE", path, None, &[]).0, 200);
    eventually("the file back", Duration::from_secs(15), || {
        read_file(&server, "own", "/f.txt").1 == b"still in use elsewhere"
    });
    assert_eq!(
        bucket.object("f.txt").as_deref(),
        Some(&b"still in use elsewhere"[..])
    );
}

/// Another tool changes an object after this server's look and just before its write: a PUT, the end of
/// an upload in parts, a copy or a delete. The store takes conditions, so both changes stay.
#[test]
fn no_change_is_lost_between_a_look_and_a_write() {
    let s3 = FakeS3::start();
    for name in ["small", "large", "deleted", "source"] {
        s3.set(&format!("own/{name}"), Some(b"as listed"));
    }
    let server = Harness::start(&["--allow-private-endpoints", "--plain-quiet-secs", "1"]);
    let created = create_plain(&server, "own", fake_bucket(&s3));
    // Nobody knows this store, so nothing is promised for it.
    let nothing = json!({ "put": false, "large_put": false, "copy": false, "delete": false });
    assert_eq!(created["plain"]["store_checks"], nothing, "{created}");
    let settled = |what: &str| {
        eventually(what, Duration::from_secs(60), || {
            pending(&server, "own") == 0
        });
    };
    let both = |name: &str, ours: &[u8]| {
        eventually(name, Duration::from_secs(60), || {
            let mut kept = conflicts(&server, "own", name);
            kept.extend(s3.object(&format!("own/{name}")));
            kept.sort();
            let mut wanted = vec![ours.to_vec(), b"theirs".to_vec()];
            wanted.sort();

            kept == wanted
        });
        settled(name);
    };
    s3.meddle("PUT", "own/small", b"theirs");
    put_file(&server, "own", "/small", b"ours");
    both("small", b"ours");

    s3.meddle("PUT", "own/new", b"theirs");
    put_file(&server, "own", "/new", b"ours");
    both("new", b"ours");

    let large = pattern(65 << 20, 3);
    s3.meddle("POST", "own/large", b"theirs");
    put_large(&server, "own", "/large", &large);
    both("large", &large);

    s3.meddle("PUT", "own/moved", b"theirs");
    let mut mount = server.connect(&server.token("own", true), "m").unwrap();
    mount.commit(vec![rename(ROOT_INO, "source", ROOT_INO, "moved")], true);
    mount.bye();
    both("moved", b"as listed");

    s3.meddle("DELETE", "own/deleted", b"theirs");
    let path = "/v1/disks/own/file?path=/deleted";
    assert_eq!(server.http("DELETE", path, None, &[]).0, 200);
    eventually("the file back", Duration::from_secs(60), || {
        read_file(&server, "own", "/deleted").1 == b"theirs"
    });
    assert_eq!(s3.object("own/deleted").as_deref(), Some(&b"theirs"[..]));
}

/// A store that refuses a write on a condition gets it without one.
#[test]
fn a_store_without_conditions_still_takes_writes() {
    let s3 = FakeS3::start();
    for name in ["kept", "deleted", "source"] {
        s3.set(&format!("own/{name}"), Some(b"as listed"));
    }
    s3.refuse_conditions();
    let server = Harness::start(&["--allow-private-endpoints", "--plain-quiet-secs", "1"]);
    create_plain(&server, "own", fake_bucket(&s3));
    put_file(&server, "own", "/kept", b"ours");
    let large = pattern(65 << 20, 4);
    put_large(&server, "own", "/large", &large);
    let mut mount = server.connect(&server.token("own", true), "m").unwrap();
    mount.commit(vec![rename(ROOT_INO, "source", ROOT_INO, "moved")], true);
    mount.bye();
    let path = "/v1/disks/own/file?path=/deleted";
    assert_eq!(server.http("DELETE", path, None, &[]).0, 200);
    eventually("all of it", Duration::from_secs(60), || {
        let objects = s3.objects();
        let keys: Vec<&str> = objects.keys().map(String::as_str).collect();
        keys == ["own/kept", "own/large", "own/moved"] && objects["own/kept"] == b"ours"
    });
    assert!(s3.object("own/large") == Some(large));
}

/// The bucket of `s3` as the `plain` of a create.
fn fake_bucket(s3: &FakeS3) -> serde_json::Value {
    json!({
        "store": "s3://bucket/own",
        "region": "us-east-1",
        "endpoint": format!("http://{}", s3.address),
        "credentials": {"access_key_id": "test", "secret_access_key": "test", "expires_at": unix_now() + 3600},
    })
}

/// A file that keeps bytes of an object another tool replaced has lost them: it steps aside for
/// the new object, is listed as not mirrored, and holds nothing else up.
#[test]
fn a_file_whose_object_was_replaced_steps_aside() {
    let bucket = Bucket::new();
    bucket.write("log.txt", b"imported\n");
    let server = Harness::start(&["--plain-quiet-secs", "2", "--plain-relist-secs", "1"]);
    create_plain(&server, "own", json!({ "store": bucket.url() }));
    bucket.write("log.txt", b"replaced\n");
    let path = "/v1/disks/own/file?path=/log.txt&append=1";
    assert_eq!(server.http("POST", path, Some(b"appended\n"), &[]).0, 200);
    eventually("the new object", Duration::from_secs(15), || {
        read_file(&server, "own", "/log.txt").1 == b"replaced\n"
    });
    put_file(&server, "own", "/other.txt", b"still goes up");
    eventually("the other file", Duration::from_secs(15), || {
        bucket.object("other.txt").is_some()
    });
    assert_eq!(
        bucket.object("log.txt").as_deref(),
        Some(&b"replaced\n"[..])
    );
    let (_, status) = server.json("GET", "/v1/disks/own", None);
    let listed = status["plain"]["not_mirrored"].as_array().unwrap();
    assert_eq!(listed.len(), 1, "{status}");
    let key = listed[0]["key"].as_str().unwrap();
    assert!(key.starts_with("log.txt.conflict-"), "{status}");
    // What was appended is still there, past the 9 bytes that went with the object.
    let path = format!("/v1/disks/own/file?path=/{key}");
    let tail = server.http("GET", &path, None, &[("range", "bytes=9-")]);
    assert_eq!(tail, (206, b"appended\n".to_vec()));
    assert_eq!(server.http("GET", &path, None, &[]).0, 500);
}

#[test]
fn expired_credentials_pause_uploads_until_new_ones_come() {
    let bucket = Bucket::new();
    bucket.write("old.txt", b"needs the bucket to be read");
    let big = pattern(9 << 20, 7);
    bucket.write("big.bin", &big);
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
    let get = |path: &str, range: &str| {
        let path = format!("/v1/disks/own/file?path={path}");
        server.http("GET", &path, None, &[("range", range)])
    };
    let head = (206, big[..1 << 20].to_vec());
    assert_eq!(get("/big.bin", "bytes=0-1048575"), head);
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
    // What the bucket has to give is refused before the headers; what is cached still reads.
    for (path, range) in [("/old.txt", "bytes=0-"), ("/big.bin", "bytes=0-")] {
        let (status, said) = get(path, range);
        let said = String::from_utf8_lossy(&said).to_string();
        assert_eq!(status, 502, "{path}: {said}");
        assert!(said.contains("credentials are expired"), "{said}");
    }
    assert_eq!(get("/big.bin", "bytes=0-1048575"), head);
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
    settles(&server, "own");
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
    let mut server = Harness::start_with_env(&FAST, &[("FILE_SYSTEM_FAULT", "crash-in-upload")]);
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
    settles(&server, "own");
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
    let mut server = Harness::start_with_env(&FAST, &[("FILE_SYSTEM_FAULT", "crash-in-upload")]);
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
    settles(&server, "own");
    println!("the whole file was in the bucket {took:?} after the restart");
}

/// Runs against a real bucket. `FILE_SYSTEM_PLAIN_TEST_STORE` is `s3://bucket/prefix`, with
/// `FILE_SYSTEM_PLAIN_TEST_REGION` and, for R2, `FILE_SYSTEM_PLAIN_TEST_ENDPOINT`. Keys come from
/// `AWS_ACCESS_KEY_ID`, `AWS_SECRET_ACCESS_KEY` and `AWS_SESSION_TOKEN` and are never printed.
#[test]
fn real_bucket_round_trip() {
    let Ok(store) = std::env::var("FILE_SYSTEM_PLAIN_TEST_STORE") else {
        eprintln!("skipped: FILE_SYSTEM_PLAIN_TEST_STORE is not set");
        return;
    };
    let region = std::env::var("FILE_SYSTEM_PLAIN_TEST_REGION").unwrap();
    let endpoint = std::env::var("FILE_SYSTEM_PLAIN_TEST_ENDPOINT").ok();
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
        "file-system-symlink=1",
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
    assert!(head.contains("\"file-system-symlink\": \"1\""), "{head}");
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
        (
            200,
            json!({ "exclude": ["chat/b/", "deep/x/y/"], "exclude_patterns": [] })
        )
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

/// The paths of every file and directory of `disk`, in order.
fn paths(server: &Harness, disk: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut dirs = vec![String::new()];
    while let Some(dir) = dirs.pop() {
        let listing = format!("/v1/disks/{disk}/files?path={dir}/");
        let listing = server.json("GET", &listing, None).1;
        for file in listing["files"].as_array().unwrap() {
            let path = format!("{dir}/{}", file["name"].as_str().unwrap());
            if file["kind"] == "dir" {
                dirs.push(path.clone());
            }
            found.push(path);
        }
    }
    found.sort();

    found
}

const PRIVATE: &str = "*/own-[0-9a-f]{4}/";
/// Writes its input to the file it is given as it comes, and syncs once the input ends.
const WRITE_THEN_SYNC: &str = "
import os, sys
file = os.open(sys.argv[1], os.O_WRONLY)
while data := os.read(0, 512):
    os.write(file, data)
try:
    os.fsync(file)
except OSError:
    sys.exit('fsync failed')
";

/// A disk made with a rule by name never shows what it hides: not at the first listing, not when
/// it comes later, not after a kill, and nothing goes there. The bucket keeps it all, and a disk of
/// its own on such a folder sees it, less what the rule hides below that one: a directory with
/// nothing else in it does not show either.
#[test]
fn a_disk_keeps_out_of_folders_by_name() {
    let bucket = Bucket::new();
    bucket.write("top.txt", b"shared");
    bucket.write("bob/open.txt", b"shared");
    bucket.write("bob/own-0a1f/mine.txt", b"private");
    bucket.write("bob/own-0a1f/kid/own-ffff/deep.txt", b"nested");
    let mut server = Harness::start(&FAST);
    let plain = json!({ "store": bucket.url(), "exclude_patterns": [PRIVATE] });
    let made = create_plain(&server, "base", plain);
    assert_eq!(made["plain"]["exclude_patterns"], json!([PRIVATE]));
    let hidden = |server: &Harness, disk: &str| {
        let status = server.json("GET", &format!("/v1/disks/{disk}"), None).1;
        let plain = &status["plain"];

        (plain["hidden"].clone(), plain["hidden_count"].clone())
    };
    assert_eq!(made["plain"]["hidden"], json!(["bob/own-0a1f/"]));
    let shown = ["/bob", "/bob/open.txt", "/top.txt"];
    assert_eq!(paths(&server, "base"), shown);
    server.kill();
    server.restart();
    assert_eq!(paths(&server, "base"), shown);
    assert_eq!(
        server.json("GET", "/v1/disks/base", None).1["plain"]["exclude_patterns"],
        json!([PRIVATE])
    );

    bucket.write("eve/own-1111/late.txt", b"private");
    bucket.write("eve/seen.txt", b"shared");
    let deadline = Instant::now() + Duration::from_secs(15);
    while !paths(&server, "base").contains(&"/eve/seen.txt".to_string()) {
        assert!(Instant::now() < deadline, "the bucket was not listed again");
    }
    let shown = ["/bob", "/bob/open.txt", "/eve", "/eve/seen.txt", "/top.txt"];
    assert_eq!(paths(&server, "base"), shown);
    assert_eq!(read_file(&server, "base", "/bob/own-0a1f/mine.txt").0, 404);

    let put = |path: &str| {
        let path = format!("/v1/disks/base/file?path={path}");
        server.http("PUT", &path, Some(b"no"), &[]).0
    };
    assert_eq!((put("/bob/own-0a1f/x"), put("/new/own-2222/x")), (403, 403));
    assert_eq!((put("/bob/own-0a1/x"), put("/own-0a1f/x")), (200, 200));
    let both = (json!(["bob/own-0a1f/", "eve/own-1111/"]), json!(2));
    assert_eq!(hidden(&server, "base"), both);
    let mut mount = server.connect(&server.token("base", true), "m").unwrap();
    assert_eq!(
        mount.lease,
        Lease::Whole,
        "a rule does not make every writer wait"
    );
    let (bob, eve) = (listed_ino(&server, "base", "/", "bob"), "eve");
    let refused = vec![create(bob, "own-3333", 0, Kind::File)];
    assert_eq!(mount.commit_error(refused), libc::EACCES);
    // A directory with files in it cannot be moved into such a place, nor one that holds it.
    let dir = mount.commit_create(ROOT_INO, "dir", Kind::Dir);
    let sub = mount.commit_create(dir, "sub", Kind::Dir);
    mount.commit_create(sub, "file", Kind::File);
    let rename = |parent, name: &str, new_parent, new_name: &str| Op::Rename {
        parent: parent,
        name: name.as_bytes().to_vec(),
        new_parent: new_parent,
        new_name: new_name.as_bytes().to_vec(),
    };
    let into = vec![rename(dir, "sub", bob, "own-4444")];
    assert_eq!(mount.commit_error(into), libc::EACCES);
    let deep = mount.commit_create(sub, "own-5555", Kind::Dir);
    mount.commit_create(deep, "file", Kind::File);
    let up = vec![rename(dir, "sub", ROOT_INO, "sub")];
    assert_eq!(mount.commit_error(up), libc::EACCES);
    mount.commit(vec![rename(ROOT_INO, eve, ROOT_INO, "adam")], false);
    let adam = listed_ino(&server, "base", "/", "adam");
    let refused = vec![create(adam, "own-1111", 0, Kind::File)];
    assert_eq!(mount.commit_error(refused), libc::EACCES);
    mount.bye();
    eventually("the rename in the bucket", Duration::from_secs(15), || {
        bucket.object("adam/seen.txt").is_some() && bucket.object("eve/seen.txt").is_none()
    });
    let kept = [
        "bob/own-0a1f/mine.txt",
        "bob/own-0a1f/kid/own-ffff/deep.txt",
        "eve/own-1111/late.txt",
    ];
    assert!(kept.iter().all(|key| bucket.object(key).is_some()));
    settles(&server, "base");

    let store = format!("{}/bob/own-0a1f", bucket.url());
    let own = json!({ "store": store, "exclude_patterns": [PRIVATE] });
    create_plain(&server, "own", own);
    assert_eq!(paths(&server, "own"), ["/mine.txt"]);
    assert_eq!(read_file(&server, "own", "/mine.txt").1, b"private");
    let create = "/v1/disks/x";
    for bad in ["(/", "a", "a//"] {
        let plain = json!({ "plain": { "store": bucket.url(), "exclude_patterns": [bad] } });
        assert_eq!(server.json("PUT", create, Some(plain)).0, 400, "{bad}");
    }
}

/// A rule given to a disk that has such folders: they are gone when the answer comes, the bucket
/// keeps them, a change that is not in the bucket yet is not hidden before it is, and the
/// same create without the rule leaves it. Taken back, they show again.
#[test]
fn a_disk_gets_a_rule_by_name_later() {
    let bucket = Bucket::new();
    bucket.write("bob/own-0a1f/mine.txt", b"private");
    bucket.write("bob/own-0a1f/dir/more.txt", b"private");
    bucket.write("bob/open.txt", b"shared");
    let server = Harness::start(&ONE_LISTING);
    create_plain(&server, "d", json!({ "store": bucket.url() }));
    put_file(&server, "d", "/bob/own-0a1f/new.txt", b"not up yet");
    let rule = |body: serde_json::Value| server.json("POST", "/v1/disks/d/exclude", Some(body));
    let add = json!({ "add_patterns": [PRIVATE] });
    let mut answer = (503, json!(null));
    eventually("the rule", Duration::from_secs(15), || {
        answer = rule(add.clone());
        answer.0 == 200
    });
    assert_eq!(
        answer.1,
        json!({ "exclude": [], "exclude_patterns": [PRIVATE] })
    );
    assert_eq!(paths(&server, "d"), ["/bob", "/bob/open.txt"]);
    assert_eq!(
        bucket.object("bob/own-0a1f/new.txt").unwrap(),
        b"not up yet"
    );
    let again = json!({ "plain": { "store": bucket.url() } });
    let again = server.json("PUT", "/v1/disks/d", Some(again)).1;
    assert_eq!(again["plain"]["exclude_patterns"], json!([PRIVATE]));
    assert_eq!(rule(json!({ "remove_patterns": [PRIVATE] })).0, 200);
    eventually("the folder", Duration::from_secs(15), || {
        read_file(&server, "d", "/bob/own-0a1f/mine.txt").1 == b"private"
    });
    assert_eq!(bucket.objects().len(), 4);
}

/// An import leaves out what a rule by name hides: it is not in the disk, not counted, and stays
/// when the source is deleted. The status names it, after a restart too.
#[test]
fn an_import_leaves_folders_out_by_name() {
    let bucket = Bucket::new();
    bucket.write("bob/open.txt", b"shared");
    bucket.write("bob/own-0a1f/mine.txt", b"private");
    let mut server = Harness::start(&FAST);
    let import = json!({ "store": bucket.url(), "exclude_patterns": [PRIVATE] });
    let made = server.json("PUT", "/v1/disks/i", Some(json!({ "import": import })));
    assert_eq!(made.0, 201, "{}", made.1);
    let named = |status: &serde_json::Value| {
        let import = &status["import"];
        assert_eq!(import["exclude_patterns"], json!([PRIVATE]), "{import}");
        assert_eq!(import["hidden"], json!(["bob/own-0a1f/"]));
        assert_eq!(
            (&import["hidden_count"], &import["files"]),
            (&json!(1), &json!(1))
        );
    };
    named(&made.1);
    assert_eq!(paths(&server, "i"), ["/bob", "/bob/open.txt"]);
    eventually("the copy", Duration::from_secs(20), || {
        let status = server.json("GET", "/v1/disks/i", None).1;
        status["import"]["state"] == "complete"
    });
    let deleted = server.json("POST", "/v1/disks/i/import/delete-source", None);
    assert_eq!(
        (deleted.0, &deleted.1["deleted"]),
        (200, &json!(1)),
        "{}",
        deleted.1
    );
    assert_eq!(bucket.objects(), ["bob/own-0a1f/mine.txt=private"]);
    server.kill();
    server.restart();
    named(&server.json("GET", "/v1/disks/i", None).1);
}

/// A mount on a disk with a rule by name works ahead and refuses what the rule hides itself, also
/// below a root of its own and for a directory moved with what lies in it. A rule that comes later
/// takes the lease first, and nobody works ahead again before every writer knows it.
#[test]
fn a_mount_keeps_out_of_folders_by_name() {
    let bucket = Bucket::new();
    bucket.write("bob/open.txt", b"shared");
    bucket.write("far/sub/own-7777/late.txt", b"seen");
    let server = Harness::start(&ONE_LISTING);
    create_plain(&server, "d", json!({ "store": bucket.url() }));
    let address = server.mounts_address();
    let start = |token: String| Mount::start(&address, &token, &["--no-writeback-cache"]);
    let Some(mount) = start(server.token("d", true)) else {
        return;
    };
    let at = |name: &str| mount.path().join(name);
    let lease = || {
        let status = Command::new(env!("CARGO_BIN_EXE_file-system"))
            .arg("status")
            .arg(mount.path())
            .output()
            .unwrap();
        let status: serde_json::Value = serde_json::from_slice(&status.stdout).unwrap();

        status["lease"].as_str().unwrap().to_string()
    };
    assert_eq!(lease(), "whole");
    fs::create_dir_all(at("eve/dir/own-2222")).unwrap();
    fs::write(at("eve/early.txt"), b"held back").unwrap();
    let rule = json!({ "add_patterns": [PRIVATE] });
    assert_eq!(
        server.json("POST", "/v1/disks/d/exclude", Some(rule)).0,
        200
    );
    let no = |result: std::io::Result<()>| result.unwrap_err().raw_os_error() == Some(libc::EACCES);
    let mut leases = Vec::new();
    for round in 0..2 {
        leases.push(lease());
        assert!(no(fs::create_dir_all(at("bob/own-0a1f/x"))));
        assert!(no(fs::write(at("bob/own-0a1f/x"), b"x")));
        assert!(no(fs::write(at("bob/own-1111"), b"x")));
        assert!(no(fs::rename(at("bob/open.txt"), at("bob/own-1111"))));
        assert!(no(fs::hard_link(at("bob/open.txt"), at("bob/own-1111"))));
        // What lies below decides, listed by this mount or not.
        assert!(no(fs::rename(at("far/sub"), at("sub"))));
        fs::rename(at("eve/dir"), at("moved")).unwrap();
        assert!(no(fs::write(at("moved/own-2222/x"), b"x")));
        fs::rename(at("moved"), at("eve/dir")).unwrap();
        fs::write(at("eve/dir/own-2222/y"), b"deep enough").unwrap();
        assert!(no(fs::rename(at("eve/dir"), at("moved"))));
        fs::remove_file(at("eve/dir/own-2222/y")).unwrap();
        fs::write(at(&format!("bob/fine-{round}")), b"fine").unwrap();
        fs::File::open(at("bob")).unwrap().sync_all().unwrap();
        assert_eq!(
            read_file(&server, "d", &format!("/bob/fine-{round}")).1,
            b"fine"
        );
        // The last writer left alone gets the whole lease back after 10 s.
        eventually("the lease", Duration::from_secs(20), || lease() == "whole");
    }
    assert_eq!(leases[1], "whole");
    assert_eq!(read_file(&server, "d", "/eve/early.txt").1, b"held back");
    assert!(mount.stop().0);

    let Some(inside) = start(server.token_at("d", "/bob")) else {
        return;
    };
    assert!(no(fs::write(inside.path().join("own-3333"), b"x")));
    fs::write(inside.path().join("fine"), b"fine").unwrap();
    fs::create_dir_all(inside.path().join("deep/own-3333/x")).unwrap();
    assert!(inside.stop().0);
    assert_eq!(read_file(&server, "d", "/bob/fine").1, b"fine");
}

/// The words every refusal of a disk that was not listed starts with.
const LISTING: &str = "the disk is still listing its bucket";

/// What a disk answers until its first listing is through: 503 with one code and text, whatever is
/// asked of its files, and the same to a mount. Its status says so.
fn is_listing(server: &Harness, why: &str) {
    let status = server.json("GET", "/v1/disks/d", None);
    assert_eq!(
        (status.0, &status.1["listed"]),
        (200, &json!(false)),
        "{status:?}"
    );
    let calls: [(&str, &str, Option<serde_json::Value>); 7] = [
        ("GET", "/file?path=/0", None),
        ("PUT", "/file?path=/0", Some(json!("mine"))),
        ("GET", "/files?path=/", None),
        ("GET", "/changes?since=0", None),
        ("GET", "/snapshots", None),
        ("POST", "/snapshots", Some(json!({ "name": "one" }))),
        (
            "POST",
            "/grep",
            Some(json!({ "pattern": "x", "directory": "/" })),
        ),
    ];
    for (method, path, body) in calls {
        let (status, answer) = server.json(method, &format!("/v1/disks/d{path}"), body);
        assert_eq!(
            (status, &answer["code"]),
            (503, &json!("listing")),
            "{method} {path}: {answer}"
        );
        let text = answer["error"].as_str().unwrap();
        assert!(text.starts_with(LISTING) && text.contains(why), "{text}");
    }
    let refused = server.connect(&server.token("d", true), "early").err();
    assert_eq!(refused, Some(file_system::proto::DISK_LISTING));
}

/// A second caller while the first one's create still lists: it hears that the bucket is being
/// listed, not that the disk is empty, and its own create waits for the same listing.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn nobody_sees_a_disk_before_its_first_listing() {
    for kind in ["plain", "import"] {
        let bucket = Bucket::new();
        for file in 0..5 {
            bucket.write(&file.to_string(), b"from the bucket");
        }
        let slow = [("FILE_SYSTEM_FAULT", "slow-listing")];
        let server = Harness::start_with_env(&ONE_LISTING, &slow);
        let create = || {
            let body = json!({ kind: { "store": bucket.url() } });
            server.json("PUT", "/v1/disks/d?mode=511", Some(body))
        };
        std::thread::scope(|scope| {
            let first = scope.spawn(create);
            eventually("the disk", Duration::from_secs(10), || {
                server.json("GET", "/v1/disks/d", None).0 == 200
            });
            is_listing(&server, "");
            let second = create();
            assert_eq!(
                (second.0, &second.1["listed"]),
                (200, &json!(true)),
                "{second:?}"
            );
            assert_eq!(first.join().unwrap().0, 201);
        });
        assert_eq!(
            paths(&server, "d"),
            ["/0", "/1", "/2", "/3", "/4"],
            "{kind}"
        );
        assert_eq!(
            server.json("GET", "/v1/disks/d", None).1["listing_error"],
            json!(null)
        );
        assert!(server.connect(&server.token("d", true), "late").is_ok());
    }
}

/// Killed while the first listing goes into the tree: after the restart nobody sees the half of it,
/// and the next create brings in all, each file once.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn a_kill_in_the_first_listing_shows_no_half() {
    for kind in ["plain", "import"] {
        let bucket = Bucket::new();
        for file in 0..2_050 {
            bucket.write(&file.to_string(), b"from the bucket");
        }
        let killed = [("FILE_SYSTEM_FAULT", "crash-in-listing")];
        let mut server = Harness::start_with_env(&ONE_LISTING, &killed);
        let body = json!({ kind: { "store": bucket.url() } });
        let put = |server: &Harness| server.json("PUT", "/v1/disks/d", Some(body.clone()));
        let asked = std::panic::catch_unwind(|| put(&server));
        assert!(asked.is_err(), "the server did not stop: {asked:?}");
        // It lists anew by itself, as it needs no keys, but not before this has looked.
        server.restart_with_env(&[("FILE_SYSTEM_FAULT", "slow-listing")]);
        is_listing(&server, "");
        let again = put(&server);
        assert_eq!(again.1["listed"], json!(true), "{again:?}");
        let found = paths(&server, "d");
        assert_eq!(found.len(), 2_050, "{kind}");
        assert!(!found.iter().any(|path| path.contains("conflict")));
        assert_eq!(read_file(&server, "d", "/2049").1, b"from the bucket");
        server.restart_with_env(&[]);
        assert_eq!(
            paths(&server, "d").len(),
            2_050,
            "{kind}: listed once stays listed"
        );
    }
}

/// X16: an import whose create was cut off by a restart lists its bucket by itself when it needs no
/// keys for that.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn x16_an_import_cut_off_by_a_restart_goes_on() {
    let bucket = Bucket::new();
    for file in 0..2_050 {
        bucket.write(&file.to_string(), b"from the bucket");
    }
    bucket.write("private/key", b"left out");
    let killed = [("FILE_SYSTEM_FAULT", "crash-in-listing")];
    let mut server = Harness::start_with_env(&ONE_LISTING, &killed);
    let import = json!({ "store": bucket.url(), "exclude": ["private/"] });
    let body = json!({ "import": import });
    let asked = std::panic::catch_unwind(|| server.json("PUT", "/v1/disks/d", Some(body)));
    assert!(asked.is_err(), "the server did not stop: {asked:?}");
    server.restart_with_env(&[]);
    eventually("the listing", Duration::from_secs(20), || {
        server.json("GET", "/v1/disks/d", None).1["listed"] == json!(true)
    });
    let found = paths(&server, "d");
    assert_eq!(found.len(), 2_050);
    assert!(!found.iter().any(|path| path.contains("private")));
}

/// A first listing that fails says why until one goes through. After that the disk stays open when
/// another one fails.
#[test]
fn a_failed_first_listing_says_why_until_one_goes_through() {
    for kind in ["plain", "import"] {
        let bucket = Bucket::new();
        for file in 0..5 {
            bucket.write(&file.to_string(), b"from the bucket");
        }
        let flags = [&ONE_LISTING[..], &["--max-listed-objects", "4"]].concat();
        let mut server = Harness::start(&flags);
        let put = |server: &Harness| {
            let body = json!({ kind: { "store": bucket.url() } });
            server.json("PUT", "/v1/disks/d", Some(body))
        };
        assert_eq!(put(&server).0, 413);
        is_listing(&server, "more than 4");
        let status = server.json("GET", "/v1/disks/d", None).1;
        assert!(
            status["listing_error"].to_string().contains("more than 4"),
            "{status}"
        );
        assert_eq!(put(&server).0, 413);

        let (mount, said) = (tempfile::tempdir().unwrap(), Instant::now());
        fs::create_dir(mount.path().join("mnt")).unwrap();
        let mounted = Command::new(env!("CARGO_BIN_EXE_file-system"))
            .args(["mount", "--server", &server.mounts_address(), "--cache-dir"])
            .arg(mount.path().join("cache"))
            .arg(mount.path().join("mnt"))
            .env("FILE_SYSTEM_TOKEN", server.token("d", true))
            .output()
            .unwrap();
        let text = String::from_utf8(mounted.stderr).unwrap();
        assert!(
            !mounted.status.success() && text.contains(LISTING),
            "{text}"
        );
        let took = said.elapsed();
        assert!(
            took >= Duration::from_secs(4) && took < Duration::from_secs(15),
            "{took:?}"
        );

        fs::remove_file(bucket.root().join("4")).unwrap();
        assert_eq!(put(&server).1["listed"], json!(true));
        assert_eq!(paths(&server, "d").len(), 4);
        for file in 5..10 {
            bucket.write(&file.to_string(), b"too many");
        }
        if kind == "plain" {
            assert_eq!(server.json("POST", "/v1/disks/d/relist", None).0, 413);
        }
        server.wait_uploaded("d");
        server.restart();
        assert_eq!(paths(&server, "d").len(), 4, "{kind}");
        assert_eq!(
            server.json("GET", "/v1/disks/d", None).1["listed"],
            json!(true)
        );
    }
}

/// Y2: a rule that comes while a program writes into a folder it hides: what the write was answered
/// is in the bucket, or the program's next fsync says that it is not.
#[test]
fn y2_a_rule_loses_no_write_unsaid() {
    let bucket = Bucket::new();
    bucket.write("bob/own-0a1f/log.txt", b"");
    bucket.write("bob/open.txt", b"shared");
    let server = Harness::start(&ONE_LISTING);
    create_plain(&server, "d", json!({ "store": bucket.url() }));
    let address = server.mounts_address();
    let start = || {
        let token = server.token("d", true);
        Mount::start(&address, &token, &["--no-writeback-cache"])
    };
    let (Some(mount), Some(_other)) = (start(), start()) else {
        return;
    };
    let rule = |body: serde_json::Value| server.json("POST", "/v1/disks/d/exclude", Some(body));
    for round in 0..6 {
        let path = mount.path().join("bob/own-0a1f/log.txt");
        eventually("the folder", Duration::from_secs(15), || path.exists());
        let kind = ["patterns", "exact"][round % 2];
        let (add, remove, list) = match kind {
            "patterns" => ("add_patterns", "remove_patterns", json!([PRIVATE])),
            _ => ("add", "remove", json!(["bob/own-0a1f/"])),
        };
        let done = std::sync::atomic::AtomicBool::new(false);
        let (written, synced) = std::thread::scope(|scope| {
            let writer = scope.spawn(|| {
                let mut log = fs::OpenOptions::new().append(true).open(&path).unwrap();
                let mut written = Vec::new();
                for line in 0.. {
                    let line = format!("round {round} line {line}\n");
                    let last = done.load(std::sync::atomic::Ordering::SeqCst);
                    if log.write_all(line.as_bytes()).is_err() {
                        return (written, false);
                    }
                    written.push(line);
                    if last {
                        break;
                    }
                    std::thread::sleep(Duration::from_millis(round as u64));
                }

                (written, log.sync_all().is_ok())
            });
            std::thread::sleep(Duration::from_millis(150));
            eventually("the rule", Duration::from_secs(20), || {
                rule(json!({ add: list })).0 == 200
            });
            done.store(true, std::sync::atomic::Ordering::SeqCst);

            writer.join().unwrap()
        });
        let object = bucket.object("bob/own-0a1f/log.txt").unwrap();
        let object = String::from_utf8(object).unwrap();
        let there = written.iter().filter(|line| object.contains(*line)).count();
        assert!(
            there == written.len() || !synced,
            "round {round}, {kind}: {there} of {} lines and nobody said so",
            written.len()
        );
        assert!(there > 0, "round {round}, {kind}: none");
        assert_eq!(rule(json!({ remove: list })).0, 200);
    }
}

/// X11: a mount that was away while a rule hid a file it had unsent writes for, and while the server
/// started anew: the program's next fsync says that it is lost.
#[test]
fn x11_a_write_to_a_hidden_file_is_named_after_a_restart() {
    let bucket = Bucket::new();
    bucket.write("bob/own-0a1f/log.txt", b"");
    let mut server = Harness::start(&ONE_LISTING);
    create_plain(&server, "d", json!({ "store": bucket.url() }));
    let proxy = Proxy::start(server.mounts_address());
    let start = |address: &str| {
        let token = server.token("d", true);
        Mount::start(address, &token, &["--no-writeback-cache"])
    };
    let (Some(mount), Some(other)) = (start(&proxy.address), start(&server.mounts_address()))
    else {
        return;
    };
    // A program of its own: with the file open here, no other process starts while the mount is cut
    // off. It syncs once its input ends.
    let mut program = Command::new("python3")
        .args(["-c", WRITE_THEN_SYNC])
        .arg(mount.path().join("bob/own-0a1f/log.txt"))
        .stdin(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    std::thread::sleep(Duration::from_millis(300));
    proxy.cut();
    let mut input = program.stdin.take().unwrap();
    input.write_all(b"unsent").unwrap();
    let rule = json!({ "add_patterns": [PRIVATE] });
    eventually("the rule", Duration::from_secs(30), || {
        server
            .json("POST", "/v1/disks/d/exclude", Some(rule.clone()))
            .0
            == 200
    });
    assert!(other.stop().0);
    server.restart();
    proxy.join();
    drop(input);
    let ended = program.wait_with_output().unwrap();
    let said = String::from_utf8_lossy(&ended.stderr);
    assert_eq!(
        (ended.status.code(), said.trim()),
        (Some(1), "fsync failed")
    );
    assert_eq!(bucket.object("bob/own-0a1f/log.txt").unwrap(), b"");
}

/// X8 and X17: a rule that has to wait for a file that cannot get into its bucket. A caller that hangs
/// up leaves nobody held back, and one that asks again at once does not hold the writers again.
#[test]
fn x8_x17_a_rule_that_waits_in_vain_lets_writers_go() {
    use std::os::unix::fs::PermissionsExt;
    let bucket = Bucket::new();
    bucket.write("bob/own-0a1f/log.txt", b"");
    let server = Harness::start(&ONE_LISTING);
    create_plain(&server, "d", json!({ "store": bucket.url() }));
    let Some(mount) = Mount::start(&server.mounts_address(), &server.token("d", true), &[]) else {
        return;
    };
    let dir = bucket.root().join("bob/own-0a1f");
    let open = |mode: u32| fs::set_permissions(&dir, fs::Permissions::from_mode(mode)).unwrap();
    open(0o500);
    if fs::write(dir.join("root"), b"").is_ok() {
        return open(0o700);
    }
    fs::write(mount.path().join("bob/own-0a1f/new.txt"), b"not there yet").unwrap();
    let lease = || {
        let status = Command::new(env!("CARGO_BIN_EXE_file-system"))
            .arg("status")
            .arg(mount.path())
            .output()
            .unwrap();
        let status: serde_json::Value = serde_json::from_slice(&status.stdout).unwrap();

        status["lease"].as_str().unwrap().to_string()
    };
    let rule = json!({ "add_patterns": [PRIVATE] });
    server.ask_and_hang_up("POST", "/v1/disks/d/exclude", &rule);
    eventually("the shared lease", Duration::from_secs(5), || {
        lease() == "shared"
    });
    eventually("the whole lease", Duration::from_secs(25), || {
        lease() == "whole"
    });

    let ask = || server.json("POST", "/v1/disks/d/exclude", Some(rule.clone()));
    assert_eq!(ask().0, 503);
    let asked = Instant::now();
    let again = ask();
    assert_eq!(again.0, 503, "{}", again.1);
    assert!(
        asked.elapsed() < Duration::from_secs(1),
        "{:?}",
        asked.elapsed()
    );
    open(0o700);
    eventually("the rule", Duration::from_secs(30), || ask().0 == 200);
    assert_eq!(
        bucket.object("bob/own-0a1f/new.txt").unwrap(),
        b"not there yet"
    );
}

/// Y3: killed in the middle of hiding, a disk that says it has the rule shows nothing of it.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn y3_a_kill_while_hiding_shows_nothing() {
    let bucket = Bucket::new();
    bucket.write("bob/own-0a1f/mine.txt", b"private");
    bucket.write("bob/open.txt", b"shared");
    let fault = [("FILE_SYSTEM_FAULT", "crash-in-hide")];
    let mut server = Harness::start_with_env(&ONE_LISTING, &fault);
    create_plain(&server, "d", json!({ "store": bucket.url() }));
    let asked = std::panic::catch_unwind(|| {
        let rule = json!({ "add_patterns": [PRIVATE] });
        server.json("POST", "/v1/disks/d/exclude", Some(rule))
    });
    assert!(asked.is_err(), "the server did not stop: {asked:?}");
    server.restart_with_env(&[]);
    let status = server.json("GET", "/v1/disks/d", None).1;
    let ruled = status["plain"]["exclude_patterns"] == json!([PRIVATE]);
    let shown = paths(&server, "d");
    let hidden = shown.iter().any(|path| path.contains("own-0a1f"));
    assert!(!(ruled && hidden), "{shown:?}");
    eventually("the folder again", Duration::from_secs(15), || {
        ruled || paths(&server, "d").contains(&"/bob/own-0a1f/mine.txt".to_string())
    });
    assert_eq!(bucket.object("bob/own-0a1f/mine.txt").unwrap(), b"private");
}

/// Z6: files put into a folder while it is hidden: none stays visible, and each that was taken is in
/// the bucket.
#[test]
fn z6_nothing_lands_in_a_folder_while_it_is_hidden() {
    let bucket = Bucket::new();
    bucket.write("bob/own-0a1f/mine.txt", b"private");
    for file in 0..400 {
        bucket.write(&format!("bob/own-0a1f/many/{file}"), b"private");
    }
    let server = Harness::start(&FAST);
    create_plain(&server, "d", json!({ "store": bucket.url() }));
    let done = std::sync::atomic::AtomicBool::new(false);
    let taken = std::thread::scope(|scope| {
        let putter = scope.spawn(|| {
            let mut taken = Vec::new();
            for file in 0.. {
                if done.load(std::sync::atomic::Ordering::SeqCst) {
                    break;
                }
                // With pauses, so the bucket catches up now and then.
                if file % 5 == 0 {
                    std::thread::sleep(Duration::from_millis(2_200));
                }
                let name = format!("bob/own-0a1f/new-{file}");
                let path = format!("/v1/disks/d/file?path=/{name}");
                if server.http("PUT", &path, Some(b"new"), &[]).0 < 300 {
                    taken.push(name);
                }
            }

            taken
        });
        eventually("the rule", Duration::from_secs(60), || {
            let rule = json!({ "add_patterns": [PRIVATE] });
            server.json("POST", "/v1/disks/d/exclude", Some(rule)).0 == 200
        });
        done.store(true, std::sync::atomic::Ordering::SeqCst);

        putter.join().unwrap()
    });
    assert_eq!(paths(&server, "d"), Vec::<String>::new());
    for name in taken {
        assert!(
            bucket.object(&name).is_some(),
            "{name} was taken and is nowhere"
        );
    }
}

/// Z7: what cannot be in the bucket is hidden as well: an empty folder, a pipe. A file that only the
/// disk has is not thrown away for it: the rule is refused until it has another name.
#[test]
fn z7_a_rule_hides_what_no_bucket_holds() {
    let bucket = Bucket::new();
    bucket.write("bob/open.txt", b"shared");
    let server = Harness::start(&FAST);
    create_plain(&server, "d", json!({ "store": bucket.url() }));
    let mut mount = server.connect(&server.token("d", true), "m").unwrap();
    let bob = listed_ino(&server, "d", "/", "bob");
    let own = mount.commit_create(bob, "own-0a1f", Kind::Dir);
    mount.commit_create(own, "empty", Kind::Dir);
    mount.commit_create(own, "pipe", Kind::Fifo);
    mount.commit_create(own, "empty\u{1}too", Kind::Dir);
    let odd = mount.commit_create(own, "odd\u{1}name", Kind::Dir);
    let file = mount.commit_create(odd, "file", Kind::File);
    mount.commit(vec![common::write(file, 0, b"only here")], true);
    mount.bye();
    let rule = || {
        let rule = json!({ "add_patterns": [PRIVATE] });
        server.json("POST", "/v1/disks/d/exclude", Some(rule))
    };
    let mut answer = (503, json!(null));
    eventually("an answer", Duration::from_secs(20), || {
        answer = rule();
        answer.0 != 503
    });
    assert_eq!(answer.0, 409, "{}", answer.1);
    assert!(answer.1.to_string().contains("own-0a1f"), "{}", answer.1);
    assert!(paths(&server, "d").len() > 2);
    let mut mount = server.connect(&server.token("d", true), "n").unwrap();
    let gone = Op::Unlink {
        parent: odd,
        name: b"file".to_vec(),
    };
    mount.commit(vec![gone], true);
    mount.bye();
    eventually("the rule", Duration::from_secs(20), || rule().0 == 200);
    assert_eq!(paths(&server, "d"), ["/bob", "/bob/open.txt"]);
}

/// X3: a mount with a long queue to sort out, on a disk with patterns and many files: every other
/// writer still gets its answers well within the time after which it counts as gone.
#[test]
fn x3_a_long_queue_on_a_disk_with_patterns_holds_nobody_up() {
    let bucket = Bucket::new();
    let server = Harness::start(&SLOW_QUIET);
    create_plain(
        &server,
        "d",
        json!({ "store": bucket.url(), "exclude_patterns": [PRIVATE] }),
    );
    let mut mount = server.connect(&server.token("d", true), "m").unwrap();
    let bob = mount.commit_create(ROOT_INO, "bob", Kind::Dir);
    let files = |from: u64, count: u64, name: &str| -> Vec<Op> {
        let file = |at: u64| common::create(bob, &format!("{name}-{at}"), from + at, Kind::File);
        (0..count).map(file).collect()
    };
    let first = mount.numbers().0;
    for part in 0..5 {
        mount.commit(
            files(first + part * 5_000, 5_000, &format!("old-{part}")),
            false,
        );
    }
    let done = std::sync::atomic::AtomicBool::new(false);
    let (took, slowest) = std::thread::scope(|scope| {
        let other = scope.spawn(|| {
            let mut slowest = Duration::ZERO;
            while !done.load(std::sync::atomic::Ordering::SeqCst) {
                let asked = std::time::Instant::now();
                server.json("GET", "/v1/disks/d", None);
                slowest = slowest.max(asked.elapsed());
            }

            slowest
        });
        std::thread::sleep(Duration::from_millis(100));
        let started = std::time::Instant::now();
        let answer = mount.request(&file_system::proto::Request::CommitEach {
            id: 1_000,
            seen: mount.head_seq,
            ops: files(first + 40_000, 10_000, "new"),
            was: vec![file_system::proto::Was::default(); 10_000],
            short: Vec::new(),
        });
        let file_system::proto::Response::CommittedEach { refused, .. } = answer else {
            panic!("{answer:?}");
        };
        assert_eq!(refused, []);
        done.store(true, std::sync::atomic::Ordering::SeqCst);

        (started.elapsed(), other.join().unwrap())
    });
    println!("10000 changes over 25000 files took {took:?}, another call waited {slowest:?}");
    // Under a second on a quiet machine, more than a minute when each change was placed anew.
    assert!(slowest < Duration::from_secs(20), "{slowest:?}");
}

/// Z15: a pattern that can match nothing, or would match more than its name, is refused.
#[test]
fn z15_only_patterns_that_mean_something() {
    let bucket = Bucket::new();
    let server = Harness::start(&FAST);
    create_plain(&server, "d", json!({ "store": bucket.url() }));
    let rule = |pattern: &str| {
        let rule = json!({ "add_patterns": [pattern] });
        server.json("POST", "/v1/disks/d/exclude", Some(rule)).0
    };
    let bad = [
        "", "/", "a", "a//", "/a/", "a)|(b/", "a|b/", "^a/", "a$/", "a.+/", "[/", "[]/", "[z-a]/",
        "[^a]/", "a{0}/", "a{999}/", "{3}/", "../", "./", "a\\d/", "a?/",
    ];
    for bad in bad {
        assert_eq!(rule(bad), 400, "{bad}");
    }
    // A star stands for any run of characters, a dot for itself.
    assert_eq!(rule("*/tmp-*/"), 200);
    assert_eq!(rule("v1.[0-9]/"), 200);
    let put = |path: &str| {
        let path = format!("/v1/disks/d/file?path={path}");
        server.http("PUT", &path, Some(b"x"), &[]).0
    };
    assert_eq!(
        (put("/x/tmp-1/f"), put("/x/tmp-/f"), put("/v1.7/f")),
        (403, 403, 403)
    );
    assert_eq!(
        (put("/x/tmp/f"), put("/v1x7/f"), put("/x/y/tmp-1/f")),
        (200, 200, 200)
    );
}

/// W11: a private folder in a private folder: hidden with the outer one, and in the outer one's own
/// disk by the same rule.
#[test]
fn w11_a_rule_counts_from_each_disks_root() {
    let bucket = Bucket::new();
    bucket.write("agent/own-0a1f/users/own-1111/deep.txt", b"of a user");
    bucket.write("agent/own-0a1f/users/list.txt", b"of the agent");
    let server = Harness::start(&FAST);
    let plain = |store: String| json!({ "store": store, "exclude_patterns": [PRIVATE] });
    create_plain(&server, "shared", plain(bucket.url()));
    create_plain(
        &server,
        "agent",
        plain(format!("{}/agent/own-0a1f", bucket.url())),
    );
    let inner = format!("{}/agent/own-0a1f/users/own-1111", bucket.url());
    create_plain(&server, "user", plain(inner));
    assert_eq!(paths(&server, "shared"), Vec::<String>::new());
    assert_eq!(paths(&server, "agent"), ["/users", "/users/list.txt"]);
    assert_eq!(paths(&server, "user"), ["/deep.txt"]);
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

/// The keys Broods hands out may use only `own/*`: the prefix has an object of its own name, as the S3
/// console makes one for a folder, and what it stands for lies outside.
#[test]
fn keys_for_one_prefix_list_it_and_its_own_marker() {
    scoped_keys(true);
}

/// Keys that may list only `own/` itself hear 403 for every key that is not there.
#[test]
fn keys_that_hear_403_for_what_is_not_there_work_all_the_same() {
    scoped_keys(false);
}

fn scoped_keys(by_name: bool) {
    let s3 = FakeS3::start();
    let there: [(&str, &[u8]); 5] = [
        ("own/", b""),
        ("own/dir/file", b"content"),
        ("own/dir/old", b"old"),
        ("own/empty/", b""),
        ("own/nothing", b""),
    ];
    for (key, body) in there {
        s3.set(key, Some(body));
    }
    s3.scope("own/", by_name);
    let server = Harness::start(&[
        "--allow-private-endpoints",
        "--plain-quiet-secs",
        "0",
        "--plain-relist-secs",
        "2",
    ]);
    let store = json!({
        "store": "s3://bucket/own",
        "region": "us-east-1",
        "endpoint": format!("http://{}", s3.address),
        "credentials": {"access_key_id": "test", "secret_access_key": "test", "expires_at": unix_now() + 3600},
    });
    let all = ["/dir", "/dir/file", "/dir/old", "/empty", "/nothing"];
    create_plain(&server, "own", store.clone());
    eventually("the listing", Duration::from_secs(10), || {
        paths(&server, "own") == all
    });
    let status = |disk: &str| {
        let path = format!("/v1/disks/{disk}");

        server.json("GET", &path, None).1
    };
    let plain = &status("own")["plain"];
    assert_eq!(plain["credentials"], "valid", "{plain}");
    assert_eq!(plain["not_imported_count"], 0, "{plain}");

    let made = server.json("PUT", "/v1/disks/i", Some(json!({ "import": store })));
    assert_eq!(made.0, 201, "{}", made.1);
    eventually("the import", Duration::from_secs(20), || {
        status("i")["import"]["state"] == "complete"
    });
    assert_eq!(paths(&server, "i"), all);

    // New files, a rename that is a copy in the bucket, a delete, and one of an object that is gone.
    put_file(&server, "own", "/new", b"new");
    let moved = json!({ "from": "/dir/file", "to": "/dir/moved" });
    let renamed = server.json("POST", "/v1/disks/own/rename", Some(moved));
    assert_eq!(renamed.0, 200, "{}", renamed.1);
    s3.set("own/dir/old", None);
    let gone = server.http("DELETE", "/v1/disks/own/file?path=/dir/old", None, &[]);
    assert_eq!(gone.0, 200);
    eventually("the bucket", Duration::from_secs(20), || {
        s3.object("own/new").is_some()
            && s3.object("own/dir/moved").as_deref() == Some(b"content")
            && s3.object("own/dir/file").is_none()
            && status("own")["plain"]["pending"] == 0
    });
    assert_eq!(s3.object("own/").as_deref(), Some(&b""[..]));

    let report = server.json("POST", "/v1/disks/i/import/verify", None).1;
    let mismatched = report["mismatched"].as_array().unwrap();
    let gone = |file: &serde_json::Value| file["reason"] == "gone from the bucket";
    assert!(
        mismatched.len() == 2 && mismatched.iter().all(gone),
        "{report}"
    );

    // One that is there and forbidden is not taken for one that is not there.
    s3.seal("own/theirs", b"theirs");
    put_file(&server, "own", "/theirs", b"ours");
    eventually("the refusal", Duration::from_secs(10), || {
        status("own")["plain"]["credentials"] == "rejected"
    });
    std::thread::sleep(Duration::from_secs(3));
    assert_eq!(s3.object("own/theirs").as_deref(), Some(&b"theirs"[..]));
    assert_eq!(read_file(&server, "own", "/theirs").1, b"ours");
}

/// A file of `len` bytes that no other offset repeats within 251 bytes.
fn pattern(len: usize, seed: u8) -> Vec<u8> {
    (0..len)
        .map(|at| ((at % 251) as u8).wrapping_add(seed))
        .collect()
}

/// Writes `body` through the file API in commits of at most 48 MiB.
fn put_large(server: &Harness, disk: &str, path: &str, body: &[u8]) {
    let mut chunks = body.chunks(48 << 20);
    put_file(server, disk, path, chunks.next().unwrap_or_default());
    for chunk in chunks {
        let append = format!("/v1/disks/{disk}/file?path={path}&append=1");
        assert_eq!(server.http("POST", &append, Some(chunk), &[]).0, 200);
    }
}

/// Names the bucket cannot hold stay on the disk and show in the status, each with its reason:
/// a key over 1,024 bytes, a control character and, through a mount, a name that is not UTF-8.
/// A key the tree cannot take, below a key that is a file, stays in the bucket and shows too.
#[test]
fn unmirrorable_names_are_listed_in_status() {
    let bucket = Bucket::new();
    let server = Harness::start(&LOCAL_FAST);
    let s3 = FakeS3::start();
    for (key, body) in [("clash", "a file"), ("clash/inner", "below a file")] {
        let url = format!("http://{}/bucket/own/{key}", s3.address);
        assert!(ureq::put(&url).send_bytes(body.as_bytes()).is_ok());
    }
    let plain = json!({
        "store": "s3://bucket/own",
        "region": "us-east-1",
        "endpoint": format!("http://{}", s3.address),
        "credentials": {"access_key_id": "test", "secret_access_key": "test"},
    });
    let clashing = create_plain(&server, "clash", plain);
    assert_eq!(clashing["plain"]["not_imported_count"], 1, "{clashing}");
    assert_eq!(clashing["plain"]["not_imported"][0]["key"], "clash/inner");
    assert_eq!(read_file(&server, "clash", "/clash").1, b"a file");

    create_plain(&server, "own", json!({ "store": bucket.url() }));
    put_file(&server, "own", "/ok.txt", b"fine");
    let deep_dir = [&"d".repeat(250)[..]; 5].join("/");
    let deep = format!("/{deep_dir}/long.txt");
    put_file(&server, "own", &deep, b"too deep for a key");
    put_file(&server, "own", "/bell%07.txt", b"a control character");
    let mount = Mount::start(&server.mounts_address(), &server.token("own", true), &[]);
    if let Some(mount) = &mount {
        use std::os::unix::ffi::OsStrExt;
        let latin = std::ffi::OsStr::from_bytes(b"caf\xe9.txt");
        fs::write(mount.path().join(latin), b"latin-1").unwrap();
    }
    let expected = match &mount {
        Some(_) => 3,
        None => 2,
    };
    eventually("every name on the disk", Duration::from_secs(15), || {
        let status = server.json("GET", "/v1/disks/own", None).1;
        bucket.object("ok.txt").as_deref() == Some(&b"fine"[..])
            && pending(&server, "own") == 0
            && status["plain"]["not_mirrored_count"] == expected
    });
    let status = server.json("GET", "/v1/disks/own", None).1;
    let listed = status["plain"]["not_mirrored"].as_array().unwrap().clone();
    let reason = |key: &str| {
        listed
            .iter()
            .find(|entry| entry["key"] == key)
            .map(|entry| entry["reason"].as_str().unwrap().to_string())
    };
    assert_eq!(
        reason(&deep_dir).as_deref(),
        Some("the key is longer than 1,024 bytes"),
        "the first directory whose key is too long, with all below it"
    );
    assert_eq!(
        reason("bell\u{7}.txt").as_deref(),
        Some("the name holds a control character")
    );
    if mount.is_some() {
        assert_eq!(
            reason("caf\u{fffd}.txt").as_deref(),
            Some("the name is not UTF-8")
        );
    }
    assert_eq!(status["plain"]["not_imported_count"], 0);
    assert_eq!(bucket.objects(), vec!["ok.txt=fine".to_string()]);
    assert_eq!(read_file(&server, "own", &deep).1, b"too deep for a key");
}

/// `POST /v1/disks/{id}/relist` brings an object another tool put in the bucket in at once,
/// with the next listing ten minutes away. A disk that is not plain answers 409.
#[test]
fn relist_now_brings_a_bucket_object_in() {
    let bucket = Bucket::new();
    let server = Harness::start(&SLOW_QUIET);
    create_plain(&server, "own", json!({ "store": bucket.url() }));
    bucket.write("outside/new.txt", b"put by another tool");
    assert_eq!(read_file(&server, "own", "/outside/new.txt").0, 404);

    let (status, answer) = server.json("POST", "/v1/disks/own/relist", None);
    assert_eq!(status, 200, "{answer}");
    assert_eq!(answer["plain"]["pending"], 0);
    assert_eq!(
        read_file(&server, "own", "/outside/new.txt"),
        (200, b"put by another tool".to_vec())
    );

    assert_eq!(server.json("PUT", "/v1/disks/managed", None).0, 201);
    assert_eq!(server.json("POST", "/v1/disks/managed/relist", None).0, 409);
}

/// A crash after the first part of a multipart upload leaves the object the bucket had: the
/// parts never show as the object. After the restart the whole file goes up. The
/// `crash-mid-multipart` hook aborts the server once one part is in. Runs against a real bucket
/// too, see `Bucket::from_env`.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn crash_mid_multipart_upload_keeps_the_previous_object() {
    let bucket = Bucket::from_env();
    let flags = ["--plain-quiet-secs", "3", "--plain-relist-secs", "600"];
    let mut server =
        Harness::start_with_env(&flags, &[("FILE_SYSTEM_FAULT", "crash-mid-multipart")]);
    create_plain(&server, "own", bucket.plain());
    put_file(&server, "own", "/data.bin", b"the previous object");
    eventually(
        "the first version in the bucket",
        Duration::from_secs(30),
        || bucket.object("data.bin").as_deref() == Some(&b"the previous object"[..]),
    );
    let big = pattern(80 << 20, 3);
    put_large(&server, "own", "/data.bin", &big);
    eventually(
        "the server stopped by the fault",
        Duration::from_secs(60),
        || server.exited(),
    );
    assert_eq!(
        bucket.object("data.bin").as_deref(),
        Some(&b"the previous object"[..]),
        "a partial upload became the object"
    );

    server.restart_with(&flags);
    if let Some(credentials) = bucket.credentials_update() {
        let (status, _) = server.json("PUT", "/v1/disks/own/credentials", Some(credentials));
        assert_eq!(status, 204);
    }
    eventually(
        "the whole file in the bucket",
        Duration::from_secs(120),
        || pending(&server, "own") == 0,
    );
    assert!(bucket.object("data.bin") == Some(big));
    assert_eq!(server.json("POST", "/v1/disks/own/relist", None).0, 200);
    let listing = server.json("GET", "/v1/disks/own/files?path=/", None).1;
    let names: Vec<&str> = listing["files"]
        .as_array()
        .unwrap()
        .iter()
        .map(|file| file["name"].as_str().unwrap())
        .collect();
    assert_eq!(
        names,
        vec!["data.bin"],
        "the parts of the crashed upload were imported"
    );
}

/// An S3-compatible store with static keys: imports, ranged reads of an imported object, a
/// multipart upload, and the region the bucket names found when none is given.
#[test]
fn plain_disk_round_trip_on_minio() {
    let Some(minio) = minio() else {
        return;
    };
    let bucket = Bucket::minio(&minio);
    let imported = pattern(20 << 20, 1);
    bucket.write("seed/imported.bin", &imported);
    let server = Harness::start(&LOCAL_FAST);
    let mut plain = bucket.plain();
    plain.as_object_mut().unwrap().remove("region");
    let created = create_plain(&server, "own", plain);
    assert_eq!(created["plain"]["bucket_region"], MINIO_REGION, "{created}");

    let range = [("Range", "bytes=12345678-12399999")];
    let (status, body) = server.http(
        "GET",
        "/v1/disks/own/file?path=/seed/imported.bin",
        None,
        &range,
    );
    assert_eq!(status, 206);
    assert!(body == imported[12345678..12400000]);

    let big = pattern(96 << 20, 2);
    put_large(&server, "own", "/out/big.bin", &big);
    put_file(&server, "own", "/out/small.txt", b"small");
    eventually(
        "the uploads in the bucket",
        Duration::from_secs(120),
        || pending(&server, "own") == 0,
    );
    assert!(bucket.object("out/big.bin") == Some(big));
    assert_eq!(
        bucket.object("out/small.txt").as_deref(),
        Some(&b"small"[..])
    );
    let s3 = bucket.s3.as_ref().unwrap();
    let head = s3
        .aws(
            &[
                "s3api",
                "head-object",
                "--bucket",
                "file-system",
                "--key",
                "own/out/big.bin",
            ],
            b"",
        )
        .unwrap();
    let head: serde_json::Value = serde_json::from_slice(&head).unwrap();
    assert!(
        head["ETag"].as_str().unwrap().ends_with("-6\""),
        "not six parts of 16 MiB: {head}"
    );
}

/// A bucket that names its region gets requests signed for it when the create leaves the region
/// out: MinIO refuses any other. Against a real bucket too when `FILE_SYSTEM_PLAIN_TEST_STORE` is
/// set. Keys the bucket itself refuses show as `rejected`, and a read that needs it answers 502,
/// until keys that work come.
#[test]
fn rejected_credentials_show_on_minio() {
    let Some(minio) = minio() else {
        return;
    };
    let bucket = Bucket::minio(&minio);
    bucket.write("old.txt", b"in the bucket");
    let server = Harness::start(&LOCAL_FAST);
    create_plain(&server, "own", bucket.plain());
    let state = || server.json("GET", "/v1/disks/own", None).1["plain"]["credentials"].clone();
    assert_eq!(state(), "valid");
    let send = |secret: &str| {
        let mut update = bucket.credentials_update().unwrap();
        update["secret_access_key"] = json!(secret);
        let (status, _) = server.json("PUT", "/v1/disks/own/credentials", Some(update));
        assert_eq!(status, 204);
    };
    send("rotated-away");
    let path = "/v1/disks/own/file?path=/old.txt";
    assert_eq!(server.http("GET", path, None, &[]).0, 502);
    assert_eq!(state(), "rejected");
    send(MINIO_KEYS.1);
    assert_eq!(read_file(&server, "own", "/old.txt").1, b"in the bucket");
    assert_eq!(state(), "valid");
    send("rotated-away");
    eventually("the listing refused", Duration::from_secs(20), || {
        state() == "rejected"
    });
}

#[test]
fn plain_disk_detects_bucket_region() {
    if let Some(minio) = minio() {
        let bucket = Bucket::minio(&minio);
        let server = Harness::start(&LOCAL_FAST);
        let mut plain = bucket.plain();
        plain.as_object_mut().unwrap().remove("region");
        let created = create_plain(&server, "own", plain);
        assert_eq!(created["plain"]["bucket_region"], MINIO_REGION);
        assert_eq!(created["plain"]["region"], serde_json::Value::Null);
        put_file(
            &server,
            "own",
            "/signed.txt",
            b"signed for the right region",
        );
        eventually("the file in the bucket", Duration::from_secs(15), || {
            bucket.object("signed.txt").as_deref() == Some(&b"signed for the right region"[..])
        });
    }
    let bucket = Bucket::from_env();
    let Some(s3) = &bucket.s3 else {
        eprintln!("skipped the real bucket: FILE_SYSTEM_PLAIN_TEST_STORE is not set");
        return;
    };
    let server = Harness::start(&FAST);
    let mut plain = bucket.plain();
    plain.as_object_mut().unwrap().remove("region");
    let created = create_plain(&server, "real", plain);
    assert_eq!(created["plain"]["bucket_region"], s3.region.as_str());
    put_file(&server, "real", "/signed.txt", b"found the region");
    eventually("the file in the bucket", Duration::from_secs(30), || {
        bucket.object("signed.txt").as_deref() == Some(&b"found the region"[..])
    });
}

/// A public bucket read with no credentials: it imports and reads, refuses every change with
/// 403 (EROFS), takes no credentials, and brings outside changes in.
#[test]
fn anonymous_bucket_is_read_only_on_minio() {
    let Some(minio) = minio() else {
        return;
    };
    let bucket = Bucket::minio(&minio);
    let s3 = bucket.s3.as_ref().unwrap();
    let policy = json!({
        "Version": "2012-10-17",
        "Statement": [{
            "Effect": "Allow",
            "Principal": {"AWS": ["*"]},
            "Action": ["s3:GetObject", "s3:ListBucket", "s3:GetBucketLocation"],
            "Resource": ["arn:aws:s3:::file-system", "arn:aws:s3:::file-system/*"],
        }],
    });
    let policy = policy.to_string();
    let set = s3.aws(
        &[
            "s3api",
            "put-bucket-policy",
            "--bucket",
            "file-system",
            "--policy",
            &policy,
        ],
        b"",
    );
    assert!(set.is_some(), "the public read policy was refused");
    bucket.write("public/readme.txt", b"anyone may read this");
    let server = Harness::start(&LOCAL_FAST);
    let plain = json!({
        "store": "s3://file-system/own",
        "region": MINIO_REGION,
        "endpoint": minio.url(),
        "anonymous": true,
    });
    let mut keyed = plain.clone();
    keyed["credentials"] = bucket.credentials().unwrap();
    let (status, answer) = server.json("PUT", "/v1/disks/keyed", Some(json!({ "plain": keyed })));
    assert_eq!(status, 502, "{answer}");
    assert!(!answer.to_string().contains(MINIO_KEYS.1));

    let created = create_plain(&server, "pub", plain);
    assert_eq!(created["plain"]["anonymous"], true);
    assert_eq!(created["plain"]["credentials"], "valid");
    assert_eq!(
        read_file(&server, "pub", "/public/readme.txt"),
        (200, b"anyone may read this".to_vec())
    );
    let (status, _) = server.http(
        "PUT",
        "/v1/disks/pub/file?path=/public/new.txt",
        Some(b"refused"),
        &[],
    );
    assert_eq!(status, 403);
    let (status, _) = server.http(
        "DELETE",
        "/v1/disks/pub/file?path=/public/readme.txt",
        None,
        &[],
    );
    assert_eq!(status, 403);
    bucket.write("public/later.txt", b"came later");
    assert_eq!(server.json("POST", "/v1/disks/pub/relist", None).0, 200);
    assert_eq!(
        read_file(&server, "pub", "/public/later.txt"),
        (200, b"came later".to_vec())
    );
    settles(&server, "pub");
}

/// Azure Blob with an account key: imports, uploads, renames, a wrong key refused without
/// showing it.
#[test]
fn plain_disk_round_trips_on_azurite() {
    let Some(azurite) = azurite() else {
        return;
    };
    let (status, _) = azure(
        &azurite,
        "PUT",
        "file-system/own/seed/hello.txt",
        b"from azure",
    );
    assert_eq!(status, 201);
    let server = Harness::start(&LOCAL_FAST);
    let plain = |key: &str| {
        json!({
            "store": format!("az://{AZURITE_ACCOUNT}/file-system/own"),
            "endpoint": format!("{}/{AZURITE_ACCOUNT}", azurite.url()),
            "credentials": {"account_key": key},
        })
    };
    let wrong = "d3JvbmcgYnV0IHdlbGwgZm9ybWVkIGtleSBmb3IgdGhlIHRlc3Q=";
    let (status, answer) = server.json(
        "PUT",
        "/v1/disks/wrong",
        Some(json!({ "plain": plain(wrong) })),
    );
    assert_eq!(status, 502, "{answer}");
    assert!(!answer.to_string().contains(wrong), "{answer}");

    create_plain(&server, "own", plain(AZURITE_KEY));
    assert_eq!(
        read_file(&server, "own", "/seed/hello.txt"),
        (200, b"from azure".to_vec())
    );
    put_file(&server, "own", "/notes/a.txt", b"written to azure");
    let big = pattern(70 << 20, 4);
    put_large(&server, "own", "/big.bin", &big);
    eventually(
        "the files in the container",
        Duration::from_secs(60),
        || pending(&server, "own") == 0,
    );
    assert_eq!(
        azure(&azurite, "GET", "file-system/own/notes/a.txt", b""),
        (200, b"written to azure".to_vec())
    );
    assert!(azure(&azurite, "GET", "file-system/own/big.bin", b"").1 == big);
    let rename = json!({ "from": "/notes/a.txt", "to": "/notes/b.txt" });
    assert_eq!(
        server.json("POST", "/v1/disks/own/rename", Some(rename)).0,
        200
    );
    eventually(
        "the rename in the container",
        Duration::from_secs(30),
        || {
            azure(&azurite, "GET", "file-system/own/notes/a.txt", b"").0 == 404
                && azure(&azurite, "GET", "file-system/own/notes/b.txt", b"").1
                    == b"written to azure"
        },
    );
}

/// GCS on its own API with a service account key: imports, uploads, deletes. The image is the
/// fake-gcs-server fork object_store tests with: upstream 1.52.2 answers an XML API path-style
/// PUT with 400. Neither takes XML multipart uploads, so large files are not tested here.
#[test]
fn plain_disk_round_trips_on_fake_gcs() {
    let Some(gcs) = fake_gcs() else {
        return;
    };
    let upload = format!(
        "{}/upload/storage/v1/b/file-system/o?uploadType=media&name=own/seed/hello.txt",
        gcs.url()
    );
    assert!(ureq::post(&upload).send_bytes(b"from gcs").is_ok());
    let server = Harness::start(&LOCAL_FAST);
    let key =
        json!({"disable_oauth": true, "client_email": "", "private_key": "", "private_key_id": ""});
    let plain = json!({
        "store": "gs://file-system/own",
        "endpoint": gcs.url(),
        "credentials": {"service_account_key": key.to_string()},
    });
    create_plain(&server, "own", plain);
    assert_eq!(
        read_file(&server, "own", "/seed/hello.txt"),
        (200, b"from gcs".to_vec())
    );
    put_file(&server, "own", "/notes/a.txt", b"written to gcs");
    eventually("the file in the bucket", Duration::from_secs(30), || {
        pending(&server, "own") == 0
    });
    assert_eq!(
        gcs_object(&gcs, "own/notes/a.txt").as_deref(),
        Some(&b"written to gcs"[..])
    );
    let (status, _) = server.http(
        "DELETE",
        "/v1/disks/own/file?path=/seed/hello.txt",
        None,
        &[],
    );
    assert_eq!(status, 200);
    eventually("the delete in the bucket", Duration::from_secs(30), || {
        gcs_object(&gcs, "own/seed/hello.txt").is_none()
    });
}

/// Without `--allow-private-endpoints` no scheme reaches a bucket on a private address.
#[test]
fn private_endpoints_are_refused_for_every_scheme() {
    let server = Harness::start(&FAST);
    let keys = json!({
        "access_key_id": "id",
        "secret_access_key": "secret",
        "service_account_key": json!({"disable_oauth": true, "client_email": "", "private_key": "", "private_key_id": ""}).to_string(),
        "account_key": AZURITE_KEY,
    });
    for store in ["s3://bucket/p", "gs://bucket/p", "az://account/container/p"] {
        for endpoint in [
            "http://127.0.0.1:9",
            "http://169.254.169.254",
            "http://[::1]:9",
        ] {
            let plain = json!({ "store": store, "endpoint": endpoint, "credentials": keys });
            let (status, answer) =
                server.json("PUT", "/v1/disks/near", Some(json!({ "plain": plain })));
            assert_eq!(status, 502, "{store} at {endpoint}: {answer}");
            assert!(!answer.to_string().contains(AZURITE_KEY), "{answer}");
        }
    }
}

/// An import into a managed disk over a `file://` bucket: see `import_round_trip`.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn import_shows_the_bucket_at_once_and_copies_it_in() {
    import_round_trip(Bucket::new(), &FAST);
}

/// The same on MinIO, an S3-compatible store with static keys.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn import_round_trip_on_minio() {
    let Some(minio) = minio() else {
        return;
    };
    import_round_trip(Bucket::minio(&minio), &LOCAL_FAST);
}

/// The same on a real bucket, when `FILE_SYSTEM_PLAIN_TEST_STORE` names a prefix there.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn import_round_trip_on_real_bucket() {
    if std::env::var("FILE_SYSTEM_PLAIN_TEST_STORE").is_err() {
        eprintln!("skipped: FILE_SYSTEM_PLAIN_TEST_STORE is not set");
        return;
    }
    import_round_trip(Bucket::from_env(), &FAST);
}

/// An object changed in the bucket before its copy is never read as a mix: it reads EIO and
/// shows as an import error, and the import does not complete.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn import_never_reads_an_object_changed_before_its_copy() {
    let bucket = Bucket::new();
    bucket.write("kept.txt", b"kept");
    bucket.write("edited.txt", b"before the import");
    let server = Harness::start_with_env(&FAST, &[("FILE_SYSTEM_FAULT", "hold-import")]);
    create_import(&server, "imp", &bucket);
    bucket.write("edited.txt", b"after the listing, longer");
    let mut client = server
        .connect(&server.token("imp", false), "reader")
        .unwrap();
    let edited = ino_of(&client.tree(), "edited.txt");
    let mut read_edited = || {
        client.request(&Request::Read {
            ino: edited,
            offset: 0,
            len: 100,
        })
    };

    let answer = read_edited();
    assert!(
        matches!(
            answer,
            Response::Error {
                code: libc::EIO,
                ..
            }
        ),
        "a changed object was read: {answer:?}"
    );
    release_import(&server, "imp", &bucket);
    eventually("the copy of kept.txt", Duration::from_secs(20), || {
        import_status(&server, "imp")["files_done"] == 1
    });
    let status = import_status(&server, "imp");
    assert_eq!(status["state"], "copying", "{status}");
    assert_eq!(status["errors"][0]["key"], "edited.txt", "{status}");
    assert_eq!(read_file(&server, "imp", "/kept.txt").1, b"kept");
    let answer = read_edited();
    assert!(
        matches!(
            answer,
            Response::Error {
                code: libc::EIO,
                ..
            }
        ),
        "{answer:?}"
    );
    let (status, _) = server.json("POST", "/v1/disks/imp/import/delete-source", None);
    assert_eq!(status, 409);
    assert_eq!(
        bucket.object("edited.txt").as_deref(),
        Some(&b"after the listing, longer"[..])
    );
}

/// An object changed before its copy holds an import up only while a file of the disk reads it. One
/// that was written over whole or removed is left out: by name, never verified and never deleted.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn an_import_ends_without_an_object_that_no_file_reads() {
    let bucket = Bucket::new();
    let changed = ["again.txt", "gone.txt", "longer.txt"];
    for key in changed.iter().chain(&["kept.txt"]) {
        bucket.write(key, b"old");
    }
    let mut server = Harness::start_with_env(&FAST, &[("FILE_SYSTEM_FAULT", "hold-import")]);
    create_import(&server, "imp", &bucket);
    for key in changed {
        bucket.write(key, b"changed too early");
    }
    let early = Some(json!({ "name": "early" }));
    let snapshot = server.json("POST", "/v1/disks/imp/snapshots", early);
    assert_eq!(snapshot.0, 201, "{}", snapshot.1);
    release_import(&server, "imp", &bucket);
    let status = || import_status(&server, "imp");
    eventually("the errors", Duration::from_secs(20), || {
        status()["error_count"] == 3 && status()["files_done"] == 1
    });

    put_file(&server, "imp", "/again.txt", b"by hand");
    let gone = server.http("DELETE", "/v1/disks/imp/file?path=/gone.txt", None, &[]);
    assert_eq!(gone.0, 200);
    let append = "/v1/disks/imp/file?path=/longer.txt&append=1";
    assert_eq!(server.http("POST", append, Some(b"er"), &[]).0, 200);
    release_import(&server, "imp", &bucket);
    eventually("one error left", Duration::from_secs(20), || {
        status()["error_count"] == 1
    });
    let still = status();
    assert_eq!(still["state"], "copying", "{still}");
    assert_eq!(still["errors"][0]["key"], "longer.txt", "{still}");
    assert_eq!(still["left_out_count"], 2, "{still}");
    let refused = server.json("POST", "/v1/disks/imp/import/verify", None);
    assert_eq!(refused.0, 409, "{}", refused.1);

    put_file(&server, "imp", "/longer.txt", b"by hand too");
    release_import(&server, "imp", &bucket);
    eventually("the import complete", Duration::from_secs(20), || {
        status()["state"] == "complete"
    });
    server.restart();
    let status = import_status(&server, "imp");
    let named = |list: &serde_json::Value| {
        let names = list.as_array().unwrap().iter();
        let mut names: Vec<_> = names.map(|file| file["key"].clone()).collect();
        names.sort_by_key(ToString::to_string);

        json!(names)
    };
    assert_eq!(named(&status["left_out"]), json!(changed), "{status}");
    assert_eq!(status["error_count"], 0, "{status}");
    assert_eq!(
        (&status["files"], &status["files_done"]),
        (&json!(4), &json!(1))
    );
    release_import(&server, "imp", &bucket);
    let (_, report) = server.json("POST", "/v1/disks/imp/import/verify", None);
    assert_eq!(named(&report["left_out"]), json!(changed), "{report}");
    assert_eq!(report["verified"], true, "{report}");
    assert_eq!(
        (&report["files"], &report["matched"]),
        (&json!(1), &json!(1))
    );
    let (_, deleted) = server.json("POST", "/v1/disks/imp/import/delete-source", None);
    assert_eq!(deleted["deleted"], 1, "{deleted}");
    let left = changed.map(|key| format!("{key}=changed too early"));
    assert_eq!(bucket.objects(), left);

    // The snapshot still names the old objects: they read as an error, as before, never as the new ones.
    let branch = json!({ "new_disk": "early", "from_snapshot": "early" });
    let branched = server.json("POST", "/v1/disks/imp/branches", Some(branch));
    assert_eq!(branched.0, 201, "{}", branched.1);
    assert_eq!(read_file(&server, "early", "/kept.txt").1, b"old");
    for key in changed {
        assert_ne!(read_file(&server, "early", &format!("/{key}")).0, 200);
    }
    assert_eq!(read_file(&server, "imp", "/again.txt").1, b"by hand");
}

/// Once copied, an object changed in the bucket fails verification, and the delete refuses and
/// deletes nothing.
#[test]
fn import_delete_refuses_when_a_source_object_changed() {
    let bucket = Bucket::new();
    bucket.write("a.txt", b"a");
    bucket.write("b.txt", b"b");
    let server = Harness::start(&FAST);
    create_import(&server, "imp", &bucket);
    eventually("the import complete", Duration::from_secs(20), || {
        import_status(&server, "imp")["state"] == "complete"
    });
    bucket.write("b.txt", b"b, edited by another tool");

    let (status, report) = server.json("POST", "/v1/disks/imp/import/verify", None);
    assert_eq!(status, 200);
    assert_eq!(report["verified"], false, "{report}");
    assert_eq!(report["mismatched"][0]["key"], "b.txt", "{report}");
    let (status, refused) = server.json("POST", "/v1/disks/imp/import/delete-source", None);
    assert_eq!(status, 409, "{refused}");
    assert_eq!(refused["report"]["matched"], 1, "{refused}");
    assert_eq!(
        bucket.objects(),
        vec!["a.txt=a", "b.txt=b, edited by another tool"]
    );
    assert_eq!(read_file(&server, "imp", "/b.txt").1, b"b");
}

/// The import round trip on any bucket, with the copier held until `release_import`: the
/// listing shows at once and reads come from the bucket; a snapshot and a branch are taken and
/// the disk is changed mid-import; a restart keeps the import; verify and delete refuse until it
/// is complete. Then everything copies, verifies, the bucket's objects are deleted, and the
/// disk, the branch and a branch of the snapshot all read what they held from the copies.
fn import_round_trip(bucket: Bucket, flags: &[&str]) {
    let big = pattern(20 << 20, 7);
    bucket.write("readme.md", b"from before");
    bucket.write("data/big.bin", &big);
    bucket.write("data/deep/leaf.txt", b"leaf");
    bucket.write("gone.txt", b"removed on the disk");
    let mut server = Harness::start_with_env(flags, &[("FILE_SYSTEM_FAULT", "hold-import")]);
    let created = create_import(&server, "imp", &bucket);
    assert_eq!(created["import"]["state"], "copying", "{created}");
    assert_eq!(created["import"]["files"], 4, "{created}");
    let total = (big.len() + 11 + 4 + 19) as u64;
    assert_eq!(created["import"]["bytes"], total, "{created}");

    let (_, listing) = server.json("GET", "/v1/disks/imp/files?path=/data", None);
    let names: Vec<(&str, u64)> = listing["files"]
        .as_array()
        .unwrap()
        .iter()
        .map(|entry| {
            (
                entry["name"].as_str().unwrap(),
                entry["size"].as_u64().unwrap(),
            )
        })
        .collect();
    assert_eq!(names, vec![("big.bin", big.len() as u64), ("deep", 0)]);
    let ranged = server.http(
        "GET",
        "/v1/disks/imp/file?path=/data/big.bin",
        None,
        &[("Range", "bytes=17000000-17000009")],
    );
    assert_eq!(ranged.1, &big[17_000_000..17_000_010]);
    assert_eq!(read_file(&server, "imp", "/readme.md").1, b"from before");
    assert_eq!(import_status(&server, "imp")["files_done"], 0);

    let (status, _) = server.json(
        "POST",
        "/v1/disks/imp/snapshots",
        Some(json!({ "name": "mid" })),
    );
    assert_eq!(status, 201);
    let (status, _) = server.json(
        "POST",
        "/v1/disks/imp/branches",
        Some(json!({ "new_disk": "imp-b" })),
    );
    assert_eq!(status, 201);
    put_file(&server, "imp", "/readme.md", b"changed on the disk");
    let (status, _) = server.http("DELETE", "/v1/disks/imp/file?path=/gone.txt", None, &[]);
    assert_eq!(status, 200);
    assert_eq!(
        read_file(&server, "imp-b", "/gone.txt").1,
        b"removed on the disk"
    );
    for call in ["verify", "delete-source"] {
        let (status, body) = server.json("POST", &format!("/v1/disks/imp/import/{call}"), None);
        assert_eq!(status, 409, "{call} before the import is complete: {body}");
    }

    server.restart();
    release_import(&server, "imp", &bucket);
    let took = eventually("the import complete", Duration::from_secs(120), || {
        import_status(&server, "imp")["state"] == "complete"
    });
    println!("import copied {total} bytes in {took:?}");
    let status = import_status(&server, "imp");
    assert_eq!(
        (&status["files_done"], &status["bytes_done"]),
        (&json!(4), &json!(total))
    );
    let (status, report) = server.json("POST", "/v1/disks/imp/import/verify", None);
    assert_eq!(
        (status, &report["verified"], &report["matched"]),
        (200, &json!(true), &json!(4))
    );
    assert_eq!(
        bucket.object("readme.md").as_deref(),
        Some(&b"from before"[..])
    );

    let (status, deleted) = server.json("POST", "/v1/disks/imp/import/delete-source", None);
    assert_eq!((status, &deleted["deleted"]), (200, &json!(4)), "{deleted}");
    for key in [
        "readme.md",
        "data/big.bin",
        "data/deep/leaf.txt",
        "gone.txt",
    ] {
        assert!(bucket.object(key).is_none(), "{key} is still in the bucket");
    }
    let (status, _) = server.json(
        "POST",
        "/v1/disks/imp/branches",
        Some(json!({ "new_disk": "imp-mid", "from_snapshot": "mid" })),
    );
    assert_eq!(status, 201);
    server.restart();
    let expect = [
        ("imp", "/readme.md", &b"changed on the disk"[..]),
        ("imp", "/data/deep/leaf.txt", b"leaf"),
        ("imp-b", "/readme.md", b"from before"),
        ("imp-b", "/gone.txt", b"removed on the disk"),
        ("imp-mid", "/readme.md", b"from before"),
        ("imp-mid", "/gone.txt", b"removed on the disk"),
    ];
    for (disk, path, body) in expect {
        assert_eq!(read_file(&server, disk, path).1, body, "{disk}{path}");
    }
    for disk in ["imp", "imp-b", "imp-mid"] {
        assert_eq!(read_file(&server, disk, "/data/big.bin").1, big, "{disk}");
    }
    assert_eq!(read_file(&server, "imp", "/gone.txt").0, 404);
    assert_eq!(import_status(&server, "imp")["state"], "complete");
}

fn create_import(server: &Harness, disk: &str, bucket: &Bucket) -> serde_json::Value {
    let (status, body) = server.json(
        "PUT",
        &format!("/v1/disks/{disk}?mode=511"),
        Some(json!({ "import": bucket.plain() })),
    );
    assert_eq!(status, 201, "{body}");

    body
}

fn import_status(server: &Harness, disk: &str) -> serde_json::Value {
    server.json("GET", &format!("/v1/disks/{disk}"), None).1["import"].clone()
}

/// Sends the bucket's credentials again, which also lets a copier held by `hold-import` go.
fn release_import(server: &Harness, disk: &str, bucket: &Bucket) {
    let update = bucket
        .credentials_update()
        .unwrap_or_else(|| json!({ "store": bucket.url() }));
    let (status, body) = server.json(
        "PUT",
        &format!("/v1/disks/{disk}/credentials"),
        Some(update),
    );
    assert_eq!(status, 204, "{body}");
}
