//! One `file-system mount` against the real `file-system serve`: what a lone writer leaves on the
//! server, over TLS with a private certificate, and through a proxy that keeps cutting the
//! connection. Needs /dev/fuse, fusermount3, curl and openssl.
//! Set FILE_SYSTEM_TEST_REPO to a git repository to also clone it while the connection is cut.

mod support;

use file_system::proto::{Audience, Claims, mint_token, unix_now, unix_now_ms};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::fs::{self, File, OpenOptions};
use std::io::{ErrorKind, Read, Write};
use std::net::{Shutdown, TcpListener, TcpStream};
use std::os::unix::fs::{MetadataExt, PermissionsExt, symlink};
use std::path::Path;
use std::process::Command;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;
use support::{Mount, Server, digest, manifest};

/// Forwards TCP to the server and can cut every open connection.
struct Proxy {
    address: String,
    streams: Arc<Mutex<Vec<TcpStream>>>,
}

impl Proxy {
    fn start(upstream: String) -> Proxy {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let address = listener.local_addr().unwrap().to_string();
        let streams = Arc::new(Mutex::new(Vec::new()));
        let shared = Arc::clone(&streams);
        std::thread::spawn(move || {
            for client in listener.incoming().flatten() {
                let Ok(server) = TcpStream::connect(&upstream) else {
                    continue;
                };
                let _ = (client.set_nodelay(true), server.set_nodelay(true));
                for (from, to) in [(&client, &server), (&server, &client)] {
                    let (Ok(mut from), Ok(mut to)) = (from.try_clone(), to.try_clone()) else {
                        continue;
                    };
                    std::thread::spawn(move || {
                        let _ = std::io::copy(&mut from, &mut to);
                        let _ = (from.shutdown(Shutdown::Both), to.shutdown(Shutdown::Both));
                    });
                }
                shared.lock().unwrap().extend([client, server]);
            }
        });

        Proxy {
            address: address,
            streams: streams,
        }
    }

    fn cut(&self) {
        for stream in self.streams.lock().unwrap().drain(..) {
            let _ = stream.shutdown(Shutdown::Both);
        }
    }
}

/// How long the server keeps a connection open after its token expired.
const TOKEN_GRACE_SECS: u64 = 5;

/// Replaces the token file the way a refresher should: a new file renamed over the old one.
fn put_token(path: &Path, token: &str) {
    let next = path.with_extension("next");
    fs::write(&next, token).unwrap();
    fs::rename(next, path).unwrap();
}

/// The reconnect count from the line a mount prints when it unmounts.
fn reconnects(printed: &str) -> u64 {
    printed
        .rsplit_once(", ")
        .and_then(|(_, tail)| tail.split_whitespace().next())
        .and_then(|count| count.parse().ok())
        .unwrap_or(0)
}

/// Writes a file and fsyncs it, which under the whole lease returns once the server has it.
fn write_synced(path: &Path, body: &[u8]) {
    let mut file = File::create(path).unwrap();
    file.write_all(body).unwrap();
    file.sync_all().unwrap();
}

#[test]
fn cut_connections_lose_nothing_and_apply_nothing_twice() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let proxy = Arc::new(Proxy::start(server.mounts.clone()));
    let mount = Mount::start(&proxy.address, &server.token(), &[]).unwrap();
    let root = mount.path();
    let done = Arc::new(AtomicBool::new(false));
    let cuts_made = Arc::new(AtomicU64::new(0));
    let (cutter_proxy, cutter_done) = (Arc::clone(&proxy), Arc::clone(&done));
    let cutter_cuts = Arc::clone(&cuts_made);
    let cutter = std::thread::spawn(move || {
        let mut cuts = 0;
        while !cutter_done.load(Ordering::Relaxed) {
            std::thread::sleep(Duration::from_millis(70 + 37 * (cuts % 5)));
            cutter_proxy.cut();
            cuts += 1;
            cutter_cuts.store(cuts, Ordering::Relaxed);
        }

        cuts
    });

    if let Ok(repo) = std::env::var("FILE_SYSTEM_TEST_REPO") {
        let cloned = Command::new("git")
            .args(["clone", "-q", "--no-hardlinks", &repo])
            .arg(root.join("repo"))
            .status();
        assert!(cloned.unwrap().success());
    }
    fs::create_dir(root.join("loop")).unwrap();
    let mut round = 0;
    while round < 200 || cuts_made.load(Ordering::Relaxed) < 12 {
        round += 1;
        let mut file = File::create(root.join(format!("loop/file-{round}"))).unwrap();
        file.write_all(format!("round {round} ").repeat(1 + round % 300).as_bytes())
            .unwrap();
        file.sync_all().unwrap();
        if round % 3 == 0 {
            fs::rename(
                root.join(format!("loop/file-{round}")),
                root.join("loop/latest"),
            )
            .unwrap();
        }
        if round % 7 == 0 {
            fs::remove_file(root.join("loop/latest")).unwrap();
        }
    }
    done.store(true, Ordering::Relaxed);
    let cuts = cutter.join().unwrap();
    let expected = manifest(&root);
    let (clean, printed) = mount.stop();
    assert!(clean, "client failed: {printed}");
    let reconnects = reconnects(&printed);
    assert!(
        reconnects >= 5,
        "only {reconnects} reconnects in {cuts} cuts: {printed}"
    );

    let mut on_server = BTreeSet::new();
    server.files("", &mut on_server);
    let mut on_mount = BTreeSet::new();
    for line in expected.lines().filter(|line| line.starts_with("f ")) {
        let fields: Vec<&str> = line.splitn(7, ' ').collect();
        let path = fields[6].trim_start_matches('.').to_string();
        let body = server
            .api("GET", "/v1/disks/main/file", Some(&path))
            .unwrap_or_default();
        let hash: String = Sha256::digest(&body)
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect();
        assert_eq!(
            (body.len().to_string().as_str(), hash.as_str()),
            (fields[3], fields[5]),
            "{path} differs on the server"
        );
        on_mount.insert(path);
    }
    assert_eq!(
        on_server, on_mount,
        "the server holds other files than the mount showed"
    );
    let stats = printed.lines().last().unwrap_or_default();
    eprintln!(
        "{cuts} cuts, {} files identical through the file API; client: {stats}",
        on_mount.len()
    );
}

#[test]
fn expired_token_file_waits_for_a_fresh_one() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let proxy = Proxy::start(server.mounts.clone());
    let dir = tempfile::tempdir().unwrap();
    let token_file = dir.path().join("token");
    put_token(&token_file, &server.token());
    let mount = Mount::start_with_token_file(&proxy.address, &token_file, &[]).unwrap();
    let root = mount.path();
    write_synced(&root.join("before.txt"), b"before the token expired");

    let expired = server.token_until(unix_now() - 10);
    put_token(&token_file, &expired);
    proxy.cut();
    fs::write(
        root.join("waiting.txt"),
        "written while the token had expired",
    )
    .unwrap();
    std::thread::sleep(Duration::from_secs(3));
    assert_eq!(
        server.api("GET", "/v1/disks/main/file", Some("/waiting.txt")),
        None,
        "the mount reached the server with an expired token"
    );
    let fresh = server.token();
    put_token(&token_file, &fresh);
    File::open(root.join("waiting.txt"))
        .unwrap()
        .sync_all()
        .unwrap();
    assert_eq!(
        server.api("GET", "/v1/disks/main/file", Some("/waiting.txt")),
        Some(b"written while the token had expired".to_vec())
    );

    let (clean, printed) = mount.stop();
    assert!(clean, "client failed: {printed}");
    let line = printed
        .lines()
        .find(|line| line.contains("has expired"))
        .unwrap_or_else(|| panic!("no line says the token expired: {printed}"));
    assert!(
        !printed.contains(&expired) && !printed.contains(&fresh),
        "a token was logged: {printed}"
    );
    eprintln!("{line}");
}

/// FUSE refuses a directory the user may not write to, after the mount said `Hello`.
#[test]
fn failed_mount_frees_the_lease() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let dir = tempfile::tempdir().unwrap();
    let mountpoint = dir.path().join("locked");
    fs::create_dir(&mountpoint).unwrap();
    fs::set_permissions(&mountpoint, fs::Permissions::from_mode(0o555)).unwrap();
    let failed = Command::new(env!("CARGO_BIN_EXE_file-system"))
        .args(["mount", "--server", &server.mounts, "--cache-dir"])
        .arg(dir.path().join("cache"))
        .arg(&mountpoint)
        .env("FILE_SYSTEM_TOKEN", server.token())
        .output()
        .unwrap();
    let printed = String::from_utf8_lossy(&failed.stderr);
    assert!(!failed.status.success(), "the mount must fail: {printed}");
    let status = server.status();
    assert!(
        status["lease_holder"].is_null() && status["writers"] == 0,
        "a failed mount still holds the disk: {status}\n{printed}"
    );
    assert_eq!(
        fs::read_dir(dir.path().join("cache")).unwrap().count(),
        0,
        "a failed mount left its cache behind"
    );
    eprintln!("failed mount: {}; disk status: {status}", printed.trim());
}

/// A mount on a FILE_SYSTEM_TOKEN that expires: the server closes the connection, the mount says
/// why, and what is written afterwards fails at fsync and never reaches the server.
#[test]
fn fixed_token_mount_stops_at_expiry() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let exp = unix_now() + 3;
    let token = server.token_until(exp);
    let mount = Mount::start(&server.mounts, &token, &[]).unwrap();
    let root = mount.path();
    write_synced(&root.join("before.txt"), b"before the token expired");

    while unix_now() < exp + TOKEN_GRACE_SECS + 1 {
        std::thread::sleep(Duration::from_millis(200));
    }
    let mut file = File::create(root.join("after.txt")).unwrap();
    file.write_all(b"after the token expired").unwrap();
    let synced = file.sync_all().map_err(|error| error.raw_os_error());
    assert_eq!(synced, Err(Some(libc::EIO)));
    drop(file);
    assert_eq!(
        server.api("GET", "/v1/disks/main/file", Some("/before.txt")),
        Some(b"before the token expired".to_vec())
    );
    assert_eq!(
        server.api("GET", "/v1/disks/main/file", Some("/after.txt")),
        None
    );

    let (clean, printed) = mount.stop();
    assert!(!clean, "the mount lost a file and must say so: {printed}");
    for said in [
        "the server closed the connection: the mount token expired",
        "FILE_SYSTEM_TOKEN has expired",
        "NOT SHIPPED",
    ] {
        assert!(printed.contains(said), "no line says {said:?}: {printed}");
    }
    assert!(!printed.contains(&token), "the token was logged: {printed}");
    eprintln!("{printed}");
}

/// Refused before the server is contacted, so no lease is taken: nothing connects here.
#[test]
fn mountpoint_must_be_a_directory() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    listener.set_nonblocking(true).unwrap();
    let address = listener.local_addr().unwrap().to_string();
    let token = mint_token(
        b"not-the-server-secret",
        &Claims {
            aud: Audience::Mount,
            disk: "main".to_string(),
            exp: unix_now() + 600,
            iat_ms: unix_now_ms(),
            write: true,
            sub: None,
            root: None,
            once: false,
            anywhere: false,
        },
    );
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("a-file"), "not a directory").unwrap();
    for mountpoint in [
        dir.path().join("missing"),
        dir.path().join("a-file"),
        dir.path().join("a-file/under"),
    ] {
        let failed = Command::new(env!("CARGO_BIN_EXE_file-system"))
            .args(["mount", "--server", &address, "--cache-dir"])
            .arg(dir.path().join("cache"))
            .arg(&mountpoint)
            .env("FILE_SYSTEM_TOKEN", &token)
            .output()
            .unwrap();
        let printed = String::from_utf8_lossy(&failed.stderr);
        assert!(!failed.status.success(), "the mount must fail: {printed}");
        assert!(
            printed.contains("must be an existing directory"),
            "unexpected refusal: {printed}"
        );
        assert!(
            matches!(listener.accept(), Err(error) if error.kind() == ErrorKind::WouldBlock),
            "the mount on {} reached the server",
            mountpoint.display()
        );
        eprintln!("refused: {}", printed.trim());
    }
    assert_eq!(
        fs::read_to_string(dir.path().join("a-file")).unwrap(),
        "not a directory"
    );
    assert!(!dir.path().join("cache").exists());
}

/// A token file refreshed before its token expires: the mount moves to the new token and every
/// operation succeeds, past the time the server would have closed the old connection.
#[test]
fn refreshed_token_file_works_across_expiry() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let dir = tempfile::tempdir().unwrap();
    let token_file = dir.path().join("token");
    let exp = unix_now() + 3;
    let first = server.token_until(exp);
    put_token(&token_file, &first);
    let mount = Mount::start_with_token_file(&server.mounts, &token_file, &[]).unwrap();
    let root = mount.path();
    std::thread::sleep(Duration::from_secs(1));
    let second = server.token();
    put_token(&token_file, &second);

    let mut failed = Vec::new();
    let mut last = String::new();
    let mut count = 0;
    while unix_now() <= exp + TOKEN_GRACE_SECS + 2 {
        last = format!("/file-{count}.txt");
        let body = format!("written {count}");
        let path = root.join(last.trim_start_matches('/'));
        let done = File::create(&path)
            .and_then(|mut file| file.write_all(body.as_bytes()).and(file.sync_all()))
            .and_then(|()| fs::read_to_string(&path));
        if done.as_deref().ok() != Some(body.as_str()) {
            failed.push(format!("{last}: {done:?}"));
        }
        count += 1;
        std::thread::sleep(Duration::from_millis(100));
    }
    assert!(failed.is_empty(), "failed operations: {failed:?}");
    assert_eq!(
        server.api("GET", "/v1/disks/main/file", Some(&last)),
        Some(format!("written {}", count - 1).into_bytes())
    );

    let (clean, printed) = mount.stop();
    assert!(clean, "client failed: {printed}");
    assert!(!printed.contains("expired"), "{printed}");
    assert_eq!(
        printed.matches("reconnecting with the new one").count(),
        1,
        "{printed}"
    );
    assert!(
        !printed.contains(&first) && !printed.contains(&second),
        "a token was logged: {printed}"
    );
    eprintln!("{count} files written and read back across expiry; {printed}");
}

#[test]
fn tls_mount_needs_the_private_ca() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(true);
    let ca = server.cert.clone().unwrap();
    let with_ca = ["--tls", "--ca", ca.to_str().unwrap()];
    let mount = Mount::start(&server.mounts, &server.token(), &with_ca).unwrap();
    let mut file = File::create(mount.path().join("secret.txt")).unwrap();
    file.write_all(b"sent over TLS").unwrap();
    file.sync_all().unwrap();
    drop(file);
    let (clean, printed) = mount.stop();
    assert!(clean, "client failed: {printed}");
    assert_eq!(
        server
            .api("GET", "/v1/disks/main/file", Some("/secret.txt"))
            .unwrap(),
        b"sent over TLS"
    );

    let again = Mount::start(&server.mounts, &server.token(), &with_ca).unwrap();
    let mut read_back = String::new();
    File::open(again.path().join("secret.txt"))
        .unwrap()
        .read_to_string(&mut read_back)
        .unwrap();
    assert_eq!(read_back, "sent over TLS");
    assert!(again.stop().0);

    let dir = tempfile::tempdir().unwrap();
    fs::create_dir(dir.path().join("mnt")).unwrap();
    let refused = Command::new(env!("CARGO_BIN_EXE_file-system"))
        .args(["mount", "--tls", "--server", &server.mounts, "--cache-dir"])
        .arg(dir.path().join("cache"))
        .arg(dir.path().join("mnt"))
        .env("FILE_SYSTEM_TOKEN", server.token())
        // The roots that are built in, whatever this machine trusts.
        .env("SSL_CERT_FILE", "/dev/null")
        .env_remove("SSL_CERT_DIR")
        .output()
        .unwrap();
    let printed = String::from_utf8_lossy(&refused.stderr);
    assert!(
        !refused.status.success(),
        "a mount without --ca must be refused"
    );
    assert!(
        printed.contains("UnknownIssuer"),
        "unexpected refusal: {printed}"
    );
    eprintln!("without --ca: {}", printed.trim());
}

#[test]
fn token_file_is_renewed_without_a_remount() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let proxy = Proxy::start(server.mounts.clone());
    let dir = tempfile::tempdir().unwrap();
    let token_file = dir.path().join("token");
    let first = server.token_until(unix_now() + 3);
    put_token(&token_file, &first);
    let mount = Mount::start_with_token_file(&proxy.address, &token_file, &[]).unwrap();
    let root = mount.path();
    write_synced(&root.join("first.txt"), b"with the first token");

    let second = server.token();
    put_token(&token_file, &second);
    std::thread::sleep(Duration::from_secs(4));
    write_synced(&root.join("second.txt"), b"after the first token expired");
    proxy.cut();
    write_synced(&root.join("cut.txt"), b"after a reconnect");
    for (path, body) in [
        ("/first.txt", "with the first token"),
        ("/second.txt", "after the first token expired"),
        ("/cut.txt", "after a reconnect"),
    ] {
        assert_eq!(
            server.api("GET", "/v1/disks/main/file", Some(path)),
            Some(body.as_bytes().to_vec()),
            "{path}"
        );
    }

    let (clean, printed) = mount.stop();
    assert!(clean, "client failed: {printed}");
    assert_eq!(
        printed.matches("reconnecting with the new one").count(),
        1,
        "{printed}"
    );
    assert!(reconnects(&printed) >= 2, "{printed}");
    assert!(
        !printed.contains(&first) && !printed.contains(&second),
        "a token was logged: {printed}"
    );
    eprintln!("{printed}");
}

#[test]
fn whole_lease_changes_reach_the_server_and_a_new_mount() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let mount = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let root = mount.path();
    fs::create_dir_all(root.join("a/b")).unwrap();
    fs::write(root.join("a/plain"), vec![7u8; 100_000]).unwrap();
    fs::hard_link(root.join("a/plain"), root.join("a/b/hard")).unwrap();
    symlink("../plain", root.join("a/b/soft")).unwrap();
    fs::write(root.join("a/old"), "old").unwrap();
    fs::write(root.join("a/new"), "new").unwrap();
    fs::rename(root.join("a/new"), root.join("a/old")).unwrap();
    fs::write(root.join("a/temp"), "never shipped").unwrap();
    fs::remove_file(root.join("a/temp")).unwrap();
    fs::set_permissions(root.join("a/plain"), fs::Permissions::from_mode(0o600)).unwrap();
    fs::create_dir(root.join("gone")).unwrap();
    fs::remove_dir(root.join("gone")).unwrap();

    let mut open = OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(true)
        .open(root.join("held"))
        .unwrap();
    open.write_all(b"still here").unwrap();
    fs::remove_file(root.join("held")).unwrap();
    let mut held = String::new();
    File::open(format!(
        "/proc/self/fd/{}",
        std::os::fd::AsRawFd::as_raw_fd(&open)
    ))
    .unwrap()
    .read_to_string(&mut held)
    .unwrap();
    assert_eq!(held, "still here");
    drop(open);

    fs::write(root.join("cut"), vec![1u8; 10_000]).unwrap();
    File::open(root.join("cut")).unwrap().sync_all().unwrap();
    let cut = OpenOptions::new()
        .write(true)
        .open(root.join("cut"))
        .unwrap();
    cut.set_len(100).unwrap();
    cut.set_len(5_000).unwrap();
    drop(cut);
    let mut append = OpenOptions::new()
        .append(true)
        .open(root.join("cut"))
        .unwrap();
    append.write_all(b"tail").unwrap();
    drop(append);
    let bytes = fs::read(root.join("cut")).unwrap();
    assert_eq!(bytes.len(), 5_004);
    assert!(
        bytes[..100].iter().all(|byte| *byte == 1)
            && bytes[100..5_000].iter().all(|byte| *byte == 0)
    );

    let expected = manifest(&root);
    assert!(
        expected.contains(" 2 100000 "),
        "hard link count missing in {expected}"
    );
    let seen = digest(&root);
    let (clean, printed) = mount.stop();
    assert!(clean, "client failed: {printed}");
    assert!(
        printed.contains("lease=whole") && printed.contains("writeback_cache"),
        "{printed}"
    );
    let mut on_server = BTreeMap::new();
    server.digest("", &mut on_server);
    let on_server: BTreeMap<String, (u64, String)> = on_server
        .into_iter()
        .map(|(path, (_, size, hash))| (path, (size, hash)))
        .collect();
    assert_eq!(on_server, seen);

    let idle = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let (clean, printed) = idle.stop();
    assert!(
        clean && printed.contains(" 0 bytes fetched"),
        "mounting must not fetch data: {printed}"
    );
    let again = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    assert_eq!(manifest(&again.path()), expected);
    fs::write(again.path().join("a/b/later"), "added on the second mount").unwrap();
    assert!(again.stop().0);
    assert_eq!(
        server.api("GET", "/v1/disks/main/file", Some("/a/b/later")),
        Some(b"added on the second mount".to_vec())
    );
}

/// A mount never honours set-uid bits or device files from the disk: the kernel mounts it
/// `nosuid` and `nodev`.
#[test]
fn mounts_are_nosuid_and_nodev() {
    let server = Server::start(false);
    let Some(mount) = Mount::start(&server.mounts, &server.token(), &[]) else {
        return;
    };
    let path = mount.path();
    let mounts = std::fs::read_to_string("/proc/mounts").unwrap();
    let line = mounts
        .lines()
        .find(|line| line.split_whitespace().nth(1) == Some(path.to_str().unwrap()))
        .unwrap_or_else(|| panic!("{} is not in /proc/mounts", path.display()));
    let options: Vec<&str> = line.split_whitespace().nth(3).unwrap().split(',').collect();
    assert!(
        options.contains(&"nosuid") && options.contains(&"nodev"),
        "{line}"
    );
    mount.stop();
}

/// `df` on a mount shows what the whole disk holds and its limits, not what the mount loaded.
#[test]
fn statfs_shows_the_disks_totals_and_limits() {
    let server = Server::start(false);
    let Some(mount) = Mount::start(&server.mounts, &server.token(), &[]) else {
        return;
    };
    let root = mount.path();
    fs::create_dir(root.join("dir")).unwrap();
    for name in ["a", "b", "dir/c"] {
        write_synced(&root.join(name), &vec![1u8; 1 << 20]);
    }
    let statfs = || {
        let path = std::ffi::CString::new(root.to_str().unwrap()).unwrap();
        let mut stat: libc::statvfs = unsafe { std::mem::zeroed() };
        assert_eq!(unsafe { libc::statvfs(path.as_ptr(), &mut stat) }, 0);

        (
            stat.f_blocks - stat.f_bfree,
            stat.f_files - stat.f_ffree,
            stat.f_blocks,
            stat.f_files,
        )
    };
    let (used_blocks, used_inodes, _, _) = statfs();
    assert_eq!((used_blocks, used_inodes), (768, 5));

    let limits = r#"{"limits": {"bytes": 10485760, "inodes": 100}}"#;
    let set = Command::new("curl")
        .args(["-sf", "-X", "PUT", "-H", "Content-Type: application/json"])
        .arg("-H")
        .arg(format!("Authorization: Bearer {}", support::ADMIN_SECRET))
        .args(["--data-binary", limits])
        .arg(format!("http://{}/v1/disks/main", server.admin))
        .stdout(std::process::Stdio::null())
        .status()
        .unwrap();
    assert!(set.success());
    assert_eq!(statfs(), (768, 5, 2560, 100));
    mount.stop();
}

/// Runs `file-system` with `args` and `stdin`: whether it exited 0, and what it printed on stdout.
fn file_system(args: &[&str], stdin: &str) -> (bool, String) {
    let mut child = Command::new(env!("CARGO_BIN_EXE_file-system"))
        .args(args)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(stdin.as_bytes())
        .unwrap();
    let output = child.wait_with_output().unwrap();

    (
        output.status.success(),
        String::from_utf8_lossy(&output.stdout).into_owned(),
    )
}

/// What `file-system <command> <mountpoint>` answers, as JSON.
fn ask(command: &str, mountpoint: &Path) -> serde_json::Value {
    let (ok, printed) = file_system(&[command, mountpoint.to_str().unwrap()], "");
    assert!(ok, "file-system {command} failed: {printed}");

    serde_json::from_str(&printed).unwrap()
}

/// A token of another session in the token file is not used: the mount keeps its own over a
/// reconnect, with its lease and what it had not shipped, says why in `file-system status` and its
/// log, and refuses it from `update-token` too. A new token of its own session is used.
#[test]
fn a_token_of_another_session_is_not_used() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let proxy = Proxy::start(server.mounts.clone());
    let dir = tempfile::tempdir().unwrap();
    let token_file = dir.path().join("token");
    put_token(&token_file, &server.token_for("box-1", unix_now() + 300));
    let mount = Mount::start_with_token_file(&proxy.address, &token_file, &[]).unwrap();
    let root = mount.path();
    write_synced(&root.join("first.txt"), b"first");
    let theirs = server.token_for("box-2", unix_now() + 600);
    put_token(&token_file, &theirs);
    for round in 0..3 {
        fs::write(root.join(format!("kept-{round}.txt")), b"kept back").unwrap();
        proxy.cut();
        write_synced(&root.join(format!("cut-{round}.txt")), b"after a cut");
    }
    let status = ask("status", &root);
    assert_eq!(
        (&status["lost"], &status["read_only"], &status["lease"]),
        (&false.into(), &false.into(), &"whole".into()),
        "{status}"
    );
    let refused = status["token_refused"].as_str().unwrap();
    assert!(
        refused.contains("box-2") && refused.contains("box-1"),
        "{refused}"
    );
    let (ok, answer) = file_system(&["update-token", root.to_str().unwrap()], &theirs);
    assert!(!ok && answer.contains("box-2"), "{answer}");

    put_token(&token_file, &server.token_for("box-1", unix_now() + 900));
    proxy.cut();
    write_synced(&root.join("last.txt"), b"last");
    assert_eq!(
        ask("status", &root)["token_refused"],
        serde_json::Value::Null
    );
    for file in ["/kept-0.txt", "/kept-2.txt", "/cut-2.txt", "/last.txt"] {
        assert!(server.read(file).is_some(), "{file} was lost");
    }
    let (clean, printed) = mount.stop();
    assert!(clean, "{printed}");
    assert_eq!(
        printed.matches("a new mount token is not used").count(),
        1,
        "{printed}"
    );
    assert!(!printed.contains(&theirs), "a token was logged");
}

/// The version comes first, for whoever reads it, then the commit that the build was told.
#[test]
fn version_prints_crate_version() {
    let commit = option_env!("FILE_SYSTEM_COMMIT").map_or("unknown", |commit| &commit[..9]);
    let expected = format!("file-system {} ({commit})\n", env!("CARGO_PKG_VERSION"));
    for flag in ["--version", "version"] {
        assert_eq!(file_system(&[flag], ""), (true, expected.clone()));
    }
}

/// `file-system status` shows the lease and, once an operator released it while the mount held
/// changes back, that the mount lost them and is read-only and why. The other commands answer.
/// A connection cut after that joins again read-only: the server counts it as no writer.
#[test]
fn status_shows_lost_lease_and_read_only() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let proxy = Proxy::start(server.mounts.clone());
    let mount = Mount::start(&proxy.address, &server.token(), &[]).unwrap();
    let root = mount.path();
    write_synced(&root.join("kept.txt"), b"shipped");
    let status = ask("status", &root);
    assert_eq!(
        (
            &status["lease"],
            &status["read_only"],
            &status["lost"],
            &status["disk"]
        ),
        (
            &"whole".into(),
            &false.into(),
            &false.into(),
            &"main".into()
        ),
        "{status}"
    );
    assert_eq!(status["version"], env!("CARGO_PKG_VERSION"));
    assert_eq!(ask("speed-test", &root)["round_trips"], 20);
    assert_eq!(
        ask("delegations", &root)["delegations"],
        serde_json::json!([])
    );
    assert!(ask("invalidate", &root)["invalidated"].as_u64().unwrap() >= 2);
    assert_eq!(fs::read(root.join("kept.txt")).unwrap(), b"shipped");
    assert!(!file_system(&["status", "/nowhere/mounted"], "").0);

    let clients: serde_json::Value =
        serde_json::from_slice(&server.api("GET", "/v1/disks/main/clients", None).unwrap())
            .unwrap();
    let client = clients["clients"][0]["client"]
        .as_str()
        .unwrap()
        .to_string();
    let mut round = 0;
    loop {
        round += 1;
        let stuck = format!("stuck-{round}.txt");
        fs::write(root.join(&stuck), "never shipped").unwrap();
        mount.signal(libc::SIGSTOP);
        std::thread::sleep(Duration::from_millis(300));
        if server.read(&format!("/{stuck}")).is_none() {
            break;
        }
        assert!(round < 5, "the change was shipped every time");
        mount.signal(libc::SIGCONT);
    }
    let release = serde_json::json!({ "client": client });
    assert!(
        server
            .post_json("/v1/disks/main/leases/release", &release)
            .is_some()
    );
    mount.signal(libc::SIGCONT);
    let status = ask("status", &root);
    assert_eq!(status["lost"], true, "the first answer: {status}");
    assert_eq!(status["checked"], true);
    assert_eq!(status["read_only"], true);
    assert_eq!(status["lease"], "read-only");
    let reason = status["read_only_reason"].as_str().unwrap();
    assert!(reason.contains("lease was lost"), "{reason}");
    proxy.cut();
    assert_eq!(ask("speed-test", &root)["round_trips"], 20);
    assert!(ask("status", &root)["reconnects"].as_u64().unwrap() >= 1);
    let leases: serde_json::Value =
        serde_json::from_slice(&server.api("GET", "/v1/disks/main/leases", None).unwrap()).unwrap();
    assert_eq!(
        (&leases["whole"], &leases["writers"]),
        (&serde_json::Value::Null, &serde_json::json!([])),
        "{leases}"
    );
    drop(server);
    std::thread::sleep(Duration::from_secs(1));
    let asked = std::time::Instant::now();
    let status = ask("status", &root);
    assert_eq!(status["lost"], true, "{status}");
    assert!(
        asked.elapsed() < Duration::from_secs(1),
        "status of a lost mount took {:?} without a server",
        asked.elapsed()
    );
    assert!(!mount.stop().0);
}

/// `file-system status` answers within about a second while the server does not, and says so.
#[test]
fn status_answers_while_the_server_does_not() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let mount = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let root = mount.path();
    write_synced(&root.join("kept.txt"), b"shipped");
    assert_eq!(ask("status", &root)["checked"], true);
    drop(server);
    fs::write(root.join("waits.txt"), "nobody takes it").unwrap();
    std::thread::sleep(Duration::from_secs(2));
    let asked = std::time::Instant::now();
    let status = ask("status", &root);
    assert!(
        asked.elapsed() < Duration::from_secs(3),
        "{:?}",
        asked.elapsed()
    );
    assert_eq!(
        (&status["checked"], &status["lost"], &status["lease"]),
        (&false.into(), &false.into(), &"whole".into()),
        "{status}"
    );
    assert!(!mount.stop().0);
}

/// `file-system update-token` with a read-only token ships what the mount kept back, gives up its
/// lease and turns the mount read-only; reads keep working.
#[test]
fn update_token_to_read_only_turns_mount_read_only() {
    if !Path::new("/dev/fuse").exists() {
        return;
    }
    let server = Server::start(false);
    let mount = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let root = mount.path();
    fs::write(root.join("before.txt"), "written before the switch").unwrap();
    let (ok, printed) = file_system(
        &["update-token", root.to_str().unwrap()],
        &server.read_token(),
    );
    assert!(ok, "{printed}");
    let answer: serde_json::Value = serde_json::from_str(&printed).unwrap();
    assert_eq!(answer["read_only"], true);
    assert_eq!(
        server.read("/before.txt"),
        Some(b"written before the switch".to_vec())
    );
    let status = ask("status", &root);
    assert_eq!(status["read_only"], true);
    assert_eq!(status["read_only_reason"], "the token is read-only");
    assert_eq!(
        fs::write(root.join("after.txt"), "x").unwrap_err().kind(),
        ErrorKind::ReadOnlyFilesystem
    );
    assert_eq!(
        fs::read_to_string(root.join("before.txt")).unwrap(),
        "written before the switch"
    );
    let leases: serde_json::Value =
        serde_json::from_slice(&server.api("GET", "/v1/disks/main/leases", None).unwrap()).unwrap();
    assert_eq!(leases["writers"], serde_json::json!([]));
    let wrong = file_system(&["update-token", root.to_str().unwrap()], "not a token");
    assert!(
        !wrong.0 && wrong.1.contains("no file-system token"),
        "{wrong:?}"
    );
    server.put("/later.txt", b"the reader keeps following");
    let deadline = std::time::Instant::now() + Duration::from_secs(10);
    while fs::read(root.join("later.txt")).ok().as_deref()
        != Some(b"the reader keeps following".as_slice())
    {
        assert!(
            std::time::Instant::now() < deadline,
            "the mount stopped following"
        );
        std::thread::sleep(Duration::from_millis(50));
    }
    assert!(mount.stop().0);
}

/// Bytes the files under `dir` take on disk.
fn disk_usage(dir: &Path) -> u64 {
    let mut used = 0;
    for entry in fs::read_dir(dir).into_iter().flatten().flatten() {
        let meta = entry.metadata().unwrap();
        used += match meta.is_dir() {
            true => disk_usage(&entry.path()),
            false => std::os::unix::fs::MetadataExt::blocks(&meta) * 512,
        };
    }

    used
}

/// Reading 512 MiB through a mount with a 64 MiB cache keeps the cache under 64 MiB, and every
/// byte reads back right.
#[test]
fn cache_stays_under_its_cap() {
    let server = Server::start(false);
    let cap = 64u64 << 20;
    let body = |index: u8| -> Vec<u8> {
        (0..32u32 << 20)
            .map(|at| (at % 251) as u8 ^ index)
            .collect()
    };
    for index in 0..16u8 {
        assert!(server.put(&format!("/big-{index}"), &body(index)));
    }
    let cap_flag = cap.to_string();
    let Some(mount) = Mount::start(
        &server.mounts,
        &server.token(),
        &["--max-cache-bytes", &cap_flag],
    ) else {
        return;
    };
    let cache = mount.path().parent().unwrap().join("cache");
    let mut largest = 0;
    for index in 0..16u8 {
        let read = fs::read(mount.path().join(format!("big-{index}"))).unwrap();
        assert!(read == body(index), "big-{index} read back wrong");
        largest = largest.max(disk_usage(&cache));
    }
    assert!(largest <= cap + (1 << 20), "the cache took {largest} bytes");
    assert!(largest >= cap / 2, "the cache took only {largest} bytes");
    mount.stop();
}

/// While a mount sends a large file, reads of other files push its cache over the cap: the bytes
/// on their way to the server stay in the cache until they are there.
#[test]
fn cache_cap_keeps_what_is_not_sent_yet() {
    let server = Server::start(false);
    let cold = vec![7u8; 4 << 20];
    for index in 0..40 {
        assert!(server.put(&format!("/cold-{index}"), &cold));
    }
    let args = ["--no-writeback-cache", "--max-cache-bytes", "4194304"];
    let Some(mount) = Mount::start(&server.mounts, &server.token(), &args) else {
        return;
    };
    let body: Vec<u8> = (0..160u32 << 20).map(|at| (at % 251) as u8 | 1).collect();
    std::thread::scope(|scope| {
        let root = mount.path();
        scope.spawn(move || {
            for index in 0..40 {
                assert!(
                    fs::read(root.join(format!("cold-{index}"))).unwrap() == vec![7u8; 4 << 20]
                );
            }
        });
        let mut file = fs::File::create(mount.path().join("large")).unwrap();
        std::io::Write::write_all(&mut file, &body).unwrap();
        file.sync_all().unwrap();
    });
    let sent = server.read("/large").unwrap();
    let wrong = sent.iter().zip(&body).filter(|(a, b)| a != b).count();
    assert_eq!((sent.len(), wrong), (body.len(), 0));
    mount.stop();
}

/// `file-system prefetch` brings a directory into the cache: its files then read with the server
/// down.
#[test]
fn prefetch_then_server_down_still_serves() {
    let server = Server::start(false);
    let files = [
        ("/data/a", vec![1u8; 3 << 20]),
        ("/data/sub/b", vec![2u8; 9 << 20]),
        ("/other", vec![3u8; 10]),
    ];
    for (path, body) in &files {
        assert!(server.put(path, body));
    }
    let Some(mount) = Mount::start(&server.mounts, &server.token(), &[]) else {
        return;
    };
    let mountpoint = mount.path();
    let (done, printed) = file_system(&["prefetch", mountpoint.to_str().unwrap(), "/data"], "");
    assert!(done, "{printed}");
    let answer: serde_json::Value = serde_json::from_str(&printed).unwrap();
    assert_eq!(
        (answer["files"].as_u64(), answer["bytes"].as_u64()),
        (Some(2), Some(12 << 20))
    );
    drop(server);
    assert_eq!(fs::read(mountpoint.join("data/a")).unwrap(), files[0].1);
    assert_eq!(fs::read(mountpoint.join("data/sub/b")).unwrap(), files[1].1);
    mount.kill();
}

/// A name over 255 bytes is ENAMETOOLONG for every call, lookups included; 255 bytes work.
#[test]
fn names_over_255_bytes_are_too_long() {
    let server = Server::start(false);
    let Some(mount) = Mount::start(&server.mounts, &server.token(), &[]) else {
        return;
    };
    let root = mount.path();
    let longest = root.join("n".repeat(255));
    fs::write(&longest, "fits").unwrap();
    assert_eq!(fs::read(&longest).unwrap(), b"fits");
    let over = root.join("n".repeat(256));
    let code = |result: std::io::Result<()>| result.unwrap_err().raw_os_error();
    assert_eq!(
        code(fs::metadata(&over).map(|_| ())),
        Some(libc::ENAMETOOLONG)
    );
    assert_eq!(code(fs::write(&over, "x")), Some(libc::ENAMETOOLONG));
    assert_eq!(code(fs::create_dir(&over)), Some(libc::ENAMETOOLONG));
    assert_eq!(code(fs::remove_file(&over)), Some(libc::ENAMETOOLONG));
    assert_eq!(code(fs::rename(&longest, &over)), Some(libc::ENAMETOOLONG));
    mount.stop();
}

/// atime follows relatime: the first read after a change moves it, without a new ctime, and
/// 200 reads ship in a commit or two, never one per read. utimensat sets it, and a new mount
/// sees what was shipped.
#[test]
fn reads_move_atime_as_relatime_in_a_batch() {
    use std::fs::FileTimes;
    use std::os::unix::fs::MetadataExt;
    use std::time::UNIX_EPOCH;
    let server = Server::start(false);
    for index in 0..50 {
        assert!(server.put(&format!("/r/{index}"), b"read me"));
    }
    let Some(mount) = Mount::start(&server.mounts, &server.token(), &[]) else {
        return;
    };
    let root = mount.path().join("r");
    let stat = |root: &Path, index: usize| fs::metadata(root.join(index.to_string())).unwrap();
    let before = stat(&root, 1);
    assert!(before.accessed().unwrap() <= before.modified().unwrap());
    let head = || server.status()["head_seq"].as_u64().unwrap();
    let start = head();
    for _ in 0..4 {
        for index in 0..50 {
            fs::read(root.join(index.to_string())).unwrap();
        }
    }
    std::thread::sleep(Duration::from_millis(2500));
    let commits = head() - start;
    assert!(
        (1..=2).contains(&commits),
        "{commits} commits for 200 reads"
    );
    let read = stat(&root, 1);
    assert!(read.accessed().unwrap() > before.accessed().unwrap());
    assert_eq!(
        (read.ctime(), read.ctime_nsec()),
        (before.ctime(), before.ctime_nsec())
    );

    let past = UNIX_EPOCH + Duration::from_secs(981_173_106);
    let file = File::create(mount.path().join("mine")).unwrap();
    file.set_times(FileTimes::new().set_accessed(past)).unwrap();
    drop(file);
    assert_eq!(
        fs::metadata(mount.path().join("mine"))
            .unwrap()
            .accessed()
            .unwrap(),
        past
    );
    assert!(mount.stop().0);
    let Some(mount) = Mount::start(&server.mounts, &server.token(), &[]) else {
        return;
    };
    let mine = fs::metadata(mount.path().join("mine")).unwrap();
    assert_eq!(mine.accessed().unwrap(), past);
    let root = mount.path().join("r");
    assert_eq!(stat(&root, 1).accessed().unwrap(), read.accessed().unwrap());
    mount.stop();
}

/// `--connections 3`: file data comes over the extra connections, which only read and are no
/// mounts of their own; what the mount writes still ships over its own connection.
#[test]
fn extra_connections_only_read() {
    let server = Server::start(false);
    let body: Vec<u8> = (0..(24u32 << 20)).map(|at| (at % 251) as u8).collect();
    assert!(server.put("/big", &body));
    let Some(mount) = Mount::start(&server.mounts, &server.token(), &["--connections", "3"]) else {
        return;
    };
    assert!(fs::read(mount.path().join("big")).unwrap() == body);
    fs::write(mount.path().join("small"), b"shipped").unwrap();
    File::open(mount.path().join("small"))
        .unwrap()
        .sync_all()
        .unwrap();
    assert_eq!(server.read("/small").as_deref(), Some(&b"shipped"[..]));
    let clients = server.api("GET", "/v1/disks/main/clients", None).unwrap();
    let clients: serde_json::Value = serde_json::from_slice(&clients).unwrap();
    assert_eq!(
        clients["clients"].as_array().map(Vec::len),
        Some(1),
        "{clients}"
    );
    assert!(mount.stop().0);
}

/// A mount with a token confined to `/jail` sees that directory as its root and nothing
/// else: `..` at its root leaves the mount, and what it makes lands under `/jail`.
#[test]
fn subdir_mount_sees_only_subtree() {
    let server = Server::start(false);
    assert!(server.put("/outside/secret", b"secret"));
    assert!(server.put("/jail/in", b"inside"));
    let Some(mount) = Mount::start(&server.mounts, &server.token_at("/jail"), &[]) else {
        return;
    };
    let root = mount.path();
    let mut names: Vec<String> = fs::read_dir(&root)
        .unwrap()
        .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    names.sort();
    assert_eq!(names, ["in"]);
    assert_eq!(fs::read(root.join("in")).unwrap(), b"inside");
    assert!(fs::metadata(root.join("outside")).is_err());
    let above = fs::canonicalize(root.join("..")).unwrap();
    assert_eq!(
        above,
        fs::canonicalize(mount.path().parent().unwrap()).unwrap()
    );
    fs::create_dir(root.join("made")).unwrap();
    fs::write(root.join("made/new"), b"new").unwrap();
    fs::rename(root.join("in"), root.join("made/in")).unwrap();
    File::open(root.join("made")).unwrap().sync_all().unwrap();
    assert_eq!(server.read("/jail/made/new").as_deref(), Some(&b"new"[..]));
    assert_eq!(
        server.read("/jail/made/in").as_deref(),
        Some(&b"inside"[..])
    );
    assert_eq!(
        server.read("/outside/secret").as_deref(),
        Some(&b"secret"[..])
    );
    assert!(mount.stop().0);
}

/// An immutable disk turns a live mount read-only once it shipped what it wrote: new writes
/// fail with EROFS and the files stay readable.
#[test]
fn immutable_disk_turns_mounts_read_only() {
    let server = Server::start(false);
    let Some(mount) = Mount::start(&server.mounts, &server.token(), &[]) else {
        return;
    };
    fs::write(mount.path().join("kept.txt"), "kept").unwrap();
    let immutable = serde_json::json!({ "immutable": true });
    assert!(
        server
            .send_json("PATCH", "/v1/disks/main", &immutable)
            .is_some()
    );
    assert_eq!(server.read("/kept.txt").as_deref(), Some(&b"kept"[..]));
    let started = std::time::Instant::now();
    loop {
        match fs::write(mount.path().join("late.txt"), "late") {
            Err(error) if error.raw_os_error() == Some(libc::EROFS) => break,
            _ => assert!(started.elapsed().as_secs() < 10, "the mount still writes"),
        }
        std::thread::sleep(Duration::from_millis(100));
    }
    assert_eq!(fs::read(mount.path().join("kept.txt")).unwrap(), b"kept");
    assert_eq!(server.read("/late.txt"), None);
    mount.stop();
}

/// A file made in a setgid directory takes the directory's group, and a directory made there
/// the setgid bit too, as on a local filesystem.
#[test]
fn setgid_directory_passes_its_group() {
    let server = Server::start(false);
    let Some(mount) = Mount::start(&server.mounts, &server.token(), &[]) else {
        return;
    };
    let primary = unsafe { libc::getgid() };
    let mut groups = vec![0 as libc::gid_t; 64];
    let count = unsafe { libc::getgroups(groups.len() as i32, groups.as_mut_ptr()) };
    let Some(group) = groups[..count.max(0) as usize]
        .iter()
        .copied()
        .find(|group| *group != primary)
    else {
        eprintln!("skipped: the test user has no second group");
        return;
    };
    let shared = mount.path().join("shared");
    fs::create_dir(&shared).unwrap();
    std::os::unix::fs::chown(&shared, None, Some(group)).unwrap();
    fs::set_permissions(&shared, fs::Permissions::from_mode(0o2775)).unwrap();
    fs::write(shared.join("file"), "x").unwrap();
    fs::create_dir(shared.join("sub")).unwrap();
    let file = fs::metadata(shared.join("file")).unwrap();
    let sub = fs::metadata(shared.join("sub")).unwrap();
    assert_eq!((file.gid(), sub.gid()), (group, group));
    assert_eq!(sub.mode() & 0o2000, 0o2000);
    assert_eq!(file.mode() & 0o2000, 0);
    let plain = mount.path().join("plain");
    fs::write(&plain, "y").unwrap();
    assert_eq!(fs::metadata(&plain).unwrap().gid(), primary);
    assert!(mount.stop().0);
}

/// fallocate without flags grows a file with zeros, and with FALLOC_FL_KEEP_SIZE leaves its size.
#[test]
fn fallocate_extends_and_keep_size_does_not() {
    let server = Server::start(false);
    let Some(mount) = Mount::start(&server.mounts, &server.token(), &[]) else {
        return;
    };
    let path = mount.path().join("grown");
    fs::write(&path, "abc").unwrap();
    let file = OpenOptions::new().write(true).open(&path).unwrap();
    let fd = std::os::fd::AsRawFd::as_raw_fd(&file);
    assert_eq!(unsafe { libc::fallocate(fd, 0, 0, 4096) }, 0);
    assert_eq!(file.metadata().unwrap().len(), 4096);
    let keep = libc::FALLOC_FL_KEEP_SIZE;
    assert_eq!(unsafe { libc::fallocate(fd, keep, 0, 1 << 20) }, 0);
    assert_eq!(file.metadata().unwrap().len(), 4096);
    let punch = libc::FALLOC_FL_PUNCH_HOLE | libc::FALLOC_FL_KEEP_SIZE;
    assert_eq!(unsafe { libc::fallocate(fd, punch, 0, 1) }, -1);
    file.sync_all().unwrap();
    drop(file);
    let mut want = b"abc".to_vec();
    want.resize(4096, 0);
    assert_eq!(fs::read(&path).unwrap(), want);
    assert_eq!(server.read("/grown"), Some(want));
    assert!(mount.stop().0);
}

/// A FIFO passes bytes between two processes on the mount and a Unix socket binds and
/// answers; both stay after a remount. Device nodes are refused on this nodev mount.
#[test]
fn mkfifo_and_unix_socket_bind_work() {
    use std::os::unix::fs::FileTypeExt;
    use std::os::unix::net::{UnixListener, UnixStream};
    let server = Server::start(false);
    let Some(mount) = Mount::start(&server.mounts, &server.token(), &[]) else {
        return;
    };
    let fifo = mount.path().join("pipe");
    let made = Command::new("mkfifo").arg(&fifo).status().unwrap();
    assert!(made.success());
    let reader = {
        let fifo = fifo.clone();
        std::thread::spawn(move || fs::read(fifo).unwrap())
    };
    fs::write(&fifo, "through the pipe").unwrap();
    assert_eq!(reader.join().unwrap(), b"through the pipe");

    let socket = mount.path().join("sock");
    let listener = UnixListener::bind(&socket).unwrap();
    let answer = std::thread::spawn(move || {
        let (mut stream, _) = listener.accept().unwrap();
        stream.write_all(b"hello").unwrap();
    });
    let mut read = String::new();
    UnixStream::connect(&socket)
        .unwrap()
        .read_to_string(&mut read)
        .unwrap();
    answer.join().unwrap();
    assert_eq!(read, "hello");

    let device = std::ffi::CString::new(mount.path().join("null").to_str().unwrap()).unwrap();
    let mode = libc::S_IFCHR | 0o666;
    assert_eq!(
        unsafe { libc::mknod(device.as_ptr(), mode, libc::makedev(1, 3)) },
        -1
    );
    assert!(mount.stop().0);
    let again = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    let kinds = |name: &str| {
        fs::symlink_metadata(again.path().join(name))
            .unwrap()
            .file_type()
    };
    assert!(kinds("pipe").is_fifo() && kinds("sock").is_socket());
    assert!(again.stop().0);
}

/// renameat2 with RENAME_EXCHANGE swaps a file and a directory in two directories atomically,
/// and the server and a second mount see the swap.
#[test]
fn rename_exchange_swaps_two_entries() {
    let server = Server::start(false);
    let Some(mount) = Mount::start(&server.mounts, &server.token(), &[]) else {
        return;
    };
    let root = mount.path();
    fs::create_dir_all(root.join("a")).unwrap();
    fs::create_dir_all(root.join("b/dir")).unwrap();
    fs::write(root.join("a/file"), "file").unwrap();
    fs::write(root.join("b/dir/inner"), "inner").unwrap();
    let path = |rel: &str| std::ffi::CString::new(root.join(rel).to_str().unwrap()).unwrap();
    let exchange = |from: &str, to: &str, flags: u32| unsafe {
        libc::renameat2(
            libc::AT_FDCWD,
            path(from).as_ptr(),
            libc::AT_FDCWD,
            path(to).as_ptr(),
            flags,
        )
    };
    assert_eq!(exchange("a/file", "b/dir", libc::RENAME_EXCHANGE), 0);
    assert_eq!(fs::read(root.join("b/dir")).unwrap(), b"file");
    assert_eq!(fs::read(root.join("a/file/inner")).unwrap(), b"inner");
    assert_eq!(fs::metadata(root.join("a")).unwrap().nlink(), 3);
    assert_eq!(fs::metadata(root.join("b")).unwrap().nlink(), 2);
    assert_eq!(exchange("a/file", "b/missing", libc::RENAME_EXCHANGE), -1);
    let both = libc::RENAME_EXCHANGE | libc::RENAME_NOREPLACE;
    assert_eq!(exchange("a/file", "b/dir", both), -1);
    File::open(&root).unwrap().sync_all().unwrap();
    assert_eq!(server.read("/b/dir").as_deref(), Some(&b"file"[..]));
    assert_eq!(server.read("/a/file/inner").as_deref(), Some(&b"inner"[..]));
    let second = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    assert_eq!(manifest(&root), manifest(&second.path()));
    assert_eq!(exchange("b/dir", "a/file", libc::RENAME_EXCHANGE), 0);
    let started = std::time::Instant::now();
    while fs::read(second.path().join("a/file")).ok().as_deref() != Some(&b"file"[..]) {
        assert!(
            started.elapsed().as_secs() < 5,
            "the second mount did not see the swap"
        );
        std::thread::sleep(Duration::from_millis(20));
    }
    assert!(second.stop().0 && mount.stop().0);
}

/// An O_DIRECT read that runs past the end of a file answers only the bytes before it.
#[test]
fn o_direct_read_stops_at_eof() {
    use std::os::unix::fs::{FileExt, OpenOptionsExt};
    let server = Server::start(false);
    let Some(mount) = Mount::start(&server.mounts, &server.token(), &[]) else {
        return;
    };
    let path = mount.path().join("direct");
    let body: Vec<u8> = (0..6000u32).map(|index| (index % 251) as u8).collect();
    fs::write(&path, &body).unwrap();
    let file = OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_DIRECT)
        .open(&path)
        .unwrap();
    let layout = std::alloc::Layout::from_size_align(8192, 4096).unwrap();
    let buffer = unsafe { std::slice::from_raw_parts_mut(std::alloc::alloc_zeroed(layout), 8192) };
    assert_eq!(file.read_at(buffer, 4096).unwrap(), 6000 - 4096);
    assert_eq!(&buffer[..6000 - 4096], &body[4096..]);
    assert_eq!(file.read_at(buffer, 8192).unwrap(), 0);
    assert_eq!(file.read_at(buffer, 0).unwrap(), 6000);
    assert_eq!(&buffer[..6000], &body[..]);
    unsafe { std::alloc::dealloc(buffer.as_mut_ptr(), layout) };
    drop(file);
    assert!(mount.stop().0);
}

/// The value of extended attribute `name` of `path`, None when it has none.
fn get_xattr(path: &Path, name: &str) -> Option<Vec<u8>> {
    let path = std::ffi::CString::new(path.to_str().unwrap()).unwrap();
    let name = std::ffi::CString::new(name).unwrap();
    let mut value = vec![0u8; 4096];
    let size = unsafe {
        libc::getxattr(
            path.as_ptr(),
            name.as_ptr(),
            value.as_mut_ptr().cast(),
            value.len(),
        )
    };
    value.truncate(usize::try_from(size).ok()?);

    Some(value)
}

/// Sets extended attribute `name` of `path`; the errno on failure.
fn set_xattr(path: &Path, name: &str, value: &[u8], flags: i32) -> Result<(), i32> {
    let path = std::ffi::CString::new(path.to_str().unwrap()).unwrap();
    let name = std::ffi::CString::new(name).unwrap();
    let done = unsafe {
        libc::setxattr(
            path.as_ptr(),
            name.as_ptr(),
            value.as_ptr().cast(),
            value.len(),
            flags,
        )
    };
    match done {
        0 => Ok(()),
        _ => Err(std::io::Error::last_os_error().raw_os_error().unwrap_or(0)),
    }
}

/// With `--xattrs`, user attributes of a file and a directory reach a second mount, survive a
/// remount, and are listed and removed; `trusted.*` is refused to a non-root user. Without the
/// flag a mount answers ENOTSUP and costs nothing on writes.
#[test]
fn xattrs_survive_remount_and_reach_a_second_mount() {
    let server = Server::start(false);
    let Some(mount) = Mount::start(&server.mounts, &server.token(), &["--xattrs"]) else {
        return;
    };
    let root = mount.path();
    fs::write(root.join("f"), "x").unwrap();
    fs::create_dir(root.join("d")).unwrap();
    set_xattr(&root.join("f"), "user.kind", b"report", 0).unwrap();
    set_xattr(&root.join("d"), "user.owner", b"team", 0).unwrap();
    assert_eq!(
        set_xattr(&root.join("f"), "user.kind", b"again", libc::XATTR_CREATE),
        Err(libc::EEXIST)
    );
    assert_eq!(
        set_xattr(&root.join("f"), "user.none", b"v", libc::XATTR_REPLACE),
        Err(libc::ENODATA)
    );
    if unsafe { libc::getuid() } != 0 {
        assert_eq!(
            set_xattr(&root.join("f"), "trusted.x", b"v", 0),
            Err(libc::EPERM)
        );
    }
    let second = Mount::start(&server.mounts, &server.token(), &["--xattrs"]).unwrap();
    assert_eq!(
        get_xattr(&second.path().join("f"), "user.kind").as_deref(),
        Some(&b"report"[..])
    );
    assert_eq!(
        get_xattr(&second.path().join("d"), "user.owner").as_deref(),
        Some(&b"team"[..])
    );
    set_xattr(&second.path().join("f"), "user.kind", b"draft", 0).unwrap();
    let started = std::time::Instant::now();
    while get_xattr(&root.join("f"), "user.kind").as_deref() != Some(&b"draft"[..]) {
        assert!(
            started.elapsed().as_secs() < 5,
            "the first mount did not see the change"
        );
        std::thread::sleep(Duration::from_millis(20));
    }
    let path = std::ffi::CString::new(root.join("d").to_str().unwrap()).unwrap();
    let name = std::ffi::CString::new("user.owner").unwrap();
    assert_eq!(
        unsafe { libc::removexattr(path.as_ptr(), name.as_ptr()) },
        0
    );
    assert!(second.stop().0 && mount.stop().0);

    let again = Mount::start(&server.mounts, &server.token(), &["--xattrs"]).unwrap();
    assert_eq!(
        get_xattr(&again.path().join("f"), "user.kind").as_deref(),
        Some(&b"draft"[..])
    );
    assert_eq!(get_xattr(&again.path().join("d"), "user.owner"), None);
    assert!(again.stop().0);
    let plain = Mount::start(&server.mounts, &server.token(), &[]).unwrap();
    assert_eq!(
        set_xattr(&plain.path().join("f"), "user.kind", b"v", 0),
        Err(libc::EOPNOTSUPP)
    );
    assert!(plain.stop().0);
}

/// `setfacl` and `getfacl` round trip on a mount with `--xattrs`: an access ACL that names a
/// user, and a default ACL a new file and directory inherit.
#[test]
fn posix_acls_round_trip_and_inherit() {
    let server = Server::start(false);
    let Some(mount) = Mount::start(&server.mounts, &server.token(), &["--xattrs"]) else {
        return;
    };
    let root = mount.path();
    let shared = root.join("shared");
    fs::create_dir(&shared).unwrap();
    fs::write(root.join("file"), "x").unwrap();
    let acl = |args: &[&str], path: &Path| {
        let output = Command::new(args[0])
            .args(&args[1..])
            .arg(path)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{args:?}: {}",
            String::from_utf8_lossy(&output.stderr)
        );

        String::from_utf8(output.stdout).unwrap()
    };
    acl(&["setfacl", "-m", "u:65534:r--"], &root.join("file"));
    acl(&["setfacl", "-d", "-m", "u:65534:rwx"], &shared);
    let shown = acl(&["getfacl", "-cn"], &root.join("file"));
    assert!(shown.contains("user:65534:r--"), "{shown}");
    fs::write(shared.join("new"), "y").unwrap();
    fs::create_dir(shared.join("sub")).unwrap();
    let inherited = acl(&["getfacl", "-cn"], &shared.join("new"));
    assert!(inherited.contains("user:65534:rwx"), "{inherited}");
    let below = acl(&["getfacl", "-cn"], &shared.join("sub"));
    assert!(below.contains("default:user:65534:rwx"), "{below}");
    assert!(mount.stop().0);
    let again = Mount::start(&server.mounts, &server.token(), &["--xattrs"]).unwrap();
    let shown = acl(&["getfacl", "-cn"], &again.path().join("file"));
    assert!(shown.contains("user:65534:r--"), "{shown}");
    assert!(again.stop().0);
}
