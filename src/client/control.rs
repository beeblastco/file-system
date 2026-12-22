//! Commands to a running mount: `byeol status`, `delegations`, `update-token`, `invalidate`,
//! `speed-test` and `prefetch`. A mount answers on a Unix socket only its own user can reach, one JSON
//! line in and one out, found from the mountpoint's path.

use crate::client::shared::Shared;
use anyhow::{Context, bail};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::io::{BufRead, BufReader, Read, Write};
use std::os::unix::fs::{DirBuilderExt, MetadataExt, PermissionsExt};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Duration;

/// How long a command waits for the mount's answer: an invalidate may reload a large table.
/// A prefetch waits as long as it takes.
const ANSWER_TIMEOUT: Duration = Duration::from_secs(120);
/// A status waits for nothing that takes long: a mount that gives none is stuck.
const STATUS_TIMEOUT: Duration = Duration::from_secs(10);
/// The longest request line a mount reads: a token is far shorter.
const MAX_REQUEST_BYTES: u64 = 64 << 10;
const SPEED_TEST_ROUNDS: usize = 20;
const USAGE: &str = "usage: byeol status|delegations|invalidate|speed-test <mountpoint>\n\
                     or: byeol update-token <mountpoint> < token\n\
                     or: byeol prefetch <mountpoint> [<path on the disk>]";

/// What a mount says about itself next to what `Shared::status` reports.
pub struct Mounted {
    pub client_id: String,
    pub disk: String,
    pub server: String,
}

#[derive(Deserialize, Serialize)]
struct Ask {
    command: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    path: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    token: Option<String>,
}

/// Runs one command against the mount at the path in `args`, prints its answer as JSON and
/// fails when the mount says the command failed.
pub fn main(command: &str, args: &[String]) -> anyhow::Result<()> {
    let (mountpoint, on_disk) = match (command, args) {
        (_, [mountpoint]) => (mountpoint, None),
        ("prefetch", [mountpoint, on_disk]) => (mountpoint, Some(on_disk.clone())),
        _ => bail!("{USAGE}"),
    };
    let mountpoint = Path::new(mountpoint);
    let token = match command {
        "update-token" => {
            let mut token = String::new();
            std::io::stdin()
                .read_to_string(&mut token)
                .context("reading the token from stdin")?;
            sync_kernel(mountpoint);
            Some(token.trim().to_string())
        }
        _ => None,
    };
    let path = socket_path(mountpoint)?;
    let mut stream = UnixStream::connect(&path)
        .with_context(|| format!("no byeol mount answers for {}", mountpoint.display()))?;
    let waits = match command {
        "prefetch" => None,
        "status" => Some(STATUS_TIMEOUT),
        _ => Some(ANSWER_TIMEOUT),
    };
    stream.set_read_timeout(waits)?;
    let ask = Ask {
        command: command.to_string(),
        path: on_disk,
        token: token,
    };
    stream.write_all(format!("{}\n", serde_json::to_string(&ask)?).as_bytes())?;
    let mut line = String::new();
    let read = BufReader::new(stream).read_line(&mut line);
    read.context("the mount gave no answer")?;
    let answer: serde_json::Value =
        serde_json::from_str(&line).context("the mount gave no answer")?;
    println!("{}", serde_json::to_string_pretty(&answer)?);
    if let Some(error) = answer.get("error").and_then(serde_json::Value::as_str) {
        bail!("{error}");
    }

    Ok(())
}

/// Opens the control socket of a mount at `mountpoint` and answers each command on a thread of
/// its own until the mount ends, so a long prefetch keeps no status waiting. Returns the socket's path, None when it could not be made safely:
/// the mount then works without commands and says why.
pub fn serve(mountpoint: &Path, shared: Arc<Shared>, mounted: Mounted) -> Option<PathBuf> {
    let opened = socket_path(mountpoint).and_then(|path| {
        let _ = std::fs::remove_file(&path);
        let listener =
            UnixListener::bind(&path).with_context(|| format!("binding {}", path.display()))?;
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o600))?;

        Ok((path, listener))
    });
    let (path, listener) = match opened {
        Ok(opened) => opened,
        Err(error) => {
            eprintln!("byeol: warning: no control socket, mount commands will not work: {error:#}");
            return None;
        }
    };
    std::thread::spawn(move || {
        let mounted = Arc::new(mounted);
        for stream in listener.incoming().flatten() {
            let (shared, mounted) = (Arc::clone(&shared), Arc::clone(&mounted));
            std::thread::spawn(move || {
                let answer = answer(&stream, &shared, &mounted);
                let _ = (&stream).write_all(format!("{answer}\n").as_bytes());
            });
        }
    });

    Some(path)
}

/// Reads one command and runs it.
fn answer(stream: &UnixStream, shared: &Shared, mounted: &Mounted) -> serde_json::Value {
    let mut line = String::new();
    let read = BufReader::new(stream.take(MAX_REQUEST_BYTES)).read_line(&mut line);
    let ask: Ask = match read.map(|_| serde_json::from_str(&line)) {
        Ok(Ok(ask)) => ask,
        _ => return serde_json::json!({ "error": "bad request" }),
    };
    let done = match (ask.command.as_str(), ask.token.clone()) {
        ("status", _) => {
            let mut status = shared.status();
            status["version"] = env!("CARGO_PKG_VERSION").into();
            status["disk"] = mounted.disk.clone().into();
            status["server"] = mounted.server.clone().into();
            status["client_id"] = mounted.client_id.clone().into();
            Ok(status)
        }
        ("delegations", _) => {
            let held = shared.delegated().into_iter();
            let held: Vec<serde_json::Value> = held
                .map(|(ino, path)| serde_json::json!({ "ino": ino, "path": path }))
                .collect();
            Ok(serde_json::json!({ "delegations": held }))
        }
        ("invalidate", _) => shared
            .invalidate()
            .map(|count| serde_json::json!({ "invalidated": count })),
        ("speed-test", _) => shared.speed_test(SPEED_TEST_ROUNDS).map(|mut times| {
            times.sort();
            let ms = |index: usize| times[index].as_secs_f64() * 1000.0;
            serde_json::json!({
                "round_trips": times.len(),
                "min_ms": ms(0),
                "p50_ms": ms(times.len() / 2),
                "max_ms": ms(times.len() - 1),
            })
        }),
        ("prefetch", _) => {
            let path = ask.path.as_deref().unwrap_or("/");
            shared.prefetch(path).map(|(files, bytes)| {
                serde_json::json!({ "prefetched": path, "files": files, "bytes": bytes })
            })
        }
        ("update-token", Some(token)) => shared
            .update_token(token)
            .map(|()| serde_json::json!({ "updated": true, "read_only": shared.read_only() })),
        (command, _) => Err(anyhow::anyhow!("unknown command {command}")),
    };

    done.unwrap_or_else(|error| serde_json::json!({ "error": format!("{error:#}") }))
}

/// Where the mount at `mountpoint` listens: a socket named after the mountpoint's absolute
/// path in a directory of this user's that nobody else may enter. The mountpoint itself is not
/// looked at, so a hung mount does not hang the command.
fn socket_path(mountpoint: &Path) -> anyhow::Result<PathBuf> {
    let name = mountpoint
        .file_name()
        .context("the mountpoint has no name")?;
    let parent = match mountpoint.parent() {
        Some(parent) if !parent.as_os_str().is_empty() => parent,
        _ => Path::new("."),
    };
    let absolute = std::fs::canonicalize(parent)
        .with_context(|| format!("finding {}", parent.display()))?
        .join(name);
    let uid = unsafe { libc::geteuid() };
    let dir = match std::env::var_os("XDG_RUNTIME_DIR") {
        Some(runtime) => PathBuf::from(runtime).join("byeol"),
        None => std::env::temp_dir().join(format!("byeol-{uid}")),
    };
    std::fs::DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(&dir)
        .with_context(|| format!("making {}", dir.display()))?;
    let meta = std::fs::symlink_metadata(&dir)?;
    if !meta.is_dir() || meta.uid() != uid || meta.mode() & 0o077 != 0 {
        bail!("{} is not a private directory of this user", dir.display());
    }
    let digest = Sha256::digest(absolute.as_os_str().as_encoded_bytes());
    let name: String = digest[..8]
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect();

    Ok(dir.join(format!("{name}.sock")))
}

/// Asks the kernel to hand the mount the file data it still holds, so an update-token to a
/// read-only token ships it first. Best effort.
fn sync_kernel(mountpoint: &Path) {
    if let Ok(root) = std::fs::File::open(mountpoint) {
        unsafe { libc::syncfs(std::os::fd::AsRawFd::as_raw_fd(&root)) };
    }
}
