//! Commands to a running mount: `file-system status`, `delegations`, `update-token`, `invalidate`,
//! `speed-test` and `prefetch`. A mount answers on a Unix socket only its own user can reach, one JSON
//! line in and one out, found from the mountpoint's path.

use crate::client::fs::write_back;
use crate::client::record::{beside, private_dir, set_aside};
use crate::client::shared::Shared;
use anyhow::{Context, bail};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::fs::File;
use std::io::{BufRead, BufReader, Read, Write};
use std::os::fd::AsRawFd;
use std::os::unix::fs::PermissionsExt;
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
/// The socket's name in the folder of a mount that `file-system session` started.
pub const SOCKET: &str = "sock";
const SPEED_TEST_ROUNDS: usize = 20;
const USAGE: &str = "usage: file-system status|delegations|invalidate|speed-test <mountpoint>\n\
                     or: file-system update-token <mountpoint> < token\n\
                     or: file-system prefetch <mountpoint> [<path on the disk>]";

/// What a mount says about itself next to what `Shared::status` reports.
pub struct Mounted {
    /// The folder the mount covers, opened before. Only for a mount of `file-system session`.
    pub bare: Option<File>,
    pub client_id: String,
    pub disk: String,
    pub mountpoint: PathBuf,
    pub server: String,
    /// The folder of `file-system session`, which then holds the socket.
    pub state_dir: Option<PathBuf>,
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
    let waits = match command {
        "prefetch" => None,
        "status" => Some(STATUS_TIMEOUT),
        _ => Some(ANSWER_TIMEOUT),
    };
    let ask = Ask {
        command: command.to_string(),
        path: on_disk,
        token: token,
    };
    let session = beside(mountpoint).ok().map(|(_, folder)| folder);
    let answer = match session.filter(|folder| folder.join(SOCKET).exists()) {
        Some(folder) => dial(&File::open(folder)?, &ask, waits),
        None => send(UnixStream::connect(socket_path(mountpoint)?)?, &ask, waits),
    };
    let answer = answer
        .with_context(|| format!("no file-system mount answers for {}", mountpoint.display()))?;
    println!("{}", serde_json::to_string_pretty(&answer)?);
    if let Some(error) = answer.get("error").and_then(serde_json::Value::as_str) {
        bail!("{error}");
    }

    Ok(())
}

/// Asks the mount whose session folder is `folder` and waits `wait` at most, also for one that is
/// stopped. An answer with `error` is an answer.
pub fn ask(folder: &Path, command: &str, wait: Duration) -> anyhow::Result<serde_json::Value> {
    let folder = File::open(folder)?;
    let ask = Ask {
        command: command.to_string(),
        path: None,
        token: None,
    };
    let (answered, answer) = std::sync::mpsc::channel();
    // On a thread: a connect to a stopped mount blocks once its queue is full.
    std::thread::spawn(move || answered.send(dial(&folder, &ask, Some(wait))));

    answer
        .recv_timeout(wait)
        .context("the mount gave no answer")?
}

fn dial(folder: &File, ask: &Ask, wait: Option<Duration>) -> anyhow::Result<serde_json::Value> {
    send(UnixStream::connect(in_folder(folder))?, ask, wait)
}

fn send(
    mut stream: UnixStream,
    ask: &Ask,
    wait: Option<Duration>,
) -> anyhow::Result<serde_json::Value> {
    stream.set_read_timeout(wait)?;
    stream.write_all(format!("{}\n", serde_json::to_string(ask)?).as_bytes())?;
    let mut line = String::new();
    let read = BufReader::new(stream).read_line(&mut line);
    read.context("the mount gave no answer")?;

    serde_json::from_str(&line).context("the mount gave no answer")
}

/// The socket in `folder` by a path that is short however deep the folder is: a socket's path
/// has at most 107 bytes.
fn in_folder(folder: &File) -> PathBuf {
    PathBuf::from(format!("/proc/self/fd/{}/{SOCKET}", folder.as_raw_fd()))
}

/// Opens the control socket of the mount and answers each command on a thread of
/// its own until the mount ends, so a long prefetch keeps no status waiting. Returns the socket's path, None when it could not be made safely:
/// the mount then works without commands and says why.
pub fn serve(shared: Arc<Shared>, mounted: Mounted) -> Option<PathBuf> {
    let open = || {
        let folder = mounted.state_dir.as_ref().map(File::open).transpose()?;
        let path = match &mounted.state_dir {
            Some(folder) => folder.join(SOCKET),
            None => socket_path(&mounted.mountpoint)?,
        };
        let bound = folder.as_ref().map_or(path.clone(), in_folder);
        let _ = std::fs::remove_file(&path);
        let listener =
            UnixListener::bind(bound).with_context(|| format!("binding {}", path.display()))?;
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o600))?;

        anyhow::Ok((path, listener))
    };
    let opened = open();
    let (path, listener) = match opened {
        Ok(opened) => opened,
        Err(error) => {
            eprintln!(
                "file-system: warning: no control socket, mount commands will not work: {error:#}"
            );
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
        // A mount that lost its place has nothing to save, and asking its kernel may hang.
        ("flush", _) if shared.lost() => Ok(serde_json::json!({ "saved": false, "lost": true })),
        // Everything written before this is on the server when it answers `saved`.
        ("flush", _) => {
            let written = write_back(&mounted.mountpoint)
                .map_err(|code| std::io::Error::from_raw_os_error(code).into());
            let saved = written.and_then(|()| shared.ship(true));
            shared.note_sent();
            match shared.lost() {
                true => Ok(serde_json::json!({ "saved": false, "lost": true })),
                false => saved.map(|()| serde_json::json!({ "saved": true })),
            }
        }
        // What lies under the mount goes beside it: only this process still reaches it.
        ("uncover", _) => mounted
            .bare
            .as_ref()
            .zip(mounted.state_dir.as_ref())
            .context("not a mount of file-system session")
            .and_then(|(bare, folder)| set_aside(bare, &mounted.mountpoint, folder))
            .map(|()| serde_json::json!({ "uncovered": true })),
        // Ends the mount, users or not, and only while it holds nothing the server lacks.
        ("quit", _) if shared.lost() => quit(stream, shared),
        ("quit", _) => {
            let _ = write_back(&mounted.mountpoint);
            shared
                .finish(|| still_asking(stream))
                .map(|_nothing_changes| quit(stream, shared))
        }
        (command, _) => Err(anyhow::anyhow!("unknown command {command}")),
    };

    done.unwrap_or_else(
        |error| serde_json::json!({ "error": format!("{error:#}"), "refused": shared.refused() }),
    )
}

/// Answers that the mount ends, and ends it.
fn quit(mut stream: &UnixStream, shared: &Shared) -> ! {
    shared.leave();
    let _ = stream.write_all(b"{\"quit\":true}\n");
    std::process::exit(0);
}

/// False once the asker hung up: it gave up waiting, and may use the mount again.
fn still_asking(stream: &UnixStream) -> bool {
    let mut byte = 0u8;
    let flags = libc::MSG_PEEK | libc::MSG_DONTWAIT;
    let read = unsafe { libc::recv(stream.as_raw_fd(), (&raw mut byte).cast(), 1, flags) };

    read != 0
}

/// Where a mount without a session listens: a socket named after the mountpoint's absolute path
/// in a directory of this user's that nobody else may enter.
fn socket_path(mountpoint: &Path) -> anyhow::Result<PathBuf> {
    let (absolute, _) = beside(mountpoint)?;
    let uid = unsafe { libc::geteuid() };
    let dir = match std::env::var_os("XDG_RUNTIME_DIR") {
        Some(runtime) => PathBuf::from(runtime).join("file-system"),
        None => std::env::temp_dir().join(format!("file-system-{uid}")),
    };
    private_dir(&dir, true)?;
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
