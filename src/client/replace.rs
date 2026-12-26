//! `file-system file-version` and `file-system replace`: an edit through a mount that never loses
//! another writer's. An editor asks for the version of a file, reads it, writes the new content
//! beside it, and has that renamed over the file only while the file still has the version. The
//! server checks that in the commit, so it holds against other mounts, the API and deletes too.
//!
//! The commands reach the mount by `ioctl` on the files themselves, so whoever may use the files
//! may use them, from any user, container or mount namespace that sees the mount. `REPLACE_IF`
//! arms the new file: its next `rename` is the conditional one. That rename is an ordinary one to
//! the kernel, which checks its permissions and holds back writes to both files meanwhile.

use crate::proto::Ino;
use anyhow::{Context, bail};
use std::fs::{File, Metadata};
use std::io;
use std::os::fd::AsRawFd;
use std::os::unix::fs::MetadataExt;
use std::path::Path;

/// Answers a file's version: `VERSION_BYTES` of text, NUL padded.
pub const GET_VERSION: u32 = request(READ, 1);
/// Takes the version the file in the way must have when this file is renamed next.
pub const REPLACE_IF: u32 = request(WRITE, 2);
/// How often a file that another writer replaced while it was opened is opened again.
const OPEN_TRIES: usize = 50;
const READ: u32 = 2;
const USAGE: &str = "usage: file-system file-version <file>\n\
                     or: file-system replace --if-version <version> <new file> <file>";
const VERSION_BYTES: usize = 64;
const WRITE: u32 = 1;

/// Why `file-system replace` changed nothing: the file no longer has the version, or is gone. The
/// command then exits with `Changed::EXIT_CODE`.
#[derive(Debug)]
pub struct Changed {
    file: String,
}

impl Changed {
    pub const EXIT_CODE: u8 = 3;
}

impl std::fmt::Display for Changed {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{} changed since that version: nothing was replaced",
            self.file
        )
    }
}

impl std::error::Error for Changed {}

/// Runs `file-system file-version` or `file-system replace` with the arguments after it.
pub fn main(command: &str, args: &[String]) -> anyhow::Result<()> {
    match (command, args) {
        ("file-version", [file]) => {
            println!("{}", version(Path::new(file))?);
            Ok(())
        }
        ("replace", [flag, version, new, file]) if flag == "--if-version" => {
            replace(version, Path::new(new), Path::new(file))
        }
        _ => bail!("{USAGE}"),
    }
}

/// A version as the ioctls carry it.
pub fn encode(ino: Ino, ctime_ns: i64) -> [u8; VERSION_BYTES] {
    let mut bytes = [0u8; VERSION_BYTES];
    let text = format!("{ino}-{ctime_ns}");
    bytes[..text.len()].copy_from_slice(text.as_bytes());

    bytes
}

/// The inode and ctime a version names. It is the version the file API answers and takes.
pub fn decode(bytes: &[u8]) -> Option<(Ino, i64)> {
    let text = std::str::from_utf8(bytes).ok()?.trim_end_matches('\0');
    let (ino, ctime_ns) = text.split_once('-')?;

    Some((ino.parse().ok()?, ctime_ns.parse().ok()?))
}

/// The version of `file`, with what this host wrote to it shipped. What is read after this is
/// that version or a later one.
fn version(file: &Path) -> anyhow::Result<String> {
    let mut tries = 0;
    loop {
        let opened = File::open(file).with_context(|| format!("opening {}", file.display()))?;
        let mut bytes = [0u8; VERSION_BYTES];
        let asked = opened
            .sync_all()
            .and_then(|()| ioctl(&opened, GET_VERSION, &mut bytes));
        match asked {
            Ok(()) => {
                let (ino, ctime_ns) = decode(&bytes).context("the mount gave no version")?;
                return Ok(format!("{ino}-{ctime_ns}"));
            }
            Err(error) if error.raw_os_error() == Some(libc::ESTALE) && tries < OPEN_TRIES => {
                tries += 1;
            }
            Err(error) => return Err(asked_of(error, file)),
        }
    }
}

/// Renames `new` over `file` while `file` still has `version`. A `file` that is a symlink stands
/// for what it points at. `new` stays when nothing was replaced.
fn replace(version: &str, new: &Path, file: &Path) -> anyhow::Result<()> {
    let (ino, ctime_ns) = decode(version.as_bytes()).context("that is no version")?;
    let changed = || Changed {
        file: file.display().to_string(),
    };
    let found = std::fs::canonicalize(file).and_then(|at| Ok((std::fs::metadata(&at)?, at)));
    let (in_way, target) = match found {
        Ok(found) => found,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Err(changed().into()),
        Err(error) => return Err(error).context(format!("finding {}", file.display())),
    };
    let opened = File::open(new).with_context(|| format!("opening {}", new.display()))?;
    opened
        .sync_all()
        .with_context(|| format!("writing {} to the disk", new.display()))?;
    // The kernel answers such a rename itself, and nobody looks at the version.
    let id = |file: &Metadata| (file.dev(), file.ino());
    if id(&opened.metadata()?) == id(&in_way) {
        bail!("{} and {} are the same file", new.display(), file.display());
    }
    ioctl(&opened, REPLACE_IF, &mut encode(ino, ctime_ns)).map_err(|error| asked_of(error, new))?;
    match std::fs::rename(new, &target) {
        Ok(()) => Ok(()),
        Err(error) if error.raw_os_error() == Some(libc::ECANCELED) => Err(changed().into()),
        Err(error) => Err(refused(error, file)),
    }
}

/// An error of an ioctl on `file`, said so that it names the likely reason.
fn asked_of(error: io::Error, file: &Path) -> anyhow::Error {
    let what = match error.raw_os_error() {
        Some(libc::ENOTTY | libc::ENOSYS) => {
            "it is not on a file-system mount, or on one of an older version"
        }
        _ => return refused(error, file),
    };

    anyhow::Error::from(error).context(format!("{}: {what}", file.display()))
}

/// What the mount refused on `file`, with what to do when another mount is the reason.
fn refused(error: io::Error, file: &Path) -> anyhow::Error {
    let what = match error.raw_os_error() {
        Some(libc::EAGAIN) => "another mount is still sending what it wrote: try again",
        Some(libc::ETIMEDOUT) => {
            "another mount of the disk does not answer, and may hold changes: try again"
        }
        _ => "the mount refused",
    };

    anyhow::Error::from(error).context(format!("{}: {what}", file.display()))
}

fn ioctl(file: &File, command: u32, bytes: &mut [u8; VERSION_BYTES]) -> io::Result<()> {
    match unsafe { libc::ioctl(file.as_raw_fd(), command as _, bytes.as_mut_ptr()) } {
        0 => Ok(()),
        _ => Err(io::Error::last_os_error()),
    }
}

/// An ioctl number as Linux makes them (`_IOR`, `_IOW`), of type `Y`, over a version.
const fn request(direction: u32, number: u32) -> u32 {
    direction << 30 | (VERSION_BYTES as u32) << 16 | (b'Y' as u32) << 8 | number
}
