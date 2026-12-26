//! The private folder `file-system session` keeps beside a mount point, `.<name>.file-system`, and
//! what a mount writes down there for whoever comes after it: whether it holds changes the server
//! has not confirmed (`mark`), and what it lost (`lost-<id>`), until someone has read that.

use anyhow::{Context, bail};
use std::ffi::OsString;
use std::fs::{DirBuilder, File, OpenOptions};
use std::io::{ErrorKind, Write};
use std::os::fd::AsRawFd;
use std::os::unix::fs::{DirBuilderExt, FileExt, MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Mutex, PoisonError};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

const MARK: &str = "mark";
const LOST: &str = "lost-";
const CLEAN: &[u8] = b"0";
const UNSENT: &[u8] = b"1";
/// How many files a notice names.
const NAMED: usize = 20;
/// A mark stays at least this long, so a busy mount writes it about once a second.
const MARK_AGE: Duration = Duration::from_secs(1);

/// A mount's own side of the folder.
pub struct Record {
    dir: PathBuf,
    mark: File,
    /// Since when the mark is set. Changed while the caller holds the mount's table.
    since: Mutex<Option<Instant>>,
    /// A loss could not be written down: the mark stays, so the next mount tells of one.
    untold: AtomicBool,
}

impl Record {
    /// For a mount that starts and so holds nothing yet.
    pub fn open(dir: &Path) -> anyhow::Result<Record> {
        let mark = private_file(&dir.join(MARK)).context("opening the mark")?;
        mark.write_all_at(CLEAN, 0)?;
        mark.sync_all()?;
        File::open(dir)?.sync_all()?;

        Ok(Record {
            dir: dir.to_path_buf(),
            mark: mark,
            since: Mutex::new(None),
            untold: AtomicBool::new(false),
        })
    }

    /// Sets the mark, on disk before it returns: call before a change is answered.
    pub fn hold(&self) {
        let mut since = self.since.lock().unwrap_or_else(PoisonError::into_inner);
        if since.is_some() {
            return;
        }
        *since = Some(Instant::now());
        let set = self.mark.write_all_at(UNSENT, 0);
        if let Err(error) = set.and_then(|()| self.mark.sync_data()) {
            eprintln!("file-system: could not note that changes are not sent yet: {error}");
        }
    }

    /// Clears the mark: the server has everything.
    pub fn settle(&self) {
        let mut since = self.since.lock().unwrap_or_else(PoisonError::into_inner);
        if since.is_none() || self.untold.load(Ordering::SeqCst) {
            return;
        }
        match self.mark.write_all_at(CLEAN, 0) {
            Ok(()) => *since = None,
            Err(error) => {
                eprintln!("file-system: could not note that all changes are sent: {error}")
            }
        }
    }

    /// True once the mark was set long enough ago to be cleared by the background loop.
    pub fn due(&self) -> bool {
        let since = self.since.lock().unwrap_or_else(PoisonError::into_inner);

        since.is_some_and(|since| since.elapsed() >= MARK_AGE)
    }

    pub fn lost(&self, what: &str) {
        if let Err(error) = add_loss(&self.dir, what) {
            eprintln!("file-system: could not note what was lost: {error:#}");
            self.untold.store(true, Ordering::SeqCst);
            self.hold();
        }
    }
}

/// Writes down a loss, on disk before it returns.
pub fn add_loss(dir: &Path, what: &str) -> anyhow::Result<()> {
    let now = SystemTime::now().duration_since(UNIX_EPOCH)?;
    // Microseconds: a JavaScript number holds them exactly.
    let mut id = now.as_micros() as u64;
    while dir.join(format!("{LOST}{id}")).exists() {
        id += 1;
    }
    let part = dir.join(format!("part-{id}-{}", std::process::id()));
    let mut file = private_file(&part)?;
    file.write_all(what.as_bytes())?;
    file.sync_all()?;
    std::fs::rename(&part, dir.join(format!("{LOST}{id}")))?;
    File::open(dir)?.sync_all()?;

    Ok(())
}

/// Clears the mark a dead mount left. Call once its loss is written down.
pub fn clear_mark(dir: &Path) -> anyhow::Result<()> {
    let mark = private_file(&dir.join(MARK))?;
    mark.write_all_at(CLEAN, 0)?;
    mark.sync_all()?;

    Ok(())
}

/// Forgets the losses up to `id`: someone has read them.
pub fn acknowledge(dir: &Path, id: u64) -> anyhow::Result<()> {
    for (loss, _) in losses(dir)? {
        if loss <= id {
            std::fs::remove_file(dir.join(format!("{LOST}{loss}")))?;
        }
    }

    Ok(())
}

/// The losses nobody has acknowledged, oldest first.
pub fn losses(dir: &Path) -> anyhow::Result<Vec<(u64, String)>> {
    let mut found = Vec::new();
    for entry in std::fs::read_dir(dir).with_context(|| format!("reading {}", dir.display()))? {
        let entry = entry?;
        let name = entry.file_name().to_string_lossy().into_owned();
        if let Some(id) = name.strip_prefix(LOST).and_then(|id| id.parse().ok()) {
            found.push((id, std::fs::read_to_string(entry.path())?));
        }
    }
    found.sort();

    Ok(found)
}

/// Moves what lies in the bare mount point `point`, open as `bare` also while something is mounted
/// over it, into a folder of its own beside it, and notes in `folder` what and where.
pub fn set_aside(bare: &File, point: &Path, folder: &Path) -> anyhow::Result<()> {
    let under = PathBuf::from(format!("/proc/self/fd/{}", bare.as_raw_fd()));
    let files = std::fs::read_dir(&under)?.map(|file| Ok(file?.file_name()));
    let files = files.collect::<std::io::Result<Vec<OsString>>>()?;
    if files.is_empty() {
        return Ok(());
    }
    let mut names = format!("{:?}", &files[..files.len().min(NAMED)]);
    if files.len() > NAMED {
        names += &format!(" and {} more", files.len() - NAMED);
    }
    let now = SystemTime::now().duration_since(UNIX_EPOCH)?.as_micros();
    let mut aside = point.as_os_str().to_owned();
    aside.push(format!(".aside-{now}"));
    let aside = PathBuf::from(aside);
    std::fs::create_dir(&aside).context("making a folder for the files in the way")?;
    let what = format!(
        "files were written here while the workspace was not mounted, so they are not in it: they are in {}: {names}",
        aside.display()
    );
    add_loss(folder, &what)?;
    for name in files {
        std::fs::rename(under.join(&name), aside.join(&name))
            .with_context(|| format!("moving {name:?} out of {}", point.display()))?;
    }

    Ok(())
}

/// Whether the last mount held, or may have held, changes the server never confirmed.
pub fn unsent(dir: &Path) -> bool {
    match std::fs::read(dir.join(MARK)) {
        Ok(mark) => mark != CLEAN,
        Err(error) => error.kind() != ErrorKind::NotFound,
    }
}

/// `mountpoint` as an absolute path, and the folder beside it. The mount point itself is not
/// looked at, so a hung mount hangs nobody.
pub fn beside(mountpoint: &Path) -> anyhow::Result<(PathBuf, PathBuf)> {
    let name = mountpoint
        .file_name()
        .context("the mountpoint has no name")?;
    let parent = match mountpoint.parent() {
        Some(parent) if !parent.as_os_str().is_empty() => parent,
        _ => Path::new("."),
    };
    let parent =
        std::fs::canonicalize(parent).with_context(|| format!("finding {}", parent.display()))?;
    let mut folder = std::ffi::OsString::from(".");
    folder.push(name);
    folder.push(".file-system");

    Ok((parent.join(name), parent.join(folder)))
}

/// Refuses a `dir` that another user made or may enter. With `makes` it is made when missing.
pub fn private_dir(dir: &Path, makes: bool) -> anyhow::Result<()> {
    if makes {
        let made = DirBuilder::new().recursive(true).mode(0o700).create(dir);
        made.with_context(|| format!("making {}", dir.display()))?;
    }
    let meta = std::fs::symlink_metadata(dir)?;
    let uid = unsafe { libc::geteuid() };
    if !meta.is_dir() || meta.uid() != uid || meta.mode() & 0o077 != 0 {
        bail!("{} is not a private directory of this user", dir.display());
    }

    Ok(())
}

/// Opens or makes a file only this user can read.
pub fn private_file(path: &Path) -> std::io::Result<File> {
    OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .mode(0o600)
        .open(path)
}
