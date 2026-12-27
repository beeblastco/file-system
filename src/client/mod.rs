//! `file-system mount`: a FUSE client that works on an in-memory copy of the part of the disk it
//! uses, fetched a directory at a time as it goes, and a local data cache. A lone writer ships what
//! changed about once a second; several writers share the disk and see each other's changes as
//! soon as they reach the server, which tells every mount when to pull.
//!
//! What several writers get: a namespace change (create, mkdir, rename, unlink, chmod, link)
//! is applied by the server before the call returns, so O_EXCL and EEXIST hold across mounts,
//! and the mount has taken in what others did before it, so a lock file protocol such as git's
//! `index.lock` works across mounts. File data is close-to-open: a close or fsync returns once
//! the server has the file's data, so the API reads it at once and the other mounts after
//! their next pull, which the server asks for at once. Bytes that two mounts write at the same
//! place end up as the server took them last, and every mount converges to that. O_APPEND is
//! atomic across mounts: a shared mount ships what it appended as appends, which the server
//! puts at the end of the file as it has it then, each flush in one piece and in some order.
//! One write of up to about 1 MiB is never split by another mount's append. For that a file
//! opened with O_APPEND goes past the kernel's page cache, so `mmap` with MAP_SHARED of a file
//! opened to read and append fails with ENODEV; open it without O_APPEND to map it.
//! A mount that started as the lone writer keeps the kernel's writeback cache, which turns
//! appends into plain writes; it appends atomically only when started with
//! `--no-writeback-cache`.
//!
//! A file that is removed or renamed over, by another mount, the API or this mount, stays
//! readable where it is open or mapped, as on a local filesystem: with its size and its bytes,
//! until the last close. The mount reads what it has not cached from the server, which keeps
//! a removed file while any mount says its kernel holds it. A restore is different on purpose:
//! a file it replaced or removed answers ESTALE where it is still open, and a mapping of it
//! gets SIGBUS, so nothing keeps working on content that was rolled back. A server restart
//! forgets removed files: then only the bytes a mount had cached stay readable.
//!
//! A directory a writer makes is delegated to it: inside, it creates, links, renames, removes
//! and closes at the speed of a lone writer, and ships what it did about once a second, in
//! order, or at fsync. The others read what it shipped, as a read-only mount reads the holder
//! of the whole lease. A namespace change inside from anyone else, or a restore, recalls the
//! delegation: it waits until the holder shipped everything, so O_EXCL and EEXIST still hold
//! and the change sees all of it. A holder silent for 5 s by then loses its place, as the
//! holder of the whole lease does.
//!
//! What does not fit on the disk fails with EDQUOT when it is made. What was answered and is refused
//! later is dropped and named, everything else is saved. A server that refuses the mount fails what
//! needs it after a few seconds; one that does not answer is waited for. README, "When the server
//! says no", has the rules.
//!
//! A writer that lost its place with changes the server never had drops them, lists them in
//! the log and turns read-only. From then on every fsync answers EIO, and so does the close of
//! a file whose changes it dropped, until the disk is mounted again.

mod acl;
pub mod control;
mod fs;
pub mod helper;
mod link;
mod ranges;
mod record;
pub mod replace;
pub mod session;
mod shared;
mod table;

use crate::proto::{Lease, ROOT_INO, WriteMode, read_claims};
use anyhow::{Context, bail};
use fs::{Banner, MountFs, OpStats};
use fuser::{Filesystem, MountOption, Notifier, Session, SessionACL};
use link::{Link, Stats, Target};
pub use link::{TokenSource, Unreachable};
use record::Record;
use shared::Shared;
use signal_hook::consts::{SIGINT, SIGTERM};
use signal_hook::iterator::Signals;
use std::ffi::OsStr;
use std::fs::File;
use std::io::Read;
use std::os::fd::AsFd;
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{Receiver, channel};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, Instant};
use table::{DEFAULT_READ_AHEAD, Stale, Table};

const DEFAULT_MAX_DIRTY_BYTES: u64 = 1 << 30;
/// Added when fusermount3 itself was refused, which is what Ubuntu's AppArmor profile of it does.
const FUSERMOUNT_REFUSED: &str = "Ubuntu 26.04 lets a user who is not root mount only below the \
home folder, /mnt, /media, /tmp and /run/user/<uid>. Mount there or as root, or allow the folder: \
see Install in the README";
/// `statfs` type of ramfs, from linux/magic.h; libc does not name it.
const RAMFS_MAGIC: u64 = 0x8584_58f6;
const MAX_CONNECTIONS: usize = 16;
/// How often a mount that was detached looks whether the server refuses it.
const DETACHED_POLL: Duration = Duration::from_millis(200);
/// How many files that a mount hides it names.
const HIDDEN_NAMES: usize = 10;
/// How often a mount that ends with an expired token looks for a new one.
const TOKEN_POLL: Duration = Duration::from_secs(1);
const USAGE: &str = "usage: FILE_SYSTEM_TOKEN=<token> file-system mount --server <host:port> [--tls [--ca <pem file>]] --cache-dir <dir> \
                     [--read-only | --exclusive [--force]] [--connections <n>] [--max-dirty-bytes <n>] [--max-cache-bytes <n>] [--read-ahead <n>] [--no-writeback-cache] [--op-stats] [--xattrs] <mountpoint>\n\
                     or --token-file <path> instead of FILE_SYSTEM_TOKEN: read again on every reconnect,\n\
                     or --disk <id> with --oidc-token-file <path> or --aws-iam: a workload identity the disk trusts";

struct Options {
    ca: Option<PathBuf>,
    cache_dir: PathBuf,
    /// Connections to the server: the mount's own, and the rest only read file data.
    connections: usize,
    /// Holds the disk alone while mounted: other writable mounts join read-only.
    exclusive: bool,
    /// With `exclusive`: takes the disk from every other writer first.
    force: bool,
    max_cache_bytes: Option<u64>,
    max_dirty_bytes: u64,
    mountpoint: PathBuf,
    no_writeback_cache: bool,
    op_stats: bool,
    read_ahead: u64,
    read_only: bool,
    server: String,
    /// The folder of `file-system session` for this mount point.
    state_dir: Option<PathBuf>,
    tls: bool,
    token_file: Option<PathBuf>,
    /// Extended attributes and POSIX ACLs. Off by default: with them the kernel asks the
    /// mount for `security.capability` on every write.
    xattrs: bool,
    /// A workload identity in place of a mount token: `--oidc-token-file` or `--aws-iam`.
    identity: Option<TokenSource>,
    /// The source /proc/mounts shows: `file-system`, or what `mount.file-system` was given.
    fsname: String,
}

/// Mounts a disk. `args` are the command line arguments after `mount`.
pub fn main(args: &[String]) -> anyhow::Result<()> {
    let started = Instant::now();
    let options = parse(args)?;
    let token = match (
        std::env::var("FILE_SYSTEM_TOKEN").ok(),
        options.token_file.clone(),
        options.identity.clone(),
    ) {
        (Some(_), Some(_), _) | (Some(_), _, Some(_)) | (_, Some(_), Some(_)) => {
            bail!("give one of FILE_SYSTEM_TOKEN, --token-file, --oidc-token-file or --aws-iam")
        }
        (Some(token), None, None) => TokenSource::Fixed(token),
        (None, Some(path), None) => TokenSource::File(path),
        (None, None, Some(identity)) => identity,
        (None, None, None) => {
            bail!("FILE_SYSTEM_TOKEN is not set and there is no --token-file\n{USAGE}")
        }
    };
    if !options.tls && !is_loopback(&options.server) {
        eprintln!(
            "file-system: warning: {} is not this host and --tls is off: the token and file data travel in the clear",
            options.server
        );
    }
    let client_id = random_id()?;
    let stats = Arc::new(Stats::default());
    let closing = Arc::new(AtomicBool::new(false));
    let mode = match (options.read_only, options.exclusive, options.force) {
        (true, _, _) => WriteMode::ReadOnly,
        (_, _, true) => WriteMode::Force,
        (_, true, _) => WriteMode::Exclusive,
        _ => WriteMode::Auto,
    };
    let target = Target {
        ca: options.ca.clone(),
        client_id: client_id.clone(),
        mode: mode,
        server: options.server.clone(),
        tls: options.tls,
        token: token,
        given: Arc::default(),
        session: Arc::default(),
    };
    let watch_target = target.clone();
    let readers = (1..options.connections)
        .map(|_| {
            Link::connect(
                target.clone(),
                Arc::clone(&stats),
                Arc::clone(&closing),
                true,
            )
        })
        .collect::<anyhow::Result<Vec<Link>>>()?;
    let mut link = Link::connect(target, Arc::clone(&stats), Arc::clone(&closing), false)?;
    let (head_seq, _, root) = shared::fetch_nodes(&mut link, &[(ROOT_INO, false)])
        .context("the server did not send the root of the disk")?;
    link.saw(head_seq);
    let disk = link.welcome().disk.clone();
    let lease = link.welcome().lease;
    let writes = read_claims(link.token()).map_or(true, |claims| claims.write);
    let frozen = link.welcome().frozen && writes && !options.read_only;
    if frozen {
        link.set_lease(Lease::Shared);
    }
    let reason = match (options.read_only, lease) {
        (true, _) => Some("mounted with --read-only".to_string()),
        _ if frozen => None,
        (false, Lease::ReadOnly) => Some(
            link.welcome()
                .warning
                .clone()
                .unwrap_or_else(|| "the token is read-only".to_string()),
        ),
        (false, _) => None,
    };
    let read_only = reason.is_some();
    let cache_dir = options.cache_dir.join(format!("file-system-{client_id}"));
    let mut table = Table::load(
        root.into_iter().flatten().collect(),
        cache_dir.clone(),
        lease != Lease::Whole,
    )
    .with_context(|| format!("preparing the cache in {}", cache_dir.display()))?;
    let cache_limit = options
        .max_cache_bytes
        .unwrap_or_else(|| default_cache_limit(&cache_dir));
    table.set_cache(cache_limit, options.read_ahead);
    table.note_usage(link.welcome().usage, true);
    table.set_rules(link.rules());
    let (notices, stale) = channel();
    let shared = Arc::new(Shared::new(
        table,
        (link, readers),
        Arc::clone(&stats),
        Arc::clone(&closing),
        (cache_dir.clone(), options.max_dirty_bytes),
        (reason, frozen),
        notices,
    ));

    if let Some(folder) = &options.state_dir {
        shared.keep_record(Record::open(folder)?);
    }
    // Without them now the first file that a program makes asks for them, and waits.
    if shared.works_ahead() {
        let _ = shared.ask_numbers(1);
    }

    let banner = Banner {
        disk: disk.clone(),
        lease: shared::lease_name(lease),
        started: started,
    };
    let ops = Arc::new(OpStats::default());
    let writeback = !read_only && lease == Lease::Whole && !options.no_writeback_cache;
    if writeback {
        let root = options.mountpoint.clone();
        shared.write_back_first(move || fs::write_back(&root));
    }
    let filesystem = MountFs::new(
        Arc::clone(&shared),
        banner,
        Arc::clone(&ops),
        writeback,
        options.xattrs,
        options.mountpoint.clone(),
    );
    let mountpoint = std::fs::canonicalize(&options.mountpoint)?;
    // `file-system session` moves them aside and tells of them.
    if options.state_dir.is_none() {
        warn_of_hidden(&mountpoint);
    }
    let bare = options.state_dir.as_ref().map(|_| File::open(&mountpoint));
    let how = mount_options(read_only, &options.fsname);
    let mounted = Session::new(Unserved, &options.mountpoint, &how).and_then(|mount| {
        let fuse = mount.as_fd().try_clone_to_owned()?;

        Ok((mount, Session::from_fd(filesystem, fuse, SessionACL::All)))
    });
    let (mount, mut session) = match mounted {
        Ok(mounted) => mounted,
        Err(error) => {
            shared.bye();
            let _ = std::fs::remove_dir_all(&cache_dir);
            let refused = error
                .to_string()
                .contains("mount failed: Permission denied");
            return Err(match refused {
                true => anyhow::anyhow!("{}: {FUSERMOUNT_REFUSED}", error.to_string().trim_end()),
                false => error.into(),
            })
            .with_context(|| format!("mounting on {}", options.mountpoint.display()));
        }
    };
    let mut signals = Signals::new([SIGINT, SIGTERM])?;
    let ending = Ending {
        cache_dir: cache_dir,
        closing: closing,
        op_stats: options.op_stats.then(|| Arc::clone(&ops)),
        shared: Arc::clone(&shared),
    };
    let detached = ending.clone();
    std::thread::spawn(move || {
        // Once detached the mount point may be someone else's: never unmount there again.
        for _ in signals.forever() {
            match session::unmount(&mountpoint, true) {
                Ok(()) => break,
                Err(error) => eprintln!("file-system: could not unmount, signal again: {error:#}"),
            }
        }
        // A program with a file open on it keeps it alive, for a server that takes nothing from it.
        loop {
            std::thread::sleep(DETACHED_POLL);
            if detached.shared.refused().is_some() {
                let code = match detached.run() {
                    Ok(()) => 0,
                    Err(error) => {
                        eprintln!("file-system: {error:#}");
                        1
                    }
                };
                std::process::exit(code);
            }
        }
    });
    let background = Arc::clone(&shared);
    let notifier = session.notifier();
    std::thread::spawn(move || tell_kernel(&notifier, stale));
    let worker = std::thread::spawn(move || background.run());
    let control = control::Mounted {
        bare: bare.transpose()?,
        client_id: client_id.clone(),
        disk: disk,
        mountpoint: options.mountpoint.clone(),
        server: options.server.clone(),
        state_dir: options.state_dir.clone(),
    };
    let socket = control::serve(Arc::clone(&shared), control);
    let (watcher, watch_closing) = (Arc::clone(&shared), Arc::clone(&ending.closing));
    std::thread::spawn(move || {
        link::watch(&watch_target, &watch_closing, |head_seq, wanted| {
            watcher.notified(head_seq, wanted)
        })
    });

    let served = session.run();
    drop((session, mount));
    if let Some(socket) = socket {
        let _ = std::fs::remove_file(socket);
    }
    ending.closing.store(true, Ordering::Relaxed);
    shared.kick();
    let _ = worker.join();
    ending.run()?;
    served.context("the FUSE session failed")?;

    Ok(())
}

/// Names what already lies in the folder a disk is mounted on, such as files that a program wrote there
/// while nothing was mounted.
fn warn_of_hidden(mountpoint: &Path) {
    let entries = std::fs::read_dir(mountpoint).into_iter().flatten();
    let names: Vec<String> = entries
        .flatten()
        .take(HIDDEN_NAMES)
        .map(|entry| format!("{:?}", entry.file_name()))
        .collect();
    if !names.is_empty() {
        eprintln!(
            "file-system: warning: {} is not empty: what lies there is not in the workspace, and hidden while it is \
             mounted: {}{}",
            mountpoint.display(),
            names.join(", "),
            if names.len() == HIDDEN_NAMES {
                " and maybe more"
            } else {
                ""
            }
        );
    }
}

/// Holds the mount, while a session beside it answers. One that mounts for a user alone would refuse
/// what the kernel asks as root, such as to keep the times of a file it wrote back, and the kernel lets
/// nobody else in anyway.
struct Unserved;

impl Filesystem for Unserved {}

/// What is left to do for a mount that no longer serves. Whoever comes first does it, and the
/// process ends after it.
#[derive(Clone)]
struct Ending {
    cache_dir: PathBuf,
    closing: Arc<AtomicBool>,
    op_stats: Option<Arc<OpStats>>,
    shared: Arc<Shared>,
}

impl Ending {
    /// Ships what is left, says goodbye, and fails when anything was lost.
    fn run(&self) -> anyhow::Result<()> {
        static ONE: Mutex<()> = Mutex::new(());
        // Never let go of: the second one waits here for the end of the process.
        std::mem::forget(ONE.lock().unwrap_or_else(PoisonError::into_inner));
        self.closing.store(true, Ordering::Relaxed);
        let (shared, stats) = (&self.shared, &self.shared.stats);
        let mut shipped = shared.ship(true);
        if shipped.is_err() && shared.awaits_token() {
            eprintln!(
                "file-system: the token expired: waiting for a new one to save what this mount holds"
            );
        }
        while shipped.is_err() && shared.awaits_token() {
            std::thread::sleep(TOKEN_POLL);
            shipped = shared.ship(true);
        }
        let whole = shared.account(shipped);
        shared.note_sent();
        shared.bye();
        let _ = std::fs::remove_dir_all(&self.cache_dir);
        if let Some(ops) = &self.op_stats {
            eprintln!("file-system: fuse requests: {}", ops.report());
        }
        eprintln!(
            "file-system: unmounted: {} round trips, {} bytes shipped, {} bytes fetched, {} ms waited on server, \
         cache hits {} misses {}, {} commits not resent, {} reconnects",
            stats.round_trips.load(Ordering::Relaxed),
            stats.bytes_shipped.load(Ordering::Relaxed),
            stats.bytes_fetched.load(Ordering::Relaxed),
            stats.wait_micros.load(Ordering::Relaxed) / 1000,
            stats.cache_hits.load(Ordering::Relaxed),
            stats.cache_misses.load(Ordering::Relaxed),
            stats.commits_not_resent.load(Ordering::Relaxed),
            stats.reconnects.load(Ordering::Relaxed),
        );
        if shared.lost() {
            bail!(
                "the lease was lost while changes had not reached the server; they are listed above"
            );
        }

        whole
    }
}

/// How the kernel mounts the disk. `NoSuid` and `NoDev`: a file another writer of the disk made
/// never runs with its owner's rights or opens a device on this host.
fn mount_options(read_only: bool, fsname: &str) -> Vec<MountOption> {
    let mut options = vec![
        MountOption::FSName(fsname.to_string()),
        MountOption::Subtype("file-system".to_string()),
        MountOption::DefaultPermissions,
        MountOption::NoAtime,
        MountOption::NoSuid,
        MountOption::NoDev,
    ];
    if read_only {
        options.push(MountOption::RO);
    }
    if is_root() {
        options.push(MountOption::AllowOther);
    }

    options
}

fn parse(args: &[String]) -> anyhow::Result<Options> {
    let mut ca = None;
    let mut cache_dir = None;
    let mut connections = 1;
    let mut exclusive = false;
    let mut force = false;
    let mut max_cache_bytes = None;
    let mut max_dirty_bytes = DEFAULT_MAX_DIRTY_BYTES;
    let mut mountpoint = None;
    let mut no_writeback_cache = false;
    let mut op_stats = false;
    let mut read_ahead = DEFAULT_READ_AHEAD;
    let mut read_only = false;
    let mut server = None;
    let mut state_dir = None;
    let mut tls = false;
    let mut token_file = None;
    let mut xattrs = false;
    let mut fsname = "file-system".to_string();
    let mut disk = None;
    let mut oidc_token_file = None;
    let mut aws_iam = false;
    let mut rest = args.iter();
    while let Some(arg) = rest.next() {
        let mut value = || {
            rest.next()
                .with_context(|| format!("{arg} needs a value\n{USAGE}"))
        };
        match arg.as_str() {
            "--ca" => ca = Some(PathBuf::from(value()?)),
            "--cache-dir" => cache_dir = Some(PathBuf::from(value()?)),
            "--connections" => connections = value()?.parse().context("bad --connections")?,
            "--exclusive" => exclusive = true,
            "--force" => force = true,
            "--max-cache-bytes" => {
                max_cache_bytes = Some(value()?.parse().context("bad --max-cache-bytes")?)
            }
            "--max-dirty-bytes" => {
                max_dirty_bytes = value()?.parse().context("bad --max-dirty-bytes")?
            }
            "--no-writeback-cache" => no_writeback_cache = true,
            "--op-stats" => op_stats = true,
            "--read-ahead" => read_ahead = value()?.parse().context("bad --read-ahead")?,
            "--read-only" => read_only = true,
            "--server" => server = Some(value()?.clone()),
            "--state-dir" => state_dir = Some(PathBuf::from(value()?)),
            "--tls" => tls = true,
            "--token-file" => token_file = Some(PathBuf::from(value()?)),
            "--xattrs" => xattrs = true,
            "--fsname" => fsname = value()?.clone(),
            "--disk" => disk = Some(value()?.clone()),
            "--oidc-token-file" => oidc_token_file = Some(PathBuf::from(value()?)),
            "--aws-iam" => aws_iam = true,
            flag if flag.starts_with("--") => bail!("unknown option {flag}\n{USAGE}"),
            path if mountpoint.is_none() => mountpoint = Some(PathBuf::from(path)),
            _ => bail!("{USAGE}"),
        }
    }

    if ca.is_some() && !tls {
        bail!("--ca only makes sense with --tls\n{USAGE}");
    }
    let identity = match (disk, oidc_token_file, aws_iam) {
        (None, None, false) => None,
        (Some(disk), Some(path), false) => Some(TokenSource::Oidc {
            disk: disk,
            path: path,
        }),
        (Some(disk), None, true) => {
            let region = std::env::var("AWS_REGION")
                .or_else(|_| std::env::var("AWS_DEFAULT_REGION"))
                .unwrap_or_else(|_| "us-east-1".to_string());
            Some(TokenSource::Aws {
                disk: disk,
                region: region,
            })
        }
        _ => bail!("--disk goes with one of --oidc-token-file or --aws-iam\n{USAGE}"),
    };
    if force && !exclusive {
        bail!("--force goes with --exclusive\n{USAGE}");
    }
    if exclusive && read_only {
        bail!("--exclusive is for a mount that writes, not with --read-only\n{USAGE}");
    }
    if !(1..=MAX_CONNECTIONS).contains(&connections) {
        bail!("--connections is 1 to {MAX_CONNECTIONS}");
    }
    let mountpoint = mountpoint.context(USAGE)?;
    if !mountpoint.is_dir() {
        bail!(
            "the mountpoint {} must be an existing directory",
            mountpoint.display()
        );
    }

    Ok(Options {
        ca: ca,
        cache_dir: cache_dir.context(USAGE)?,
        connections: connections,
        exclusive: exclusive,
        force: force,
        max_cache_bytes: max_cache_bytes,
        max_dirty_bytes: max_dirty_bytes,
        mountpoint: mountpoint,
        no_writeback_cache: no_writeback_cache,
        op_stats: op_stats,
        read_ahead: read_ahead,
        read_only: read_only,
        server: server.context(USAGE)?,
        state_dir: state_dir,
        tls: tls,
        token_file: token_file,
        xattrs: xattrs,
        identity: identity,
        fsname: fsname,
    })
}

/// `file-system revoke-self`: ends the session of the mount token in FILE_SYSTEM_TOKEN or
/// `--token-file` on its server, with no admin secret. `args` are the arguments after
/// `revoke-self`.
pub fn revoke_self_main(args: &[String]) -> anyhow::Result<()> {
    const USAGE: &str = "usage: FILE_SYSTEM_TOKEN=<token> file-system revoke-self --server <host:port> [--tls [--ca <pem file>]] \
                         or --token-file <path> instead of FILE_SYSTEM_TOKEN";
    let (mut ca, mut server, mut tls, mut token_file) = (None, None, false, None);
    let mut rest = args.iter();
    while let Some(arg) = rest.next() {
        let mut value = || {
            rest.next()
                .with_context(|| format!("{arg} needs a value\n{USAGE}"))
        };
        match arg.as_str() {
            "--ca" => ca = Some(PathBuf::from(value()?)),
            "--server" => server = Some(value()?.clone()),
            "--tls" => tls = true,
            "--token-file" => token_file = Some(PathBuf::from(value()?)),
            _ => bail!("{USAGE}"),
        }
    }
    let token = match (std::env::var("FILE_SYSTEM_TOKEN").ok(), token_file) {
        (Some(token), None) => TokenSource::Fixed(token),
        (None, Some(path)) => TokenSource::File(path),
        _ => bail!("set FILE_SYSTEM_TOKEN or --token-file, one of them\n{USAGE}"),
    };
    let server = server.context(USAGE)?;
    let sub = revoke_self(&server, tls, ca, token)?.context("the server has no such disk")?;
    println!("{}", serde_json::json!({ "revoked": sub }));

    Ok(())
}

/// Ends the session of the mount token `token` names on `server`, with no admin secret. The CSI
/// node plugin calls it when a pod's volume goes. None when the server has no such disk.
pub fn revoke_self(
    server: &str,
    tls: bool,
    ca: Option<PathBuf>,
    token: TokenSource,
) -> anyhow::Result<Option<String>> {
    link::revoke_self(&Target {
        ca: ca,
        client_id: "revoke-self".to_string(),
        mode: WriteMode::ReadOnly,
        server: server.to_string(),
        tls: tls,
        token: token,
        given: Arc::default(),
        session: Arc::default(),
    })
}

/// Without `--max-cache-bytes` the cache keeps at most half the free space of `cache_dir`'s
/// filesystem. On tmpfs or ramfs, whose pages count as the container's memory, also at most a
/// quarter of the cgroup's memory limit.
fn default_cache_limit(cache_dir: &std::path::Path) -> u64 {
    let Ok(name) = std::ffi::CString::new(cache_dir.as_os_str().as_bytes()) else {
        return u64::MAX;
    };
    let mut stat: libc::statfs = unsafe { std::mem::zeroed() };
    if unsafe { libc::statfs(name.as_ptr(), &mut stat) } != 0 {
        return u64::MAX;
    }
    let free = stat.f_bavail.saturating_mul(stat.f_bsize as u64) / 2;
    let in_memory = [libc::TMPFS_MAGIC as u64, RAMFS_MAGIC].contains(&(stat.f_type as u64));
    let memory = std::fs::read_to_string("/sys/fs/cgroup/memory.max").ok();
    let memory = memory.and_then(|limit| limit.trim().parse::<u64>().ok());
    match (in_memory, memory) {
        (true, Some(memory)) => free.min(memory / 4),
        _ => free,
    }
}

/// Tells the kernel what to forget, entry by entry, until the mount goes away. It runs on its
/// own thread because the kernel may hold such a call until the mount has answered a request.
fn tell_kernel(notifier: &Notifier, stale: Receiver<Stale>) {
    for entry in stale {
        let _ = match entry {
            Stale::Attr(ino) => notifier.inval_inode(ino, -1, 0),
            Stale::Data(ino) => notifier.inval_inode(ino, 0, 0),
            Stale::Entry(parent, name) => notifier.inval_entry(parent, OsStr::from_bytes(&name)),
            Stale::Barrier(done) => {
                let _ = done.send(());
                Ok(())
            }
        };
    }
}

/// True when every address `server` (`host:port`) resolves to is on this host.
fn is_loopback(server: &str) -> bool {
    use std::net::ToSocketAddrs;
    let Ok(addresses) = server.to_socket_addrs() else {
        return false;
    };
    let addresses: Vec<_> = addresses.collect();

    !addresses.is_empty() && addresses.iter().all(|address| address.ip().is_loopback())
}

fn random_id() -> anyhow::Result<String> {
    let mut bytes = [0u8; 16];
    std::fs::File::open("/dev/urandom")?.read_exact(&mut bytes)?;

    Ok(bytes.iter().map(|byte| format!("{byte:02x}")).collect())
}

fn is_root() -> bool {
    std::fs::metadata("/proc/self")
        .map(|meta| std::os::unix::fs::MetadataExt::uid(&meta) == 0)
        .unwrap_or(false)
}
