//! The FUSE side of a mount. Metadata is answered from the table on the FUSE thread. Anything
//! that may wait on the server goes to a worker thread: a read the cache lacks, an fsync, a
//! call in a directory the table has not listed yet, and in shared mode every namespace change
//! and the close of a file with data not shipped yet.

use crate::client::acl;
use crate::client::replace;
use crate::client::shared::Shared;
use crate::client::table::{
    Change, Errno, Found, Left, Located, NOT_LISTED, NewInode, Table, Xattrs, now_ns,
};
use crate::proto::{Attr, FileLock, Ino, Kind};
use fuser::consts::{
    FOPEN_DIRECT_IO, FOPEN_KEEP_CACHE, FUSE_AUTO_INVAL_DATA, FUSE_CACHE_SYMLINKS, FUSE_FLOCK_LOCKS,
    FUSE_PARALLEL_DIROPS, FUSE_POSIX_ACL, FUSE_POSIX_LOCKS, FUSE_WRITEBACK_CACHE,
};
use fuser::{
    FileAttr, FileType, Filesystem, KernelConfig, ReplyAttr, ReplyCreate, ReplyData,
    ReplyDirectory, ReplyEmpty, ReplyEntry, ReplyIoctl, ReplyLock, ReplyOpen, ReplyStatfs,
    ReplyWrite, ReplyXattr, Request, TimeOrNow,
};
use std::collections::HashMap;
use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc::{Receiver, Sender, channel};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

const BLOCK_BYTES: u32 = 4096;
/// Under the whole lease nothing changes behind the kernel's back, so it may cache for long.
const LEASE_TTL: Duration = Duration::from_secs(24 * 3600);
const RENAME_EXCHANGE: u32 = 2;
const RENAME_NOREPLACE: u32 = 1;
const RENAME_WHITEOUT: u32 = 4;
/// When other clients may change the disk the kernel is told what changed, and on top of that
/// it does not trust what it cached for longer than this.
const SHARED_TTL: Duration = Duration::from_secs(1);
const STATFS_BLOCKS: u64 = 1 << 32;
/// The first and the longest wait before a lock that waits asks the server again.
const LOCK_FIRST_NAP: Duration = Duration::from_millis(1);
const LOCK_LONGEST_NAP: Duration = Duration::from_millis(50);
const OP_NAMES: [&str; 31] = [
    "create",
    "flush",
    "forget",
    "fsync",
    "fsyncdir",
    "getattr",
    "link",
    "lookup",
    "mkdir",
    "mknod",
    "open",
    "opendir",
    "read",
    "readdir",
    "readlink",
    "releasedir",
    "rename",
    "rmdir",
    "setattr",
    "statfs",
    "symlink",
    "unlink",
    "write",
    "fallocate",
    "getxattr",
    "listxattr",
    "removexattr",
    "setxattr",
    "getlk",
    "setlk",
    "ioctl",
];
/// A cached read of at least this much is copied and answered on a worker, so the kernel's
/// read-ahead requests run side by side; a smaller one is answered at once.
const HANDOFF_BYTES: u32 = 64 << 10;
const WORKERS: usize = 4;

/// What `init` needs to print the "mounted" line.
pub struct Banner {
    pub disk: String,
    pub lease: &'static str,
    pub started: Instant,
}

/// How many requests of each FUSE operation came in and how long their handlers ran. The time
/// does not include a read or fsync that went to a worker.
#[derive(Default)]
pub struct OpStats {
    counts: [AtomicU64; OP_NAMES.len()],
    nanos: [AtomicU64; OP_NAMES.len()],
}

/// Adds its lifetime to one operation of `OpStats` when dropped.
struct OpTimer {
    op: usize,
    started: Instant,
    stats: Arc<OpStats>,
}

/// What a new inode looks like, with everything owned so it can go to a worker.
struct New {
    kind: Kind,
    mode: u32,
    target: Option<Vec<u8>>,
}

/// The mode, group and inherited extended attributes of a new inode.
struct Born {
    gid: u32,
    inherited: acl::Inherited,
    mode: u32,
}

/// The listing each open directory handle reads from.
type DirHandles = Arc<Mutex<HashMap<u64, Vec<(Ino, Kind, Vec<u8>)>>>>;

pub struct MountFs {
    banner: Banner,
    dir_handles: DirHandles,
    jobs: Sender<Job>,
    ops: Arc<OpStats>,
    shared: Arc<Shared>,
    /// Ask the kernel for its writeback cache. Only a mount that starts as the lone writer
    /// does: with that cache the kernel keeps size and times of a file to itself, which is
    /// fast, and wrong as soon as another client changes the file. The kernel hands the data
    /// over before it asks the mount about a close, so a close in shared mode can still wait
    /// for the ship.
    writeback: bool,
    /// Extended attributes and POSIX ACLs are on (`--xattrs`).
    xattrs: bool,
    mountpoint: Arc<PathBuf>,
}

/// Work that may wait on the server.
enum Job {
    /// A namespace change in shared mode, or a call that lists a directory first.
    Run(Box<dyn FnOnce(&Shared) + Send>),
    Read {
        ino: Ino,
        offset: u64,
        size: u32,
        reply: ReplyData,
    },
    Sync {
        durable: bool,
        handle: u64,
        ino: Ino,
        reply: ReplyEmpty,
    },
}

impl Born {
    /// What a new inode in `parent` starts with, as on Linux: in a setgid directory the
    /// directory's group, and a directory its setgid bit too. With ACLs on (`xattrs`) the
    /// directory's default ACL decides the mode in place of the umask, which the kernel then
    /// leaves to the mount.
    fn of(
        shared: &Shared,
        (parent, xattrs): (Ino, bool),
        kind: Kind,
        mode: u32,
        umask: u32,
        gid: u32,
    ) -> Born {
        let dir = shared.table().attr(parent).ok();
        let setgid = dir.filter(|dir| dir.mode & libc::S_ISGID != 0);
        let mode = match (&setgid, kind) {
            (Some(_), Kind::Dir) => mode | libc::S_ISGID,
            _ => mode,
        };
        let gid = setgid.map_or(gid, |dir| dir.gid);
        let default = match xattrs && kind != Kind::Symlink {
            true => shared
                .xattrs(parent)
                .ok()
                .and_then(|xattrs| xattrs.get(acl::DEFAULT).cloned()),
            false => None,
        };
        match default.and_then(|default| acl::inherit(&default, mode, kind == Kind::Dir)) {
            Some((mode, inherited)) => Born {
                gid: gid,
                inherited: inherited,
                mode: mode,
            },
            None => Born {
                gid: gid,
                inherited: Vec::new(),
                mode: mode & !umask,
            },
        }
    }

    /// Gives an inode this mount just made the attributes it inherited, each in a commit of
    /// its own. One that fails is left out.
    fn give(&self, shared: &Shared, made: &Result<Found, Errno>) {
        let Ok(found) = made else {
            return;
        };
        let ino = found.attr.ino;
        let new = shared
            .table()
            .xattrs(ino)
            .is_ok_and(|xattrs| xattrs.is_some_and(|xattrs| xattrs.is_empty()));
        for (name, value) in self.inherited.iter().filter(|_| new) {
            if let Err(code) = shared.set_xattr(ino, name, Some(value), 0) {
                eprintln!("file-system: inode {ino} did not get its inherited ACL (errno {code})");
            }
        }
    }
}

impl MountFs {
    pub fn new(
        shared: Arc<Shared>,
        banner: Banner,
        ops: Arc<OpStats>,
        writeback: bool,
        xattrs: bool,
        mountpoint: PathBuf,
    ) -> MountFs {
        let (jobs, queue) = channel();
        let queue = Arc::new(Mutex::new(queue));
        for _ in 0..WORKERS {
            let shared = Arc::clone(&shared);
            let queue = Arc::clone(&queue);
            std::thread::spawn(move || work(&shared, &queue));
        }

        MountFs {
            banner: banner,
            dir_handles: Arc::default(),
            jobs: jobs,
            ops: ops,
            shared: shared,
            writeback: writeback,
            xattrs: xattrs,
            mountpoint: Arc::new(mountpoint),
        }
    }

    /// Runs a namespace change: right here under the whole lease, once the server set inode numbers
    /// aside, or in shared mode when `local` says it stays inside this mount's delegations, where it only
    /// touches the table; on a worker otherwise, where it waits for the server, and when one of `dirs` is
    /// not listed yet.
    fn change(
        &self,
        dirs: &[Ino],
        local: impl FnOnce(&Table) -> bool,
        run: impl FnOnce(&Shared) + Send + 'static,
    ) {
        let here = {
            let table = self.shared.table();
            let listed = dirs.iter().all(|dir| table.is_listed(*dir) == Ok(true));
            let ahead = self.shared.works_ahead() && table.numbered().is_ok();
            listed && (ahead || local(&table))
        };
        if here {
            run(&self.shared);
        } else {
            self.later(run);
        }
    }

    /// Sets or, with None, removes an extended attribute: here under the whole lease, on a
    /// worker otherwise.
    fn change_xattr(
        &self,
        ino: Ino,
        name: &OsStr,
        value: Option<Vec<u8>>,
        flags: u32,
        reply: ReplyEmpty,
    ) {
        if !self.xattrs {
            reply.error(libc::ENOSYS);
            return;
        }
        let name = name.as_bytes().to_vec();
        self.change(
            &[],
            |_| false,
            move |shared| {
                let result = shared.set_xattr(ino, &name, value.as_deref(), flags);
                reply_empty(result, reply);
            },
        );
    }

    /// How the kernel handles a file opened with `flags`. Through its page cache it hands one write
    /// over in pieces, cut at a page boundary, and another mount's append can land in between, so a
    /// file opened with O_APPEND goes past that cache: a write of up to about 1 MiB is one request.
    /// With the writeback cache it turns appends into plain writes anyway, and answers a write
    /// before the mount sees it. So on a nearly full disk an `empty` file goes past that cache too
    /// when it is opened only to write: nobody can map such a file. One with bytes in it does not, as
    /// the kernel would go on showing its old mtime.
    fn open_flags(&self, flags: i32, empty: bool) -> u32 {
        let writes = flags & libc::O_ACCMODE == libc::O_WRONLY;
        let direct = match self.writeback {
            true => empty && writes && self.shared.tight(),
            false => flags & libc::O_APPEND != 0,
        };
        match direct {
            true => FOPEN_DIRECT_IO,
            false => FOPEN_KEEP_CACHE,
        }
    }

    /// Runs `run` on a worker thread.
    fn later(&self, run: impl FnOnce(&Shared) + Send + 'static) {
        let _ = self.jobs.send(Job::Run(Box::new(run)));
    }

    /// Answers with the extended attributes of `ino`: here when the mount has them, on a worker
    /// that asks the server otherwise.
    fn with_xattrs(&self, ino: Ino, answer: impl FnOnce(Result<&Xattrs, Errno>) + Send + 'static) {
        {
            let table = self.shared.table();
            match table.xattrs(ino) {
                Ok(Some(xattrs)) => return answer(Ok(xattrs)),
                Err(code) => return answer(Err(code)),
                Ok(None) => {}
            }
        }
        self.later(move |shared| match shared.xattrs(ino) {
            Ok(xattrs) => answer(Ok(&xattrs)),
            Err(code) => answer(Err(code)),
        });
    }

    /// Answers a read on a worker that asks the server for what the cache lacks.
    fn read_through(&self, ino: Ino, offset: u64, size: u32, reply: ReplyData) {
        self.shared
            .stats
            .cache_misses
            .fetch_add(1, Ordering::Relaxed);
        let job = Job::Read {
            ino: ino,
            offset: offset,
            size: size,
            reply: reply,
        };
        if let Err(failed) = self.jobs.send(job)
            && let Job::Read { reply, .. } = failed.0
        {
            reply.error(libc::EIO);
        }
    }

    /// Makes a directory, symlink or file for the requests that answer with an entry.
    fn make(
        &self,
        request: &Request,
        (parent, name): (Ino, &OsStr),
        new: New,
        umask: u32,
        reply: ReplyEntry,
    ) {
        let (uid, gid, xattrs) = (request.uid(), request.gid(), self.xattrs);
        let name = name.as_bytes().to_vec();
        let local = |table: &Table| table.may_create(parent);
        self.change(&[parent], local, move |shared| {
            let born = Born::of(shared, (parent, xattrs), new.kind, new.mode, umask, gid);
            let made = NewInode {
                gid: born.gid,
                kind: new.kind,
                mode: born.mode,
                mtime_ns: now_ns(),
                target: new.target.as_deref(),
                uid: uid,
            };
            let found = shared.create(parent, &name, &made, true);
            born.give(shared, &found);
            reply_entry(shared, found, reply);
        });
    }

    /// Answers an fsync of `ino`, or a close that waits for the ship, once the server has
    /// everything, with an error when what was written to the file was dropped.
    /// After a lost lease dropped changes it answers EIO, until the disk is mounted again.
    fn sync(&self, (ino, handle): (Ino, u64), durable: bool, reply: ReplyEmpty) {
        match self.shared.synced_as_is() {
            Some(Ok(())) => return reply.ok(),
            Some(Err(code)) => return reply.error(code),
            None => {}
        }
        let job = Job::Sync {
            durable: durable,
            handle: handle,
            ino: ino,
            reply: reply,
        };
        if let Err(failed) = self.jobs.send(job)
            && let Job::Sync { reply, .. } = failed.0
        {
            reply.error(libc::EIO);
        }
    }
}

impl OpStats {
    /// One line with every operation that was used: `name count total-ms`.
    pub fn report(&self) -> String {
        let mut parts = Vec::new();
        for (index, name) in OP_NAMES.iter().enumerate() {
            let count = self.counts[index].load(Ordering::Relaxed);
            if count > 0 {
                let millis = self.nanos[index].load(Ordering::Relaxed) as f64 / 1e6;
                parts.push(format!("{name} {count} {millis:.1}ms"));
            }
        }

        parts.join(", ")
    }

    fn time(self: &Arc<Self>, op: usize) -> OpTimer {
        OpTimer {
            op: op,
            started: Instant::now(),
            stats: Arc::clone(self),
        }
    }
}

impl Drop for OpTimer {
    fn drop(&mut self) {
        self.stats.counts[self.op].fetch_add(1, Ordering::Relaxed);
        self.stats.nanos[self.op]
            .fetch_add(self.started.elapsed().as_nanos() as u64, Ordering::Relaxed);
    }
}

impl Filesystem for MountFs {
    fn init(&mut self, _request: &Request, config: &mut KernelConfig) -> Result<(), libc::c_int> {
        let mut wanted = vec![
            (FUSE_CACHE_SYMLINKS, "cache_symlinks"),
            (FUSE_PARALLEL_DIROPS, "parallel_dirops"),
            (FUSE_AUTO_INVAL_DATA, "auto_inval_data"),
            (FUSE_POSIX_LOCKS, "posix_locks"),
            (FUSE_FLOCK_LOCKS, "flock_locks"),
        ];
        if self.writeback {
            wanted.push((FUSE_WRITEBACK_CACHE, "writeback_cache"));
        }
        if self.xattrs {
            wanted.push((FUSE_POSIX_ACL, "posix_acl"));
        }
        let mut enabled = vec!["big_writes", "async_read"];
        for (capability, name) in wanted {
            if config.add_capabilities(capability).is_ok() {
                enabled.push(name);
                if capability == FUSE_WRITEBACK_CACHE {
                    self.shared.table().trust_kernel_times();
                }
            }
        }
        eprintln!(
            "file-system: mounted {} lease={} in {} ms ({})",
            self.banner.disk,
            self.banner.lease,
            self.banner.started.elapsed().as_millis(),
            enabled.join(" ")
        );

        Ok(())
    }

    fn create(
        &mut self,
        request: &Request,
        parent: u64,
        name: &OsStr,
        mode: u32,
        umask: u32,
        flags: i32,
        reply: ReplyCreate,
    ) {
        let _timed = self.ops.time(0);
        let (uid, gid, xattrs) = (request.uid(), request.gid(), self.xattrs);
        let opened = self.open_flags(flags, true) & FOPEN_DIRECT_IO;
        let name = name.as_bytes().to_vec();
        let local = |table: &Table| table.may_create(parent);
        self.change(&[parent], local, move |shared| {
            let born = Born::of(shared, (parent, xattrs), Kind::File, mode, umask, gid);
            let new = NewInode {
                gid: born.gid,
                kind: Kind::File,
                mode: born.mode,
                mtime_ns: now_ns(),
                target: None,
                uid: uid,
            };
            let exclusive = flags & libc::O_EXCL != 0;
            let made = shared.create(parent, &name, &new, exclusive);
            born.give(shared, &made);
            let made = made.and_then(|found| {
                let cut = Change {
                    size: Some(0),
                    ..Change::default()
                };
                if flags & libc::O_TRUNC != 0 && found.attr.size > 0 {
                    shared.set_attr(found.attr.ino, cut)?;
                }

                Ok(found)
            });
            match made {
                Ok(found) => {
                    let attr = file_attr(&found.attr);
                    shared.table().opened(attr.ino);
                    let handle = shared.handle();
                    reply.created(&ttl(shared), &attr, found.generation, handle, opened);
                }
                Err(code) => reply.error(code),
            }
        });
    }

    /// Mode 0 grows the file to `offset + length`, filled with zeros, and `KEEP_SIZE` leaves it
    /// as it is: the store keeps no unwritten blocks, so there is nothing to reserve.
    fn fallocate(
        &mut self,
        _request: &Request,
        ino: u64,
        _handle: u64,
        offset: i64,
        length: i64,
        mode: i32,
        reply: ReplyEmpty,
    ) {
        let _timed = self.ops.time(23);
        if mode & !libc::FALLOC_FL_KEEP_SIZE != 0 {
            reply.error(libc::EOPNOTSUPP);
            return;
        }
        let Some(end) = offset
            .checked_add(length)
            .filter(|_| offset >= 0 && length > 0)
        else {
            reply.error(libc::EINVAL);
            return;
        };
        let attr = match self.shared.table().attr(ino) {
            Ok(attr) if attr.kind == Kind::File => attr,
            Ok(attr) if attr.kind == Kind::Dir => return reply.error(libc::EISDIR),
            Ok(_) => return reply.error(libc::ENODEV),
            Err(code) => return reply.error(code),
        };
        if mode & libc::FALLOC_FL_KEEP_SIZE != 0 || end as u64 <= attr.size {
            reply.ok();
            return;
        }
        let change = Change {
            size: Some(end as u64),
            ..Change::default()
        };
        let server = |_: &Table| false;
        self.change(&[], server, move |shared| {
            reply_empty(shared.set_attr(ino, change).map(|_| ()), reply)
        });
    }

    /// A close. The lone writer and a file in this mount's delegation answer at once, as the
    /// lease that covers them lets them ship later. Elsewhere in shared mode a close waits
    /// until the server has the file's data, so what is closed is what others read next.
    fn flush(
        &mut self,
        _request: &Request,
        ino: u64,
        handle: u64,
        lock_owner: u64,
        reply: ReplyEmpty,
    ) {
        let _timed = self.ops.time(1);
        if let Err(code) = self.shared.table().is_of(ino, handle) {
            return reply.error(code);
        }
        if self.shared.may_lock(ino, lock_owner) {
            let root = Arc::clone(&self.mountpoint);
            self.later(move |shared| {
                let _ = write_back(&root);
                shared.drop_locks(ino, lock_owner);
                reply.ok();
            });
            return;
        }
        let ahead = self.shared.works_ahead();
        let (attr, dropped, waits) = {
            let table = self.shared.table();
            let waits = !table.owns(ino) && (table.unshipped(ino) || self.shared.sending());

            (table.attr(ino), table.dropped(ino, handle), waits)
        };
        match (attr, dropped) {
            (_, Some(code)) => reply.error(code),
            (Err(code), _) if !ahead => reply.error(code),
            (Ok(_), _) if waits && !ahead => self.sync((ino, handle), false, reply),
            _ => reply.ok(),
        }
    }

    fn forget(&mut self, _request: &Request, ino: u64, count: u64) {
        let _timed = self.ops.time(2);
        self.shared.table().forget(ino, count);
    }

    fn fsync(
        &mut self,
        _request: &Request,
        ino: u64,
        handle: u64,
        _datasync: bool,
        reply: ReplyEmpty,
    ) {
        let _timed = self.ops.time(3);
        let attr = {
            let table = self.shared.table();
            table.is_of(ino, handle).and_then(|()| table.attr(ino))
        };
        match attr {
            Ok(_) => self.sync((ino, handle), true, reply),
            Err(code) => reply.error(code),
        }
    }

    fn fsyncdir(
        &mut self,
        _request: &Request,
        ino: u64,
        handle: u64,
        _datasync: bool,
        reply: ReplyEmpty,
    ) {
        let _timed = self.ops.time(4);
        self.sync((ino, handle), true, reply);
    }

    fn getattr(&mut self, _request: &Request, ino: u64, _handle: Option<u64>, reply: ReplyAttr) {
        let _timed = self.ops.time(5);
        let attr = self.shared.table().attr(ino);
        match attr {
            Ok(attr) => reply.attr(&ttl(&self.shared), &file_attr(&attr)),
            Err(code) => reply.error(code),
        }
    }

    /// F_GETLK: the lock of another owner, on any mount, that stands in the way.
    fn getlk(
        &mut self,
        _request: &Request,
        ino: u64,
        handle: u64,
        owner: u64,
        start: u64,
        end: u64,
        typ: i32,
        pid: u32,
        reply: ReplyLock,
    ) {
        let _timed = self.ops.time(28);
        let lock = FileLock {
            start: start,
            end: end,
            typ: typ,
            pid: pid,
        };
        self.later(
            move |shared| match shared.file_lock(ino, owner, handle, lock, true) {
                Ok(Some(found)) => reply.locked(found.start, found.end, found.typ, found.pid),
                Ok(None) => reply.locked(start, end, libc::F_UNLCK, 0),
                Err(code) => reply.error(code),
            },
        );
    }

    /// The requests of `file-system file-version` and `file-system replace` on an open file, see
    /// `client::replace`. ENOTTY for any other.
    fn ioctl(
        &mut self,
        request: &Request,
        ino: u64,
        handle: u64,
        _flags: u32,
        command: u32,
        data: &[u8],
        _out_size: u32,
        reply: ReplyIoctl,
    ) {
        let _timed = self.ops.time(30);
        match command {
            replace::GET_VERSION => self.later(move |shared| match shared.version(ino) {
                Ok(ctime_ns) => reply.ioctl(0, &replace::encode(ino, ctime_ns)),
                Err(code) => reply.error(code),
            }),
            replace::REPLACE_IF => match replace::decode(data) {
                Some(expected) => {
                    self.shared.arm(ino, (handle, request.pid()), expected);
                    reply.ioctl(0, &[]);
                }
                None => reply.error(libc::EINVAL),
            },
            _ => reply.error(libc::ENOTTY),
        }
    }

    fn getxattr(
        &mut self,
        _request: &Request,
        ino: u64,
        name: &OsStr,
        size: u32,
        reply: ReplyXattr,
    ) {
        let _timed = self.ops.time(24);
        if !self.xattrs {
            reply.error(libc::ENOSYS);
            return;
        }
        let name = name.as_bytes().to_vec();
        self.with_xattrs(ino, move |xattrs| {
            match xattrs.map(|xattrs| xattrs.get(&name)) {
                Ok(Some(value)) => reply_xattr(value, size, reply),
                Ok(None) => reply.error(libc::ENODATA),
                Err(code) => reply.error(code),
            }
        });
    }

    fn link(
        &mut self,
        _request: &Request,
        ino: u64,
        new_parent: u64,
        new_name: &OsStr,
        reply: ReplyEntry,
    ) {
        let _timed = self.ops.time(6);
        let new_name = new_name.as_bytes().to_vec();
        let local = |table: &Table| table.owns(new_parent) && table.owns(ino);
        self.change(&[new_parent], local, move |shared| {
            reply_entry(shared, shared.link(ino, new_parent, &new_name), reply);
        });
    }

    fn listxattr(&mut self, _request: &Request, ino: u64, size: u32, reply: ReplyXattr) {
        let _timed = self.ops.time(25);
        if !self.xattrs {
            reply.error(libc::ENOSYS);
            return;
        }
        self.with_xattrs(ino, move |xattrs| match xattrs {
            Ok(xattrs) => {
                let names = xattrs
                    .keys()
                    .flat_map(|name| name.iter().copied().chain([0]));
                reply_xattr(&names.collect::<Vec<u8>>(), size, reply);
            }
            Err(code) => reply.error(code),
        });
    }

    fn lookup(&mut self, _request: &Request, parent: u64, name: &OsStr, reply: ReplyEntry) {
        let _timed = self.ops.time(7);
        let result = self.shared.table().lookup(parent, name.as_bytes());
        match result {
            Err(NOT_LISTED) => {
                let name = name.as_bytes().to_vec();
                self.later(move |shared| {
                    let found = shared
                        .list(parent)
                        .and_then(|()| shared.table().lookup(parent, &name));
                    reply_lookup(shared, found, reply);
                });
            }
            result => reply_lookup(&self.shared, result, reply),
        }
    }

    fn mkdir(
        &mut self,
        request: &Request,
        parent: u64,
        name: &OsStr,
        mode: u32,
        umask: u32,
        reply: ReplyEntry,
    ) {
        let _timed = self.ops.time(8);
        let new = new_inode(Kind::Dir, mode, None);
        self.make(request, (parent, name), new, umask, reply);
    }

    fn mknod(
        &mut self,
        request: &Request,
        parent: u64,
        name: &OsStr,
        mode: u32,
        umask: u32,
        device: u32,
        reply: ReplyEntry,
    ) {
        let _timed = self.ops.time(9);
        let kind = match mode & libc::S_IFMT {
            libc::S_IFREG => Kind::File,
            libc::S_IFIFO => Kind::Fifo,
            libc::S_IFSOCK => Kind::Socket,
            libc::S_IFCHR if device == 0 => Kind::Whiteout,
            _ => {
                reply.error(libc::EPERM);
                return;
            }
        };
        let new = new_inode(kind, mode, None);
        self.make(request, (parent, name), new, umask, reply);
    }

    /// ESTALE for a file another mount removed, reached by a name the kernel had cached: it
    /// then looks the path up again and opens what the name holds now.
    fn open(&mut self, request: &Request, ino: u64, flags: i32, reply: ReplyOpen) {
        let _timed = self.ops.time(10);
        let (stale, empty) = {
            let mut table = self.shared.table();
            let empty = table.attr(ino).is_ok_and(|attr| attr.size == 0);

            (table.open_is_stale(ino, request.pid()), empty)
        };
        // With its write cache the kernel would answer the writes before the mount hears of them.
        let writes = flags & libc::O_ACCMODE != libc::O_RDONLY;
        match stale {
            true => reply.error(libc::ESTALE),
            false if writes && self.shared.read_only() => reply.error(libc::EROFS),
            false => {
                self.shared.table().opened(ino);
                reply.opened(self.shared.handle(), self.open_flags(flags, empty));
            }
        }
    }

    fn opendir(&mut self, request: &Request, ino: u64, _flags: i32, reply: ReplyOpen) {
        let _timed = self.ops.time(11);
        let own = || Path::new(&format!("/proc/self/task/{}", request.pid())).exists();
        if cfg!(feature = "faults") && own() && crate::server::fault("hang-opendir") {
            std::thread::sleep(Duration::from_secs(12));
        }
        let handle = self.shared.handle();
        let entries = self.shared.table().entries(ino);
        match entries {
            Err(NOT_LISTED) => {
                let handles = Arc::clone(&self.dir_handles);
                self.later(move |shared| {
                    match shared.list(ino).and_then(|()| shared.table().entries(ino)) {
                        Ok(entries) => {
                            lock(&handles).insert(handle, entries);
                            reply.opened(handle, 0);
                        }
                        Err(code) => reply.error(code),
                    }
                });
            }
            Ok(entries) => {
                lock(&self.dir_handles).insert(handle, entries);
                reply.opened(handle, 0);
            }
            Err(code) => reply.error(code),
        }
    }

    fn read(
        &mut self,
        _request: &Request,
        ino: u64,
        handle: u64,
        offset: i64,
        size: u32,
        _flags: i32,
        _lock_owner: Option<u64>,
        reply: ReplyData,
    ) {
        let _timed = self.ops.time(12);
        let writable = self.shared.takes_changes().is_ok();
        let (located, epoch, ahead) = {
            let mut table = self.shared.table();
            if writable {
                table.note_read(ino);
            }
            let located = table
                .is_of(ino, handle)
                .and_then(|()| table.locate_local(ino, offset as u64, size));
            let ahead = match located {
                Ok(Some(_)) => table.ahead(ino, offset as u64, size),
                _ => None,
            };

            (located, table.data_epoch(), ahead)
        };
        let offset = offset as u64;
        match located {
            Ok(Some(located)) if size >= HANDOFF_BYTES => {
                self.shared.stats.cache_hits.fetch_add(1, Ordering::Relaxed);
                self.later(move |shared| {
                    if let Some(reply) = reply_cached(shared, &located, epoch, reply) {
                        match shared.read(ino, offset, size) {
                            Ok(data) => reply.data(&data),
                            Err(code) => reply.error(code),
                        }
                    }
                });
            }
            Ok(Some(located)) => match reply_cached(&self.shared, &located, epoch, reply) {
                None => {
                    self.shared.stats.cache_hits.fetch_add(1, Ordering::Relaxed);
                }
                Some(reply) => return self.read_through(ino, offset, size, reply),
            },
            Ok(None) => return self.read_through(ino, offset, size, reply),
            Err(code) => return reply.error(code),
        }
        if let Some((start, end)) = ahead {
            self.later(move |shared| shared.read_ahead(ino, start, end));
        }
    }

    fn readdir(
        &mut self,
        _request: &Request,
        ino: u64,
        handle: u64,
        offset: i64,
        mut reply: ReplyDirectory,
    ) {
        let _timed = self.ops.time(13);
        if offset == 0 && self.shared.takes_changes().is_ok() {
            self.shared.table().note_read(ino);
        }
        let handles = lock(&self.dir_handles);
        let Some(entries) = handles.get(&handle) else {
            reply.error(libc::EBADF);
            return;
        };
        for (index, (ino, kind, name)) in entries.iter().enumerate().skip(offset as usize) {
            if reply.add(
                *ino,
                index as i64 + 1,
                file_type(*kind),
                OsStr::from_bytes(name),
            ) {
                break;
            }
        }
        reply.ok();
    }

    fn readlink(&mut self, _request: &Request, ino: u64, reply: ReplyData) {
        let _timed = self.ops.time(14);
        match self.shared.table().readlink(ino) {
            Ok(target) => reply.data(&target),
            Err(code) => reply.error(code),
        }
    }

    /// A close of the last descriptor of an open file: the locks taken through it go, flock
    /// and OFD locks, whose owner is the open file. A process's fcntl locks went at its close.
    fn release(
        &mut self,
        _request: &Request,
        ino: u64,
        handle: u64,
        _flags: i32,
        _lock_owner: Option<u64>,
        _flush: bool,
        reply: ReplyEmpty,
    ) {
        self.shared.closed(ino, handle);
        if !self.shared.release_locks(ino, handle) {
            return reply.ok();
        }
        self.later(move |shared| {
            shared.give_up_released();
            reply.ok();
        });
    }

    fn releasedir(
        &mut self,
        _request: &Request,
        _ino: u64,
        handle: u64,
        _flags: i32,
        reply: ReplyEmpty,
    ) {
        let _timed = self.ops.time(15);
        lock(&self.dir_handles).remove(&handle);
        reply.ok();
    }

    fn removexattr(&mut self, _request: &Request, ino: u64, name: &OsStr, reply: ReplyEmpty) {
        let _timed = self.ops.time(26);
        self.change_xattr(ino, name, None, 0, reply);
    }

    fn rename(
        &mut self,
        request: &Request,
        parent: u64,
        name: &OsStr,
        new_parent: u64,
        new_name: &OsStr,
        flags: u32,
        reply: ReplyEmpty,
    ) {
        let _timed = self.ops.time(16);
        let exchange = flags & RENAME_EXCHANGE != 0;
        let known = flags & !(RENAME_NOREPLACE | RENAME_EXCHANGE | RENAME_WHITEOUT) == 0;
        if !known || exchange && flags != RENAME_EXCHANGE {
            reply.error(libc::EINVAL);
            return;
        }
        let (uid, gid) = (request.uid(), request.gid());
        let (name, new_name) = (name.as_bytes().to_vec(), new_name.as_bytes().to_vec());
        let leaves = flags & RENAME_WHITEOUT != 0;
        let local = |table: &Table| {
            let numbered = !leaves || table.numbered().is_ok();

            numbered && table.owns(parent) && table.owns(new_parent)
        };
        let (old, new) = (name.clone(), new_name.clone());
        let plain = move |shared: &Shared| {
            let whiteout = NewInode {
                gid: gid,
                kind: Kind::Whiteout,
                mode: 0,
                mtime_ns: now_ns(),
                target: None,
                uid: uid,
            };

            match exchange {
                true => shared.swap(parent, &old, new_parent, &new),
                false => shared.rename(
                    (parent, &old),
                    (new_parent, &new),
                    flags & RENAME_NOREPLACE != 0,
                    leaves.then_some(&whiteout),
                ),
            }
        };
        if !self.shared.is_armed() {
            return self.change(&[parent, new_parent], local, move |shared| {
                reply_empty(plain(shared), reply)
            });
        }
        let (root, pid) = (Arc::clone(&self.mountpoint), request.pid());
        self.later(move |shared| {
            let expected = shared.take_armed(parent, &name, pid);
            let renamed = expected.and_then(|expected| match (expected, flags) {
                (None, _) => plain(shared),
                (Some(expected), 0) => write_back(&root).and_then(|()| {
                    shared.replace((parent, &name), (new_parent, &new_name), expected)
                }),
                (Some(_), _) => Err(libc::EINVAL),
            });
            reply_empty(renamed, reply);
        });
    }

    fn rmdir(&mut self, _request: &Request, parent: u64, name: &OsStr, reply: ReplyEmpty) {
        let _timed = self.ops.time(17);
        let name = name.as_bytes().to_vec();
        let local = |table: &Table| table.owns(parent);
        self.change(&[parent], local, move |shared| {
            reply_empty(shared.unlink(parent, &name, true), reply)
        });
    }

    fn setattr(
        &mut self,
        _request: &Request,
        ino: u64,
        mode: Option<u32>,
        uid: Option<u32>,
        gid: Option<u32>,
        size: Option<u64>,
        atime: Option<TimeOrNow>,
        mtime: Option<TimeOrNow>,
        ctime: Option<SystemTime>,
        handle: Option<u64>,
        _crtime: Option<SystemTime>,
        _chgtime: Option<SystemTime>,
        _bkuptime: Option<SystemTime>,
        _flags: Option<u32>,
        reply: ReplyAttr,
    ) {
        let _timed = self.ops.time(18);
        let of = handle.map_or(Ok(()), |handle| self.shared.table().is_of(ino, handle));
        if let Err(code) = of {
            return reply.error(code);
        }
        let time_ns = |time: TimeOrNow| match time {
            TimeOrNow::Now => now_ns(),
            TimeOrNow::SpecificTime(time) => to_ns(time),
        };
        let change = Change {
            atime_ns: atime.map(time_ns),
            ctime_ns: ctime.map(to_ns),
            gid: gid,
            mode: mode,
            mtime_ns: mtime.map(time_ns),
            size: size,
            uid: uid,
        };
        let times_only = mode.is_none() && uid.is_none() && gid.is_none() && size.is_none();
        let dropped = handle.is_some_and(|handle| self.shared.table().is_dropped(ino, handle));
        if times_only && (dropped || mtime.is_none() && atime.is_none()) {
            let attr = self.shared.table().attr(ino);
            reply_attr(&self.shared, attr, reply);
        } else if times_only {
            reply_attr(&self.shared, self.shared.set_attr(ino, change), reply);
        } else {
            let server = |_: &Table| false;
            self.change(&[], server, move |shared| {
                reply_attr(shared, shared.set_attr(ino, change), reply)
            });
        }
    }

    /// fcntl F_SETLK and F_SETLKW, and flock, which the kernel sends as a lock on the whole
    /// file. A lock that waits (`sleep`) asks the server again until it gets it, or with EINTR
    /// once the waiting thread has a signal, on a thread of its own so the workers stay free.
    fn setlk(
        &mut self,
        request: &Request,
        ino: u64,
        handle: u64,
        owner: u64,
        start: u64,
        end: u64,
        typ: i32,
        pid: u32,
        sleep: bool,
        reply: ReplyEmpty,
    ) {
        let _timed = self.ops.time(29);
        let lock = FileLock {
            start: start,
            end: end,
            typ: typ,
            pid: pid,
        };
        let (shared, root) = (Arc::clone(&self.shared), Arc::clone(&self.mountpoint));
        let thread = request.pid();
        let take = move || {
            if typ != libc::F_WRLCK
                && let Err(code) = write_back(&root)
            {
                return reply.error(code);
            }
            let mut nap = LOCK_FIRST_NAP;
            loop {
                match shared.file_lock(ino, owner, handle, lock, false) {
                    Ok(None) => return reply.ok(),
                    Ok(Some(_)) if sleep && signalled(thread) => return reply.error(libc::EINTR),
                    Ok(Some(_)) if sleep => std::thread::sleep(nap),
                    Ok(Some(_)) => return reply.error(libc::EAGAIN),
                    Err(code) => return reply.error(code),
                }
                nap = (nap * 2).min(LOCK_LONGEST_NAP);
            }
        };
        match sleep {
            true => drop(std::thread::spawn(take)),
            false => self.later(move |_| take()),
        }
    }

    fn setxattr(
        &mut self,
        request: &Request,
        ino: u64,
        name: &OsStr,
        value: &[u8],
        flags: i32,
        _position: u32,
        reply: ReplyEmpty,
    ) {
        let _timed = self.ops.time(27);
        if name.as_bytes().starts_with(b"trusted.") && request.uid() != 0 {
            reply.error(libc::EPERM);
            return;
        }
        self.change_xattr(ino, name, Some(value.to_vec()), flags as u32, reply);
    }

    /// The disk's totals and limits as the server has them. A disk without a limit shows
    /// `STATFS_BLOCKS` blocks and `u32::MAX` inodes free.
    fn statfs(&mut self, _request: &Request, _ino: u64, reply: ReplyStatfs) {
        let _timed = self.ops.time(19);
        let usage = self.shared.usage();
        let used = usage.bytes.div_ceil(BLOCK_BYTES as u64);
        let blocks = usage
            .max_bytes
            .map_or(used.saturating_add(STATFS_BLOCKS), |max| {
                max.div_ceil(BLOCK_BYTES as u64).max(used)
            });
        let files = usage
            .max_inodes
            .map_or(usage.inodes.saturating_add(u32::MAX as u64), |max| {
                max.max(usage.inodes)
            });
        reply.statfs(
            blocks,
            blocks - used,
            blocks - used,
            files,
            files - usage.inodes,
            BLOCK_BYTES,
            255,
            BLOCK_BYTES,
        );
    }

    fn symlink(
        &mut self,
        request: &Request,
        parent: u64,
        name: &OsStr,
        target: &std::path::Path,
        reply: ReplyEntry,
    ) {
        let _timed = self.ops.time(20);
        let new = new_inode(Kind::Symlink, 0o777, Some(target.as_os_str().as_bytes()));
        self.make(request, (parent, name), new, 0, reply);
    }

    fn unlink(&mut self, _request: &Request, parent: u64, name: &OsStr, reply: ReplyEmpty) {
        let _timed = self.ops.time(21);
        let name = name.as_bytes().to_vec();
        let local = |table: &Table| table.owns(parent);
        self.change(&[parent], local, move |shared| {
            reply_empty(shared.unlink(parent, &name, false), reply)
        });
    }

    fn write(
        &mut self,
        _request: &Request,
        ino: u64,
        handle: u64,
        offset: i64,
        data: &[u8],
        write_flags: u32,
        flags: i32,
        _lock_owner: Option<u64>,
        reply: ReplyWrite,
    ) {
        let _timed = self.ops.time(22);
        let from_cache = write_flags & fuser::consts::FUSE_WRITE_CACHE != 0;
        let mut table = self.shared.table();
        // With the kernel's writeback cache only the kernel knows where the file ends.
        let append = flags & libc::O_APPEND != 0 && !self.writeback;
        // What the kernel answered already is kept while it may still be saved.
        let taken = match from_cache {
            true if self.shared.read_only() => Err(libc::EROFS),
            true => Ok(()),
            false => self.shared.takes_changes(),
        };
        let taken = taken.and_then(|()| table.is_of(ino, handle));
        let written = taken.and_then(|()| match (append, table.is_shared()) {
            (true, true) => table.append(ino, data),
            // The kernel's offset is the size it last knew, before what another writer appended.
            (true, false) => table
                .attr(ino)
                .and_then(|attr| table.write(ino, attr.size, data)),
            (false, _) => table.write(ino, offset as u64, data),
        });
        match written {
            Ok(()) => {
                if self.writeback && !from_cache {
                    table.touch(ino);
                }
                let file = (!from_cache).then_some(ino);
                self.shared
                    .finish_write(table, file, reply, data.len() as u32)
            }
            // The program was told that this is written: its fsync or close fails instead, and the
            // file is named as not saved, unless the whole workspace was.
            Err(code)
                if from_cache && table.is_of(ino, handle).is_ok() && table.attr(ino).is_ok() =>
            {
                if self.shared.read_only() {
                    // The kernel tells the first close only, which may be of a child process's copy.
                    table.note_refused(ino, code, Left::Whole);
                    return reply.error(code);
                }
                drop(table);
                self.shared.refuse_answered(ino, code);
                reply.written(data.len() as u32);
            }
            Err(code) => reply.error(code),
        }
    }
}

fn file_attr(attr: &Attr) -> FileAttr {
    let mtime = from_ns(attr.mtime_ns);
    let ctime = from_ns(attr.ctime_ns);

    FileAttr {
        ino: attr.ino,
        size: attr.size,
        blocks: attr.size.div_ceil(512),
        atime: from_ns(attr.atime_ns),
        mtime: mtime,
        ctime: ctime,
        crtime: ctime,
        kind: file_type(attr.kind),
        perm: attr.mode as u16,
        nlink: attr.nlink,
        uid: attr.uid,
        gid: attr.gid,
        rdev: 0,
        blksize: BLOCK_BYTES,
        flags: 0,
    }
}

fn file_type(kind: Kind) -> FileType {
    match kind {
        Kind::Dir => FileType::Directory,
        Kind::File => FileType::RegularFile,
        Kind::Symlink => FileType::Symlink,
        Kind::Fifo => FileType::NamedPipe,
        Kind::Socket => FileType::Socket,
        Kind::Whiteout => FileType::CharDevice,
    }
}

fn from_ns(nanos: i64) -> SystemTime {
    if nanos >= 0 {
        UNIX_EPOCH + Duration::from_nanos(nanos as u64)
    } else {
        UNIX_EPOCH - Duration::from_nanos(nanos.unsigned_abs())
    }
}

fn new_inode(kind: Kind, mode: u32, target: Option<&[u8]>) -> New {
    New {
        kind: kind,
        mode: mode,
        target: target.map(<[u8]>::to_vec),
    }
}

/// Inode 0 in an entry reply tells the kernel to remember that the name does not exist.
fn no_inode() -> Attr {
    Attr {
        ino: 0,
        kind: Kind::File,
        mode: 0,
        uid: 0,
        gid: 0,
        size: 0,
        nlink: 0,
        atime_ns: 0,
        mtime_ns: 0,
        ctime_ns: 0,
    }
}

/// Has the kernel write what it holds dirty on this mount, mapped pages included, to the mount
/// (syncfs on its root), so a lock given up leaves nothing behind for the next holder.
///
/// This asks the mount itself, and a request it has read cannot be interrupted. Killed then, the
/// thread that waits would keep `/dev/fuse` open, so the kernel would never end the mount and
/// answer it. So it waits in a thread with a file table of its own, which has nothing open.
pub fn write_back(root: &Path) -> Result<(), Errno> {
    let root = root.to_path_buf();
    let sync = std::thread::spawn(move || {
        unsafe {
            libc::syscall(
                libc::SYS_close_range,
                0,
                libc::c_uint::MAX,
                libc::CLOSE_RANGE_UNSHARE,
            );
        }
        let dir = std::fs::File::open(root)?;
        if crate::server::fault("hang-syncfs") {
            std::thread::sleep(Duration::from_secs(12));
        }
        match unsafe { libc::syncfs(std::os::fd::AsRawFd::as_raw_fd(&dir)) } {
            0 => Ok(()),
            _ => Err(std::io::Error::last_os_error()),
        }
    });

    sync.join()
        .map_err(|_| libc::EIO)?
        .map_err(|error| error.raw_os_error().unwrap_or(libc::EIO))
}

/// Locks a mutex, also one a panicked thread held.
fn lock<T>(mutex: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    mutex
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
}

fn reply_attr(shared: &Shared, result: Result<Attr, Errno>, reply: ReplyAttr) {
    match result {
        Ok(attr) => reply.attr(&ttl(shared), &file_attr(&attr)),
        Err(code) => reply.error(code),
    }
}

fn reply_empty(result: Result<(), Errno>, reply: ReplyEmpty) {
    match result {
        Ok(()) => reply.ok(),
        Err(code) => reply.error(code),
    }
}

/// Answers a lookup. Under the whole lease the kernel may keep a missing name as missing.
/// Answers an xattr call with `bytes`, or with their size when the caller asked for it (`size`
/// 0), or ERANGE when they do not fit.
fn reply_xattr(bytes: &[u8], size: u32, reply: ReplyXattr) {
    match size {
        0 => reply.size(bytes.len() as u32),
        size if bytes.len() > size as usize => reply.error(libc::ERANGE),
        _ => reply.data(bytes),
    }
}

fn reply_lookup(shared: &Shared, result: Result<Found, Errno>, reply: ReplyEntry) {
    match result {
        Err(NOT_LISTED) => reply.error(libc::ENOENT),
        Err(libc::ENOENT) if shared.works_ahead() => {
            reply.entry(&LEASE_TTL, &file_attr(&no_inode()), 0)
        }
        result => reply_entry(shared, result, reply),
    }
}

/// Answers a read from cached bytes read without holding the table. The answer goes out under
/// the table, and only while no cached data was dropped since `epoch`: a drop that comes after
/// it then tells the kernel to forget the answer, never the other way round. Hands the reply
/// back when the bytes may be stale.
fn reply_cached(
    shared: &Shared,
    located: &Located,
    epoch: u64,
    reply: ReplyData,
) -> Option<ReplyData> {
    let data = match located.read() {
        Ok(data) => data,
        Err(code) => {
            reply.error(code);
            return None;
        }
    };
    let table = shared.table();
    if table.data_epoch() != epoch {
        return Some(reply);
    }
    reply.data(&data);
    drop(table);

    None
}

fn reply_entry(shared: &Shared, result: Result<Found, Errno>, reply: ReplyEntry) {
    match result {
        Ok(found) => reply.entry(&ttl(shared), &file_attr(&found.attr), found.generation),
        Err(code) => reply.error(code),
    }
}

/// True when thread `tid` has a signal pending that it does not block. fuser answers
/// FUSE_INTERRUPT with ENOSYS, so a lock that waits looks for the signal itself.
fn signalled(tid: u32) -> bool {
    let Ok(status) = std::fs::read_to_string(format!("/proc/{tid}/status")) else {
        return false;
    };
    let mask = |name: &str| {
        let line = status.lines().find_map(|line| line.strip_prefix(name));
        line.and_then(|hex| u64::from_str_radix(hex.trim(), 16).ok())
            .unwrap_or(0)
    };

    (mask("SigPnd:") | mask("ShdPnd:")) & !mask("SigBlk:") != 0
}

fn to_ns(time: SystemTime) -> i64 {
    match time.duration_since(UNIX_EPOCH) {
        Ok(after) => after.as_nanos() as i64,
        Err(before) => -(before.duration().as_nanos() as i64),
    }
}

/// How long the kernel may trust an answer: a day while this mount is the only writer.
fn ttl(shared: &Shared) -> Duration {
    match shared.works_ahead() {
        true => LEASE_TTL,
        false => SHARED_TTL,
    }
}

fn work(shared: &Shared, queue: &Mutex<Receiver<Job>>) {
    loop {
        let job = lock(queue).recv();
        match job {
            Ok(Job::Run(run)) => run(shared),
            Ok(Job::Read {
                ino,
                offset,
                size,
                reply,
            }) => match shared.read(ino, offset, size) {
                Ok(data) => {
                    reply.data(&data);
                    let ahead = shared.table().ahead(ino, offset, size);
                    if let Some((start, end)) = ahead {
                        shared.read_ahead(ino, start, end);
                    }
                }
                Err(code) => reply.error(code),
            },
            Ok(Job::Sync {
                durable,
                handle,
                ino,
                reply,
            }) => {
                let shipped = shared.ship(durable);
                let dropped = match durable {
                    true => shared.table().dropped_unheard(ino, handle),
                    false => shared.table().dropped(ino, handle),
                };
                match (shipped, dropped) {
                    (_, Some(code)) => reply.error(code),
                    (Ok(()), None) => reply.ok(),
                    (Err(_), None) if shared.lost() => reply.error(libc::EIO),
                    (Err(_), None) => reply.error(shared.no_answer()),
                }
            }
            Err(_) => return,
        }
    }
}
