//! Everything the FUSE thread and the background threads share: the table, the connection and
//! the queue of changes on their way to the server.
//!
//! Under the whole lease the table works ahead of the server and `ship` catches the server up.
//! In shared mode a namespace change goes to the server first (`create`, `link`, `rename`,
//! `set_attr`, `unlink` here), file data is shipped on fsync, on close and at the tick, and
//! `pull` takes in what other clients did. Inside a directory this mount delegates, the table
//! works ahead again: a change there is shipped like one made under the whole lease, and
//! when another mount wants the directory, `give_up` ships everything and releases it.
//!
//! A commit the server refuses for good, such as one over the disk's limit, is refused whole. Then
//! `sort_out` has the queue go out again, each change with the inodes it was made on, and the server
//! takes every change that still means what it meant (`server/each.rs`). What it does not take is
//! named at once (`note_refusals`). Meanwhile the table does not work ahead, and `mend` loads it from
//! the server once the queue is empty.

use crate::client::link::{Link, Stats, Target};
use crate::client::record::Record;
use crate::client::table::{
    Change, Errno, Found, Item, Left, NO_NUMBERS, NOT_LISTED, NewInode, Stale, Table, Xattrs,
    now_ns,
};
use crate::proto::{
    Attr, FileLock, HOLD, Ino, Kind, Lease, MAX_COMMIT_BYTES, MAX_EACH_OPS, MAX_READ_BYTES, Node,
    Op, ROOT_INO, Request, Response, Restored, UNKNOWN, Usage, Was, read_claims, unix_now,
};
use anyhow::{Context, anyhow, bail};
use fuser::ReplyWrite;
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};
use std::fs::File;
use std::ops::{Deref, DerefMut};
use std::os::unix::fs::FileExt;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::mpsc::Sender;
use std::sync::{Arc, Condvar, Mutex, MutexGuard, OnceLock};
use std::time::{Duration, Instant};

/// Chunks one read-ahead exchange brings, so reads that miss meanwhile wait for little.
const AHEAD_CHUNKS: usize = 2;
/// How much of a read's answer goes into the cache under one hold of the table.
const FILL_SLICE: usize = 256 << 10;
/// A commit is sent once it holds this much, so a read never waits long behind one.
const COMMIT_BYTES: usize = 16 << 20;
const COMMIT_OPS: usize = MAX_EACH_OPS;
/// How many lost changes a mount that lost its lease lists one by one.
const LOST_LINES: usize = 200;
/// How many of them `file-system session` and `file-system status` tell.
const TOLD_LINES: usize = 20;
/// How long `file-system status` waits for a ship to let go of the changes it names.
const NAMES_WAIT: Duration = Duration::from_millis(100);
/// With less room than this on the disk, an empty file opened only to write goes past the kernel's
/// writeback cache, so its writes hear that the disk is full.
const TIGHT_BYTES: i64 = 64 << 20;
const META_BYTES: usize = 96;
/// Inodes asked for in one `Nodes` request; the server takes up to 50,000.
const NODES_PER_REQUEST: usize = 20_000;
/// How long a mount waits between pulls while a `Notify` only says that others keep
/// committing, so a busy writer elsewhere does not turn every commit into a pull here.
const CATCH_UP_GAP: Duration = Duration::from_millis(20);
/// How many pulls a mount makes at most to stand at the seq a lock was granted at.
const CATCH_UP_PULLS: usize = 3;
/// How often a writer pulls when no `Notify` asked it to. The server takes these pulls as the
/// writer's sign of life, so this stays well under the server's grace of 5 s.
const PULL_INTERVAL: Duration = Duration::from_secs(1);
const PULL_TIMEOUT: Duration = Duration::from_secs(10);
/// How long `file-system status` waits for the server to say how this mount stands with it.
const CHECK_WAIT: Duration = Duration::from_secs(1);
const READ_TIMEOUT: Duration = Duration::from_secs(30);
/// An unlock of every byte of a file.
const UNLOCK_ALL: FileLock = FileLock {
    start: 0,
    end: u64::MAX,
    typ: libc::F_UNLCK,
    pid: 0,
};
/// With fewer inode numbers than this left the mount asks for more, before it runs out.
const FEW_NUMBERS: u64 = 1 << 14;
/// The first and the longest wait before a change that waits for another mount to give up a
/// delegation is sent again, and when the caller gets EAGAIN instead.
const RECALL_FIRST_NAP: Duration = Duration::from_millis(1);
const RECALL_LONGEST_NAP: Duration = Duration::from_millis(20);
const RECALL_TIMEOUT: Duration = Duration::from_secs(45);
/// How often a read-only mount pulls when no `Notify` asked it to, in case one was lost.
const READER_PULL_INTERVAL: Duration = Duration::from_secs(5);
const SHIP_INTERVAL: Duration = Duration::from_secs(1);
/// How much one read of `prefetch` asks for.
const PREFETCH_BYTES: u32 = MAX_READ_BYTES;
const TICK: Duration = Duration::from_millis(200);
const TOLD_TIMEOUT: Duration = Duration::from_secs(2);
/// How long a mount remembers a confirmed commit that nobody asked to have on disk, in case the server
/// loses it: its kernel and its uploads are faster than that.
const UNSYNCED_FOR: Duration = Duration::from_secs(60);
const USAGE_TIMEOUT: Duration = Duration::from_secs(2);
const WRITE_OP_BYTES: u64 = 4 << 20;

const _: () =
    assert!(COMMIT_BYTES + WRITE_OP_BYTES as usize + COMMIT_OPS * 1024 < MAX_COMMIT_BYTES);

pub struct Shared {
    /// Also the lock that puts every exchange which changes the disk or learns its state in
    /// one order: a ship, a namespace change in shared mode, a pull.
    backlog: Mutex<Backlog>,
    /// Set when the disk moved past what this mount has seen; pulled within `CATCH_UP_GAP`.
    behind: AtomicBool,
    /// Files that the next rename of puts in place only while the file there has this inode
    /// and ctime, see `arm`.
    armed: Mutex<HashMap<Ino, Armed>>,
    cache_dir: PathBuf,
    /// Set when the mount is going away.
    closing: Arc<AtomicBool>,
    /// How often `mend` gave the table another tree than the one a waiting call was made on.
    mends: AtomicU64,
    /// Dirty bytes taken from the table that the server has not confirmed yet.
    in_flight_bytes: AtomicU64,
    /// Files another writer is replacing on a condition, each until when at the latest: writes
    /// to them are answered once that is over (`Response::Pulled`). Changed under the table.
    held: Mutex<HashMap<Ino, Instant>>,
    /// Set while the disk is immutable, for a mount that may write otherwise, see `freeze`.
    frozen: AtomicBool,
    /// Set with the kernel's writeback cache, see `write_back_first`.
    kernel: OnceLock<KernelCache>,
    link: Mutex<Link>,
    /// The files and lock owners this mount may hold a lock for on the server, to give those
    /// up when the owner closes the file, and the open file each owner last locked through.
    locked: Mutex<HashMap<(Ino, u64), u64>>,
    /// Locks of released open files that the server may still hold. Every lock call gives
    /// them up first, so a lock asked after a close never meets one the close gave up.
    released: Mutex<Vec<(Ino, u64)>>,
    /// The checks `file-system status` asked for, and the latest one that a pull answered.
    checks: AtomicU64,
    checked: AtomicU64,
    /// Set when the lease was lost while changes had not reached the server.
    lost: AtomicBool,
    /// The latest files that were not saved while the mount went on, and how many there were.
    not_saved: Mutex<(VecDeque<String>, usize)>,
    /// Why the latest ship failed, empty when it did not.
    ship_error: Mutex<String>,
    /// The commits that the server confirmed and may not have on its disk yet: id, when, and what they
    /// changed.
    unsynced: Mutex<VecDeque<(u64, Instant, Vec<Ino>)>>,
    max_dirty_bytes: u64,
    /// What the kernel must forget. A thread of its own tells the kernel, because the kernel
    /// may make that wait for a request this mount has to answer first.
    notices: Sender<Stale>,
    /// Write replies held back while too much is waiting to be shipped, or while the file is
    /// `held`.
    parked: Mutex<Vec<Parked>>,
    pull_wanted: AtomicBool,
    /// True for a read-only mount and after the lease was lost.
    read_only: AtomicBool,
    /// Why the mount is read-only, for `file-system status`. Held while `read_only` and `lost`
    /// change.
    read_only_reason: Mutex<Option<String>>,
    /// The mount's extra connections, which only read file data (`--connections`).
    readers: Vec<Mutex<Link>>,
    /// Which extra connection a read waits for when none is free.
    reader_turn: AtomicUsize,
    /// Reads waiting for the connection. The shipper lets them go first between commits.
    readers_waiting: AtomicUsize,
    /// What this mount writes down for `file-system session`, see `keep_record`.
    record: OnceLock<Record>,
    reload_wanted: AtomicBool,
    /// The seq the link's table stands at, and the link's target, for `file-system status`.
    shown: (Arc<AtomicU64>, Target),
    ship_wanted: AtomicBool,
    pub stats: Arc<Stats>,
    table: Mutex<Table>,
    wake: Condvar,
    woken: Mutex<bool>,
    /// True under the whole lease. Mirrors the table for callers that do not hold it.
    works_ahead: AtomicBool,
}

/// The kernel's writeback cache, which has to be written to the mount before a flush the server
/// asks for: `asked` is the latest flush that `sync` was told of, `synced` the latest it did.
struct KernelCache {
    asked: AtomicU64,
    sync: Sender<u64>,
    synced: AtomicU64,
}

/// A write whose answer waits. `held` names its file when that is why.
struct Parked {
    held: Option<Ino>,
    reply: ReplyWrite,
    written: u32,
}

/// Changes taken from the table and not confirmed by the server yet, oldest first.
struct Backlog {
    /// The commit made from the front of `items` that the server has not confirmed. It is sent
    /// again unchanged, with the same id, until it is.
    built: Option<Built>,
    /// False while the server holds commits it did not have to make durable.
    durable: bool,
    /// The latest flush the server asked for that this mount has answered.
    flushed: u64,
    items: VecDeque<Item>,
    /// Set from a refusal over the disk's limit until `mend`.
    mending: bool,
    /// The table worked ahead when that began, and nothing since ended it.
    ahead_after: bool,
    /// While `mending`: the files that miss bytes on the server, as its latest answer said.
    short: HashSet<Ino>,
    /// While `mending`: why the latest change was refused, 0 before the first.
    cause: Errno,
    /// Set while `reload` sends what was made ahead, which may ask for a reload itself.
    reloading: bool,
    /// When `reload` may try that again after it failed.
    send_again: Option<Instant>,
    /// Commit ids count up from 1 for one mount.
    next_id: u64,
    /// Until when a commit is tried while the server is away. None: until it is back.
    until: Option<Instant>,
    /// The files that were dropped and not told yet, and why the first one was.
    refused: Vec<String>,
    refused_why: Errno,
    /// Delegations given up in the table whose release the server has not heard yet. The
    /// release goes with the first pull after everything in `items` is confirmed.
    releasing: Vec<Ino>,
}

impl Backlog {
    /// True while it holds more than access times, which nobody misses.
    fn has_unshipped(&self) -> bool {
        let built = self.built.iter().flat_map(|built| &built.ops);
        let queued = self.items.iter().map(|item| match item {
            Item::Meta(op, _) => Some(op),
            Item::Data { .. } => None,
        });
        let holds = built
            .map(Some)
            .chain(queued)
            .any(|op| !matches!(op, Some(Op::Accessed { .. })));

        holds || self.mending || !self.refused.is_empty()
    }

    fn refuse(&mut self, file: String, why: Errno) {
        if self.refused.is_empty() {
            self.refused_why = why;
        }
        self.refused.push(file);
    }

    /// Nothing is left to find out about a refusal.
    fn settled(&mut self) {
        self.mending = false;
        self.ahead_after = false;
        self.short.clear();
        self.cause = 0;
    }
}

/// One commit and what it covers: `done` whole items and the next data item up to `partial`.
struct Built {
    done: usize,
    id: u64,
    ops: Vec<Op>,
    partial: u64,
    /// For each op what it was made on, and the item it is of.
    was: Vec<Was>,
    of: Vec<usize>,
}

/// What `build_commit` made of the front of the queue. `unread` when the first item there is data
/// that the cache no longer gives.
#[derive(Default)]
struct Front {
    ops: Vec<Op>,
    done: usize,
    partial: u64,
    was: Vec<Was>,
    of: Vec<usize>,
    unread: bool,
}

/// What `arm` keeps of one file.
struct Armed {
    by: (u64, u32),
    expected: (Ino, i64),
}

/// What the server left out of a `CommitEach`, by place, and the files that miss bytes now.
struct Sorted {
    refused: Vec<(u32, Errno)>,
    short: Vec<Ino>,
}

/// Why a commit did not go through.
enum Failed {
    /// The connection: nobody knows whether the server applied it.
    Broken(anyhow::Error),
    /// The server said no, with a Linux errno.
    Refused(i32, String),
}

/// What the pages of one listing came to.
enum Listing {
    /// Every page showed the directory as it was at one seq, not older than the table.
    Agreed(Vec<(Vec<u8>, Node)>),
    /// The directory changed between two pages: list it again.
    Changed,
    /// The server answered from before the table's seq, or after a restore the table has not
    /// taken in: pull first.
    Behind,
}

/// The table while it is locked. A change made under it is on the record before anyone is
/// answered: letting go of a table with changes in it sets the mark.
pub struct Held<'a> {
    record: Option<&'a Record>,
    table: MutexGuard<'a, Table>,
}

impl Deref for Held<'_> {
    type Target = Table;

    fn deref(&self) -> &Table {
        &self.table
    }
}

impl DerefMut for Held<'_> {
    fn deref_mut(&mut self) -> &mut Table {
        &mut self.table
    }
}

impl Drop for Held<'_> {
    fn drop(&mut self) {
        if let Some(record) = self.record
            && self.table.has_unshipped()
        {
            record.hold();
        }
    }
}

/// True for a refusal that would be the same the next time. The others pass: the server has no room,
/// the disk is frozen or closing, another mount has to give something up, or this one lost its place.
fn is_final(code: Errno) -> bool {
    const PASSING: [Errno; 9] = [
        libc::EAGAIN,
        libc::EBUSY,
        libc::EIO,
        libc::EKEYEXPIRED,
        libc::ENOMEM,
        libc::ENOSPC,
        libc::EPROTO,
        libc::EROFS,
        libc::ESTALE,
    ];

    !PASSING.contains(&code)
}

/// What is left when the last ship fails.
struct Unshipped {
    bytes: u64,
    ops: usize,
}

impl Shared {
    pub fn new(
        table: Table,
        (link, readers): (Link, Vec<Link>),
        stats: Arc<Stats>,
        closing: Arc<AtomicBool>,
        (cache_dir, max_dirty_bytes): (PathBuf, u64),
        (read_only, frozen): (Option<String>, bool),
        notices: Sender<Stale>,
    ) -> Shared {
        let works_ahead = !table.is_shared();
        let shown = link.shown();

        Shared {
            backlog: Mutex::new(Backlog {
                built: None,
                durable: true,
                flushed: 0,
                items: VecDeque::new(),
                mending: false,
                ahead_after: false,
                short: HashSet::new(),
                next_id: 1,
                until: None,
                refused: Vec::new(),
                refused_why: 0,
                cause: 0,
                reloading: false,
                send_again: None,
                releasing: Vec::new(),
            }),
            behind: AtomicBool::new(false),
            armed: Mutex::new(HashMap::new()),
            cache_dir: cache_dir,
            closing: closing,
            mends: AtomicU64::new(0),
            in_flight_bytes: AtomicU64::new(0),
            held: Mutex::new(HashMap::new()),
            frozen: AtomicBool::new(frozen),
            kernel: OnceLock::new(),
            link: Mutex::new(link),
            locked: Mutex::new(HashMap::new()),
            released: Mutex::new(Vec::new()),
            checks: AtomicU64::new(0),
            checked: AtomicU64::new(0),
            lost: AtomicBool::new(false),
            not_saved: Mutex::default(),
            ship_error: Mutex::default(),
            unsynced: Mutex::default(),
            max_dirty_bytes: max_dirty_bytes,
            notices: notices,
            parked: Mutex::new(Vec::new()),
            pull_wanted: AtomicBool::new(false),
            read_only: AtomicBool::new(read_only.is_some()),
            read_only_reason: Mutex::new(read_only),
            readers: readers.into_iter().map(Mutex::new).collect(),
            reader_turn: AtomicUsize::new(0),
            readers_waiting: AtomicUsize::new(0),
            record: OnceLock::new(),
            reload_wanted: AtomicBool::new(false),
            shown: shown,
            ship_wanted: AtomicBool::new(false),
            stats: stats,
            table: Mutex::new(table),
            wake: Condvar::new(),
            woken: Mutex::new(false),
            works_ahead: AtomicBool::new(works_ahead),
        }
    }

    /// Makes the next rename of file `ino`, while `by` is open, a `replace` that expects `expected`, for
    /// `file-system replace`. `by` is the handle and the process.
    pub fn arm(&self, ino: Ino, by: (u64, u32), expected: (Ino, i64)) {
        let armed = Armed {
            by: by,
            expected: expected,
        };
        lock(&self.armed).insert(ino, armed);
    }

    /// False when no rename can be an armed one.
    pub fn is_armed(&self) -> bool {
        !lock(&self.armed).is_empty()
    }

    /// What the rename of `name` in `parent` by process `pid` expects in its place, None when it is a
    /// plain one. It holds for one rename. Fails when the name leads to another file than `pid` armed, or
    /// nobody can say to which. Waits for the server when the directory is not listed.
    pub fn take_armed(
        &self,
        parent: Ino,
        name: &[u8],
        pid: u32,
    ) -> Result<Option<(Ino, i64)>, Errno> {
        let ino = loop {
            self.list(parent)?;
            match self.table().child(parent, name) {
                Err(NOT_LISTED) => {}
                found => break found?,
            }
        };
        let mut armed = lock(&self.armed);
        // The kernel gives 0 for a process of another pid namespace.
        let another = |armed: &Armed| pid != 0 && armed.by.1 == pid;
        match armed.remove(&ino) {
            None if armed.values().any(another) => Err(libc::ECANCELED),
            found => Ok(found.map(|armed| armed.expected)),
        }
    }

    /// Ends the session with the server after the last ship.
    pub fn bye(&self) {
        lock(&self.link).bye();
    }

    /// Makes a file, directory or symlink. Without `exclusive`, a name that another client made
    /// first is opened instead of refused.
    pub fn create(
        &self,
        parent: Ino,
        name: &[u8],
        new: &NewInode,
        exclusive: bool,
    ) -> Result<Found, Errno> {
        let local = |table: &Table| table.owns(parent) && table.numbered().is_ok();
        let ahead = |table: &mut Table| table.create(parent, name, new, None);
        let mut backlog = match self.turn(&[(parent, name)], local, ahead) {
            Ok(backlog) => backlog,
            Err(done) => return done,
        };
        let op = Op::Create {
            parent: parent,
            name: name.to_vec(),
            ino: 0,
            kind: new.kind,
            mode: new.mode & 0o7777,
            uid: new.uid,
            gid: new.gid,
            target: new.target.map(<[u8]>::to_vec),
            mtime_ns: new.mtime_ns,
        };
        let made = match self.settle(&mut backlog, vec![op]) {
            Ok(created) => match created.first() {
                Some(ino) => self.applied(self.table().create(parent, name, new, Some(*ino))),
                None => {
                    self.reload(&mut backlog);
                    filled(self.table().lookup(parent, name))
                }
            },
            Err(libc::EEXIST) if !exclusive => {
                self.pull(&mut backlog, false);
                filled(self.table().lookup(parent, name))
            }
            Err(code) => Err(code),
        };
        self.catch_up(&mut backlog);

        made
    }

    /// Answers a write now, or later when too much is waiting to be shipped or when `file`, None
    /// for a write of the kernel's own cache, is held for another writer's edit. Holding the
    /// answer back is what slows the writer down.
    pub fn finish_write(&self, table: Held, file: Option<Ino>, reply: ReplyWrite, written: u32) {
        let waiting = table.unshipped_bytes() + self.in_flight_bytes.load(Ordering::Relaxed);
        let held = file.filter(|ino| self.holds(*ino));
        if waiting > self.max_dirty_bytes || held.is_some() {
            let parked = Parked {
                held: held,
                reply: reply,
                written: written,
            };
            lock(&self.parked).push(parked);
            drop(table);
            if held.is_none() {
                self.ship_soon();
            }
        } else {
            drop(table);
            if waiting > self.max_dirty_bytes / 2 {
                self.ship_soon();
            }
            reply.written(written);
        }
    }

    /// Sends what this mount still holds and returns once nothing is left. Until the caller drops
    /// what it gets nothing can change, so it may end the process. Fails when `wanted` says no.
    pub fn finish(&self, wanted: impl Fn() -> bool) -> anyhow::Result<impl Sized + '_> {
        let mut backlog = lock(&self.backlog);
        loop {
            if !wanted() {
                bail!("nobody waits for this any more");
            }
            let table = lock(&self.table);
            if !backlog.has_unshipped() && !table.has_unshipped() {
                if let Some(record) = self.record.get() {
                    record.settle();
                }
                return Ok((backlog, table));
            }
            drop(table);
            self.ship_all(&mut backlog, false)?;
        }
    }

    /// Has this mount write down in `record` when it holds changes and what it lost.
    pub fn keep_record(&self, record: Record) {
        let _ = self.record.set(record);
    }

    /// Ends the mount of a disk that was deleted and made again: whatever it still showed or sent
    /// would be of another disk. What it held is written down as lost before.
    fn end(&self, backlog: &mut Backlog) {
        let table = lock(&self.table);
        if backlog.has_unshipped() || (table.has_unshipped() && !self.read_only()) {
            // Written since the look before: the next pull comes back here.
            return self.pull_soon();
        }
        if let Some(record) = self.record.get() {
            record.settle();
        }
        eprintln!(
            "file-system: the disk was deleted and made again, this mount of the old one ends"
        );
        self.leave();
        std::process::exit(1);
    }

    /// What a mount that ends without unmounting leaves tidy: its lease and its cache.
    pub fn leave(&self) {
        if let Ok(mut link) = self.link.try_lock() {
            link.bye();
        }
        let _ = std::fs::remove_dir_all(&self.cache_dir);
    }

    /// Clears the mark when the server has everything.
    pub fn note_sent(&self) {
        let backlog = lock(&self.backlog);
        let table = lock(&self.table);
        if let Some(record) = self.record.get()
            && !backlog.has_unshipped()
            && !table.has_unshipped()
        {
            record.settle();
        }
    }

    /// The directories this mount changes alone, with their paths, for `file-system delegations`.
    pub fn delegated(&self) -> Vec<(Ino, String)> {
        let table = self.table();
        let mut held: Vec<(Ino, String)> = table
            .delegations()
            .into_iter()
            .map(|dir| (dir, table.path(dir)))
            .collect();
        held.sort();

        held
    }

    /// Drops what the mount cached of file data and tells the kernel to drop its copies of
    /// every inode, for `file-system invalidate`. What is not shipped yet is shipped first and
    /// kept. In shared mode the table is loaded again from the server; under the whole lease it is
    /// the truth already. Returns how many inodes the kernel was told about.
    pub fn invalidate(&self) -> anyhow::Result<usize> {
        let mut backlog = lock(&self.backlog);
        if !self.read_only() {
            self.ship_all(&mut backlog, false)?;
        }
        if !self.works_ahead() {
            self.reload(&mut backlog);
            if self.reload_wanted.load(Ordering::Relaxed) {
                bail!("the server did not answer; try again");
            }
        }
        let stale = self.table().forget_cached();
        drop(backlog);
        let count = stale.len();
        self.notice(stale);

        Ok(count)
    }

    /// Wakes the background loop before its next tick.
    pub fn kick(&self) {
        *lock(&self.woken) = true;
        self.wake.notify_all();
    }

    /// Adds a hard link.
    pub fn link(&self, ino: Ino, parent: Ino, name: &[u8]) -> Result<Found, Errno> {
        self.table().attr(ino)?;
        let local = |table: &Table| table.owns(parent) && table.owns(ino);
        let ahead = |table: &mut Table| table.link(ino, parent, name, true);
        let mut backlog = match self.turn(&[(parent, name)], local, ahead) {
            Ok(backlog) => backlog,
            Err(done) => return done,
        };
        let op = Op::Link {
            parent: parent,
            name: name.to_vec(),
            ino: ino,
        };
        self.settle(&mut backlog, vec![op])?;
        let linked = self.applied(self.table().link(ino, parent, name, false));
        self.catch_up(&mut backlog);

        linked
    }

    /// Lists directory `dir` unless the table has it listed; of a listed one it loads the inodes
    /// it names that the table lacks, which a pull or reload names before it loads them. The
    /// pages are taken in while this
    /// mount holds the connection, so no pull's answer comes in between, and only when they
    /// all show the directory as it was at one seq not older than the table's: a pull later
    /// than that names every change the table has not taken in (Lean: `FileSystem.Lazy`).
    pub fn list(&self, dir: Ino) -> Result<(), Errno> {
        let whole = |table: Held| {
            Ok::<bool, Errno>(table.is_listed(dir)? && table.missing_in(&[dir]).is_empty())
        };
        // Without the connection, which a ship holds for as long as the server is away.
        if whole(self.table())? {
            return Ok(());
        }
        let give_up = Instant::now() + READ_TIMEOUT;
        loop {
            let mut link = lock(&self.link);
            if self.table().is_listed(dir)? {
                let missing = self.table().missing_in(&[dir]);
                self.fill(&mut link, missing);
                return Ok(());
            }
            let listing = read_listing(&mut link, dir, give_up);
            match listing.map_err(|code| code.unwrap_or_else(|| self.no_answer()))? {
                Listing::Agreed(listing) => {
                    let stale = self.table().take_listing(dir, listing)?;
                    drop(link);
                    self.notice(stale);
                    return Ok(());
                }
                Listing::Changed => drop(link),
                Listing::Behind => {
                    drop(link);
                    self.pull(&mut lock(&self.backlog), false);
                }
            }
            if Instant::now() >= give_up {
                return Err(libc::EIO);
            }
        }
    }

    /// True when the lease was lost while changes had not reached the server.
    pub fn lost(&self) -> bool {
        self.lost.load(Ordering::Relaxed)
    }

    /// The answer to an fsync that needs no server: an error once changes were lost with the lease, ok
    /// for a mount that only reads. A loss changes both flags under this lock.
    pub fn synced_as_is(&self) -> Option<Result<(), Errno>> {
        let _changing = lock(&self.read_only_reason);
        match (self.lost(), self.read_only()) {
            (true, _) => Some(Err(libc::EIO)),
            (false, true) => Some(Ok(())),
            (false, false) => None,
        }
    }

    /// Acts on a `Notify` from the server: pulls now when the server waits for this mount, and
    /// soon when the disk moved past what its table has seen.
    pub fn notified(&self, head_seq: u64, wanted: bool) {
        if wanted {
            self.pull_soon();
        } else if head_seq > lock(&self.link).seen() {
            self.behind.store(true, Ordering::Relaxed);
            self.kick();
        }
    }

    /// Reads `offset..offset + size` of a file, asking the server for what the cache lacks. One
    /// exchange also brings what is likely to be read next: the next chunks of a big file, or
    /// the small files that follow in the same directory.
    pub fn read(&self, ino: Ino, offset: u64, size: u32) -> Result<Vec<u8>, Errno> {
        loop {
            if let Some(data) = self.table().read_local(ino, offset, size)? {
                return Ok(data);
            }
            let link = match self.readers.is_empty() {
                true => {
                    self.readers_waiting.fetch_add(1, Ordering::Relaxed);
                    let link = lock(&self.link);
                    self.readers_waiting.fetch_sub(1, Ordering::Relaxed);
                    link
                }
                false => self.reader(),
            };
            let (plan, epoch) = {
                let table = self.table();

                (table.fetch_plan(ino, offset, size)?, table.data_epoch())
            };
            if !plan.is_empty() {
                self.fetch(link, plan, epoch, (ino, offset, offset + size as u64))?;
            }
        }
    }

    /// Fetches what a file read in order will want next, `start..end` of `ino`, while the
    /// kernel reads what is cached. Failures are left to the read that needs the bytes.
    /// With extra connections the chunks go out over all of them at once.
    pub fn read_ahead(&self, ino: Ino, start: u64, end: u64) {
        let plan = self.table().gaps_plan(ino, start, end);
        let groups: Vec<&[(Ino, u64, u32)]> = plan.chunks(AHEAD_CHUNKS).collect();
        let fetch_every = |links: usize, first: usize, link: &Mutex<Link>| {
            for chunks in groups.iter().skip(first).step_by(links) {
                let epoch = self.table().data_epoch();
                if self
                    .fetch(lock(link), chunks.to_vec(), epoch, (ino, start, start))
                    .is_err()
                {
                    return;
                }
            }
        };
        if self.readers.is_empty() {
            return fetch_every(1, 0, &self.link);
        }
        std::thread::scope(|scope| {
            for (first, link) in self.readers.iter().enumerate() {
                scope.spawn(move || fetch_every(self.readers.len(), first, link));
            }
        });
    }

    /// Times `rounds` round trips to the server, each a small `Nodes` request, for
    /// `file-system speed-test`.
    pub fn speed_test(&self, rounds: usize) -> anyhow::Result<Vec<Duration>> {
        let request = Request::Nodes {
            inos: vec![(ROOT_INO, false)],
        };
        let mut times = Vec::with_capacity(rounds);
        for _ in 0..rounds {
            let mut link = lock(&self.link);
            let started = Instant::now();
            link.call(&request, Some(started + READ_TIMEOUT))?;
            times.push(started.elapsed());
        }

        Ok(times)
    }

    /// Brings every file under `path`, a path on the disk, into the cache, for `file-system
    /// prefetch`: afterwards they read without the server, while the cache keeps them. Returns
    /// how many files and bytes it went through.
    pub fn prefetch(&self, path: &str) -> anyhow::Result<(u64, u64)> {
        let mut at = ROOT_INO;
        for name in path.split('/').filter(|name| !name.is_empty()) {
            self.list(at).map_err(errno_error)?;
            at = self
                .table()
                .child(at, name.as_bytes())
                .map_err(errno_error)?;
        }
        let (mut files, mut bytes) = (0, 0);
        let mut queue = VecDeque::from([at]);
        while let Some(ino) = queue.pop_front() {
            let attr = self.table().attr(ino).map_err(errno_error)?;
            match attr.kind {
                Kind::Dir => {
                    self.list(ino).map_err(errno_error)?;
                    let entries = self.table().entries(ino).map_err(errno_error)?;
                    let children = entries.into_iter().skip(2);
                    queue.extend(children.map(|(child, _, _)| child));
                }
                Kind::File => {
                    let mut offset = 0;
                    while offset < attr.size {
                        let read = self
                            .read(ino, offset, PREFETCH_BYTES)
                            .map_err(errno_error)?;
                        if read.is_empty() {
                            break;
                        }
                        offset += read.len() as u64;
                    }
                    files += 1;
                    bytes += offset;
                }
                Kind::Symlink | Kind::Fifo | Kind::Socket | Kind::Whiteout => {}
            }
        }

        Ok((files, bytes))
    }

    /// Takes, changes or drops the lock of `owner` on `range` of `ino`, asked through the open
    /// file `handle`, on the server, so it excludes the locks of every mount, or with `test`
    /// only asks what is in the way. Answers the lock in the way; a set that meets one is not
    /// taken. The locks of open files released before go first.
    pub fn file_lock(
        &self,
        ino: Ino,
        owner: u64,
        handle: u64,
        range: FileLock,
        test: bool,
    ) -> Result<Option<FileLock>, Errno> {
        self.give_up_released();

        self.lock_on_server(ino, owner, handle, range, test)
    }

    /// `file_lock` without the released locks. Before a lock goes or turns into a read lock,
    /// what this mount kept back reaches the server (the caller has the kernel hand over what
    /// it holds first), and so does a file the server does not know yet; once a lock is taken,
    /// the mount and the kernel drop what they cached that others changed before it was
    /// granted.
    fn lock_on_server(
        &self,
        ino: Ino,
        owner: u64,
        handle: u64,
        range: FileLock,
        test: bool,
    ) -> Result<Option<FileLock>, Errno> {
        if !test && range.typ != libc::F_WRLCK {
            self.ship(false).map_err(|_| self.no_answer())?;
        }
        let request = Request::Lock {
            ino: ino,
            owner: owner,
            lock: range,
            test: test,
        };
        let ask = || lock(&self.link).call(&request, Some(Instant::now() + READ_TIMEOUT));
        let mut answer = ask();
        if let Ok(Response::Error {
            code: libc::ENOENT, ..
        }) = answer
        {
            self.ship(false).map_err(|_| self.no_answer())?;
            answer = ask();
        }
        let (head_seq, conflict) = match answer {
            Ok(Response::Lock { head_seq, conflict }) => (head_seq, conflict),
            Ok(Response::Error { code, .. }) => return Err(code),
            _ => return Err(self.no_answer()),
        };
        let whole = range.start == 0 && range.end >= i64::MAX as u64;
        match range.typ {
            _ if test || conflict.is_some() => {}
            libc::F_UNLCK if whole => drop(lock(&self.locked).remove(&(ino, owner))),
            libc::F_UNLCK => {}
            _ => drop(lock(&self.locked).insert((ino, owner), handle)),
        }
        if !test && conflict.is_none() && range.typ != libc::F_UNLCK {
            let mut backlog = lock(&self.backlog);
            for _ in 0..CATCH_UP_PULLS {
                if lock(&self.link).seen() >= head_seq {
                    break;
                }
                self.pull(&mut backlog, false);
            }
            drop(backlog);
            self.told();
        }

        Ok(conflict)
    }

    /// Gives up every lock `owner` may hold on `ino`, as a close does. A failure leaves them to
    /// the server, which drops them with the mount.
    pub fn drop_locks(&self, ino: Ino, owner: u64) {
        let _ = self.file_lock(ino, owner, 0, UNLOCK_ALL, false);
    }

    /// Gives up the locks `release_locks` set aside. It holds them while it does, so a lock
    /// call that comes later waits for them.
    pub fn give_up_released(&self) {
        let mut released = lock(&self.released);
        for (ino, owner) in released.drain(..) {
            let _ = self.lock_on_server(ino, owner, 0, UNLOCK_ALL, false);
        }
    }

    /// Sets aside the locks on `ino` taken through the open file `handle`, for
    /// `give_up_released`: an open file description (OFD) lock and a flock belong to the open
    /// file, and only its release tells the mount it closed. False when there are none.
    pub fn release_locks(&self, ino: Ino, handle: u64) -> bool {
        let mut owners = Vec::new();
        lock(&self.locked).retain(|&(at, owner), through| {
            let mine = at == ino && *through == handle;
            if mine {
                owners.push((ino, owner));
            }

            !mine
        });
        let any = !owners.is_empty();
        lock(&self.released).extend(owners);

        any
    }

    /// An open file on `ino` is gone.
    pub fn closed(&self, ino: Ino, handle: u64) {
        // The kernel may have turned the rename down itself.
        lock(&self.armed).retain(|_, armed| armed.by.0 != handle);
        let stale = self.table().closed(ino, handle);
        self.notice(stale);
    }

    /// True when `owner` may hold a lock on `ino`.
    pub fn may_lock(&self, ino: Ino, owner: u64) -> bool {
        lock(&self.locked).contains_key(&(ino, owner))
    }

    /// Sets the extended attribute `name` of an inode, or removes it with None, on the server
    /// first in shared mode, as `set_attr` does with a mode.
    pub fn set_xattr(
        &self,
        ino: Ino,
        name: &[u8],
        value: Option<&[u8]>,
        flags: u32,
    ) -> Result<(), Errno> {
        self.xattrs(ino)?;
        let ahead = |table: &mut Table| table.set_xattr(ino, name, value, flags, true);
        let mut backlog = match self.turn(&[], |_| false, ahead) {
            Ok(backlog) => backlog,
            Err(done) => return done,
        };
        let op = match value {
            Some(value) => Op::SetXattr {
                ino: ino,
                name: name.to_vec(),
                value: value.to_vec(),
                flags: flags,
            },
            None => Op::RemoveXattr {
                ino: ino,
                name: name.to_vec(),
            },
        };
        self.settle(&mut backlog, vec![op])?;
        let _ = self.applied(self.table().set_xattr(ino, name, value, flags, false));
        self.catch_up(&mut backlog);

        Ok(())
    }

    /// What the disk holds and the most it may hold, for `statfs`: from the server, or as far as this
    /// mount knows while the connection is busy or the server does not answer.
    pub fn usage(&self) -> Usage {
        let asked = self.link.try_lock().ok().map(|mut link| {
            let deadline = Some(Instant::now() + USAGE_TIMEOUT);

            link.call(&Request::Usage, deadline)
        });
        match asked {
            Some(Ok(Response::Usage(usage))) => usage,
            _ => self.table().room(),
        }
    }

    /// The extended attributes of an inode, fetched from the server the first time.
    pub fn xattrs(&self, ino: Ino) -> Result<Xattrs, Errno> {
        if let Some(xattrs) = self.table().xattrs(ino)? {
            return Ok(xattrs.clone());
        }
        let request = Request::Xattrs { ino: ino };
        let answer = lock(&self.link).call(&request, Some(Instant::now() + READ_TIMEOUT));
        let xattrs: Xattrs = match answer {
            Ok(Response::Xattrs { xattrs }) => xattrs.into_iter().collect(),
            Ok(Response::Error { code, .. }) => return Err(code),
            _ => return Err(self.no_answer()),
        };
        self.table().load_xattrs(ino, xattrs.clone());

        Ok(xattrs)
    }

    /// What the mount is doing, for `file-system status`. A mount that was paused or cut off does
    /// not know yet that another took its place, so the server is asked first, see `check`. Nothing
    /// here waits for the link, which a request holds until the server is back.
    pub fn status(&self) -> serde_json::Value {
        let checked = self.check();
        let (read_only, reason, lost) = {
            let reason = lock(&self.read_only_reason);
            (self.read_only(), reason.clone(), self.lost())
        };
        let lease = match (read_only, self.works_ahead()) {
            (true, _) => Lease::ReadOnly,
            (false, true) => Lease::Whole,
            (false, false) => Lease::Shared,
        };
        let (seen, target) = &self.shown;
        let refused = target.refused().map(|(_, why)| why);
        let (not_saved, _) = lock(&self.not_saved).clone();
        let unsaved = self.unsaved();
        let (loaded, unshipped, delegations) = {
            let table = self.table();
            (
                table.inode_count(),
                table.unshipped_bytes(),
                table.delegations().len(),
            )
        };
        let stats = &self.stats;
        let count = |counter: &AtomicU64| counter.load(Ordering::Relaxed);

        serde_json::json!({
            "lease": lease_name(lease),
            "read_only": read_only,
            "read_only_reason": reason,
            "frozen": self.frozen(),
            "lost": lost,
            "checked": checked,
            "ended": target.ended(),
            "refused": refused,
            "ship_error": Some(lock(&self.ship_error).clone()).filter(|error| !error.is_empty()),
            "unsaved": unsaved,
            "not_saved": not_saved,
            "token_refused": target.refused_token(),
            "seen_seq": seen.load(Ordering::Relaxed),
            "delegations": delegations,
            "loaded_inodes": loaded,
            "unshipped_bytes": unshipped + self.in_flight_bytes.load(Ordering::Relaxed),
            "round_trips": count(&stats.round_trips),
            "bytes_fetched": count(&stats.bytes_fetched),
            "bytes_shipped": count(&stats.bytes_shipped),
            "cache_hits": count(&stats.cache_hits),
            "cache_misses": count(&stats.cache_misses),
            "reconnects": count(&stats.reconnects),
        })
    }

    /// Uses `token` from now on, for `file-system update-token`. It must be for this disk and for
    /// the session the mount works under. A writable
    /// mount first ships what it kept back, as the switch gives its lease up. With a read-only
    /// token it turns read-only; a mount that is read-only stays so.
    pub fn update_token(&self, token: String) -> anyhow::Result<()> {
        let claims = read_claims(&token).context("that is no file-system token")?;
        lock(&self.link).check_session(&token)?;
        if claims.exp <= unix_now() {
            bail!("the token has expired");
        }
        let mut backlog = lock(&self.backlog);
        if !self.read_only() {
            self.ship_all(&mut backlog, true)?;
        }
        let to_read_only = !claims.write && !self.read_only();
        if to_read_only {
            let mut table = self.table();
            table.set_shared(true);
            table.forget_delegations();
            self.works_ahead.store(false, Ordering::Relaxed);
        }
        {
            let mut link = lock(&self.link);
            link.update_token(token);
            if to_read_only {
                link.set_lease(Lease::ReadOnly);
                link.set_delegated(Vec::new());
                let mut reason = lock(&self.read_only_reason);
                self.read_only.store(true, Ordering::Relaxed);
                *reason = Some("the token is read-only".to_string());
            }
        }
        self.pull(&mut backlog, false);
        if to_read_only {
            eprintln!("file-system: the token is read-only now, so is the mount");
        }

        Ok(())
    }

    /// What a program gets for a change this mount does not take now: it may only read, or the
    /// server refuses it, so that nothing is answered that may never be saved. A token that only
    /// expired is no reason: whoever gave it gives the next one.
    pub fn takes_changes(&self) -> Result<(), Errno> {
        if self.read_only() || self.frozen() {
            return Err(libc::EROFS);
        }
        match self.shown.1.refused() {
            Some((code, _)) if !self.shown.1.expired() => Err(code),
            _ => Ok(()),
        }
    }

    /// True while the disk is immutable and this mount could write otherwise.
    fn frozen(&self) -> bool {
        self.frozen.load(Ordering::Relaxed)
    }

    /// Why the server does not take this mount now.
    pub fn refused(&self) -> Option<String> {
        self.shown.1.refused().map(|(_, why)| why)
    }

    /// What a program gets when the server did not do what it needs: why it refuses this mount or
    /// every change, else EIO.
    pub fn no_answer(&self) -> Errno {
        match self.shown.1.refused() {
            Some((code, _)) => code,
            None if self.frozen() => libc::EROFS,
            None => libc::EIO,
        }
    }

    /// The first files with changes the server does not have, for a message.
    fn unsaved(&self) -> Vec<String> {
        let give_up = Instant::now() + NAMES_WAIT;
        let backlog = loop {
            match self.backlog.try_lock() {
                Ok(backlog) => break Some(backlog),
                Err(_) if Instant::now() >= give_up => break None,
                Err(_) => std::thread::sleep(Duration::from_millis(1)),
            }
        };
        let table = lock(&self.table);
        let queued = backlog.iter().flat_map(|backlog| &backlog.items);
        let queued = queued.flat_map(|item| table.subjects(item));
        let mut files = Vec::new();
        for file in queued.chain(table.unsent()) {
            if files.len() == TOLD_LINES {
                break;
            }
            if !files.contains(&file) {
                files.push(file);
            }
        }

        files
    }

    /// The last word of a mount that ends: names what the server does not have, in the log and in a
    /// notice, and fails when that or an earlier refusal lost anything. Call after the last `ship`,
    /// with what it came to.
    pub fn account(&self, shipped: anyhow::Result<()>) -> anyhow::Result<()> {
        let holds = lock(&self.backlog).has_unshipped() || lock(&self.table).has_unshipped();
        if let Err(error) = shipped.as_ref().map_err(|error| format!("{error:#}"))
            && holds
        {
            let files = self.unsaved();
            for file in &files {
                eprintln!("file-system: not saved: {file}");
            }
            if let Some(record) = self.record.get() {
                record.lost(&format!(
                    "the mount ended and could not save what it held ({error}):\n{}",
                    names(&files)
                ));
                record.settle();
            }
            let left = self.unshipped();
            bail!(
                "NOT SHIPPED: {} bytes of file data and {} metadata changes were lost: {error}",
                left.bytes,
                left.ops
            );
        }
        if let Some(why) = self.shown.1.ended() {
            bail!("the mount lost its workspace: {why}");
        }
        let not_saved = lock(&self.not_saved).1;
        if not_saved > 0 {
            bail!("the last changes of {not_saved} files were not saved; they are listed above");
        }

        Ok(())
    }

    /// True while this mount holds changes and only lacks a token to send them with, which its token
    /// file or its command may still give it.
    pub fn awaits_token(&self) -> bool {
        let target = &self.shown.1;

        target.expired()
            && target.renewable()
            && (lock(&self.backlog).has_unshipped() || lock(&self.table).has_unshipped())
    }

    /// The handle of the next open file or directory: the kernel names it in each later call on
    /// that open file, and in its release.
    pub fn handle(&self) -> u64 {
        self.table().handle()
    }

    /// True when the disk is nearly full.
    pub fn tight(&self) -> bool {
        self.table().tight(TIGHT_BYTES)
    }

    /// Notes that a write the kernel answered already could not be taken: it is told as a loss.
    pub fn refuse_answered(&self, ino: Ino, code: Errno) {
        self.table().refuse_answered(ino, code);
    }

    /// True for a read-only mount and after the lease was lost.
    pub fn read_only(&self) -> bool {
        self.read_only.load(Ordering::Relaxed)
    }

    /// Swaps what two entries name (`RENAME_EXCHANGE`), on the server first in shared mode.
    pub fn swap(
        &self,
        parent: Ino,
        name: &[u8],
        new_parent: Ino,
        new_name: &[u8],
    ) -> Result<(), Errno> {
        let local = |table: &Table| table.owns(parent) && table.owns(new_parent);
        let ahead = |table: &mut Table| table.swap(parent, name, new_parent, new_name, true);
        let mut backlog = match self.turn(&[(parent, name), (new_parent, new_name)], local, ahead) {
            Ok(backlog) => backlog,
            Err(done) => return done,
        };
        let op = Op::Exchange {
            parent: parent,
            name: name.to_vec(),
            new_parent: new_parent,
            new_name: new_name.to_vec(),
        };
        self.settle(&mut backlog, vec![op])?;
        let _ = self.applied(self.table().swap(parent, name, new_parent, new_name, false));
        self.catch_up(&mut backlog);

        Ok(())
    }

    /// Moves an entry, replacing what is at the destination unless `no_replace` is set, and
    /// with `whiteout` leaves that inode at the old name in the same commit (`RENAME_WHITEOUT`).
    /// In shared mode `no_replace` is checked against what this mount knows, not on the server.
    pub fn rename(
        &self,
        (parent, name): (Ino, &[u8]),
        (new_parent, new_name): (Ino, &[u8]),
        no_replace: bool,
        whiteout: Option<&NewInode>,
    ) -> Result<(), Errno> {
        let local = |table: &Table| table.owns(parent) && table.owns(new_parent);
        let ahead = |table: &mut Table| {
            whiteout.map_or(Ok(()), |_| table.numbered())?;
            table.rename(parent, name, new_parent, new_name, no_replace, true)?;
            if let Some(new) = whiteout {
                let found = table.create(parent, name, new, None)?;
                table.forget(found.attr.ino, 1);
            }

            Ok(())
        };
        let mut backlog = match self.turn(&[(parent, name), (new_parent, new_name)], local, ahead) {
            Ok(backlog) => backlog,
            Err(done) => return done,
        };
        if no_replace && self.table().names(new_parent, new_name) {
            return Err(libc::EEXIST);
        }
        let mut ops = vec![Op::Rename {
            parent: parent,
            name: name.to_vec(),
            new_parent: new_parent,
            new_name: new_name.to_vec(),
        }];
        ops.extend(whiteout.map(|new| Op::Create {
            parent: parent,
            name: name.to_vec(),
            ino: 0,
            kind: new.kind,
            mode: new.mode & 0o7777,
            uid: new.uid,
            gid: new.gid,
            target: None,
            mtime_ns: new.mtime_ns,
        }));
        let created = self.settle(&mut backlog, ops)?;
        let _ = self.applied(
            self.table()
                .rename(parent, name, new_parent, new_name, false, false),
        );
        if let (Some(new), Some(ino)) = (whiteout, created.first()) {
            let mut table = self.table();
            if table.create(parent, name, new, Some(*ino)).is_ok() {
                table.forget(*ino, 1);
            }
        }
        self.catch_up(&mut backlog);

        Ok(())
    }

    /// Renames a file over another, only while the one there still is inode `ino` with ctime
    /// `ctime_ns` on the server, which checks that in the commit itself: ECANCELED when anyone
    /// wrote, renamed or deleted it since, through this mount, another one or the API. What
    /// this mount kept back is shipped first, so its own changes count too. Meanwhile the table
    /// does not work ahead, under the whole lease either, so no name changes here before the
    /// server has answered. Durable when it returns.
    pub fn replace(
        &self,
        (parent, name): (Ino, &[u8]),
        (new_parent, new_name): (Ino, &[u8]),
        (ino, ctime_ns): (Ino, i64),
    ) -> Result<(), Errno> {
        for dir in [parent, new_parent] {
            self.list(dir)?;
        }
        let mut backlog = lock(&self.backlog);
        if self.read_only() {
            return Err(libc::EROFS);
        }
        let request = |id, seen| Request::Replace {
            id: id,
            seen: seen,
            parent: parent,
            name: name.to_vec(),
            new_parent: new_parent,
            new_name: new_name.to_vec(),
            ino: ino,
            ctime_ns: ctime_ns,
        };
        let whole = || {
            let mut table = self.table();
            table.may_replace((parent, name), (new_parent, new_name), false)?;

            table.may_remove(new_parent, new_name)
        };
        let replaced = self.replace_shipped(&mut backlog, &[parent, new_parent], whole, request);
        if replaced.is_ok() {
            let mut table = self.table();
            let _ = self.applied(table.rename(parent, name, new_parent, new_name, false, false));
        }
        // While something is to be sorted out or loaded again the server is asked first. The pull
        // after that lets the table go on.
        if lock(&self.link).lease() == Lease::Whole && self.stands(&backlog) {
            self.table().set_shared(false);
            self.works_ahead.store(true, Ordering::Relaxed);
        }
        self.catch_up(&mut backlog);
        self.release_parked();

        replaced
    }

    /// The version of file `ino` on the server, its ctime, once the server has what this mount
    /// changed and this mount and its kernel have what others did before that version: what is
    /// read after this is that version or a later one. ESTALE when the file is gone; its name then
    /// leads to what is there now.
    pub fn version(&self, ino: Ino) -> Result<i64, Errno> {
        let mut backlog = lock(&self.backlog);
        if !self.read_only() {
            self.ship_all(&mut backlog, false)
                .map_err(|_| self.no_answer())?;
        }
        let mut give_up = Instant::now() + RECALL_TIMEOUT;
        let mut nap = RECALL_FIRST_NAP;
        let mut flush = 0;
        loop {
            let request = Request::Version {
                ino: ino,
                flush: flush,
            };
            let deadline = Some(Instant::now() + READ_TIMEOUT);
            let asked = lock(&self.link).call(&request, deadline);
            let (head_seq, nodes) = match asked.map_err(|_| self.no_answer())? {
                Response::Nodes {
                    head_seq, nodes, ..
                } => (head_seq, nodes),
                Response::Flushing { .. } if Instant::now() >= give_up => {
                    return Err(libc::EAGAIN);
                }
                Response::Flushing { flush: next } => {
                    flush = next;
                    self.pull(&mut backlog, false);
                    std::thread::sleep(nap);
                    nap = (nap * 2).min(RECALL_LONGEST_NAP);
                    continue;
                }
                Response::Error { code, .. } => return Err(code),
                _ => return Err(libc::EIO),
            };
            give_up = give_up.min(Instant::now() + READ_TIMEOUT);
            let Some(node) = nodes.into_iter().flatten().next() else {
                self.pull(&mut backlog, false);
                drop(backlog);
                self.told();
                return Err(libc::ESTALE);
            };
            if lock(&self.link).seen() < head_seq {
                self.pull(&mut backlog, false);
            }
            if lock(&self.link).seen() >= head_seq {
                drop(backlog);
                self.told();
                return Ok(node.attr.ctime_ns);
            }
            if Instant::now() >= give_up {
                return Err(libc::EIO);
            }
        }
    }

    /// Makes flushes for the server wait until `write_back` had the kernel write what it caches
    /// to this mount. Call once, for a mount with the kernel's writeback cache.
    pub fn write_back_first(
        self: &Arc<Self>,
        write_back: impl Fn() -> Result<(), Errno> + Send + 'static,
    ) {
        let (sync, flushes) = std::sync::mpsc::channel();
        let _ = self.kernel.set(KernelCache {
            asked: AtomicU64::new(0),
            sync: sync,
            synced: AtomicU64::new(0),
        });
        let shared = Arc::downgrade(self);
        std::thread::spawn(move || {
            for flush in flushes {
                let _ = write_back();
                let Some(shared) = shared.upgrade() else {
                    return;
                };
                if let Some(kernel) = shared.kernel.get() {
                    kernel.synced.fetch_max(flush, Ordering::SeqCst);
                }
                shared.pull_soon();
            }
        });
    }

    /// The background loop of every mount: ships about once a second or sooner when asked,
    /// and pulls when a `Notify` asks for it, a writer at least once a second.
    pub fn run(&self) {
        let mut shipped = Instant::now();
        let mut pulled = Instant::now();
        let mut nap = TICK;
        while !self.sleep(nap) {
            let ship = self.ship_wanted.swap(false, Ordering::Relaxed);
            if ship || shipped.elapsed() >= SHIP_INTERVAL {
                let _ = self.ship(false);
                shipped = Instant::now();
            }
            let every = match self.read_only() {
                true => READER_PULL_INTERVAL,
                false => PULL_INTERVAL,
            };
            let pull = self.pull_wanted.swap(false, Ordering::Relaxed)
                || self.reload_wanted.load(Ordering::Relaxed)
                || (self.behind.load(Ordering::Relaxed) && pulled.elapsed() >= CATCH_UP_GAP);
            if pull || pulled.elapsed() >= every {
                self.behind.store(false, Ordering::Relaxed);
                // A server that is away is waited for without the queue: `flush` and `down` ask it.
                let there = lock(&self.link).reach();
                if there {
                    self.pull(&mut lock(&self.backlog), false);
                }
                if there && self.works_ahead() {
                    let _ = self.ask_numbers(FEW_NUMBERS);
                }
                pulled = Instant::now();
            }
            if !lock(&self.held).is_empty() {
                self.release_parked();
            }
            if self.record.get().is_some_and(Record::due) {
                self.note_sent();
            }
            nap = match self.behind.load(Ordering::Relaxed) {
                true => CATCH_UP_GAP.saturating_sub(pulled.elapsed()),
                false => TICK,
            };
        }
    }

    /// True while file data taken from the table is on its way and not confirmed yet.
    pub fn sending(&self) -> bool {
        self.in_flight_bytes.load(Ordering::Relaxed) > 0
    }

    /// Applies chmod, chown, truncate and utimens. In shared mode a change of file times alone
    /// is kept back like file data; anything else goes to the server first. A new size comes
    /// with a new time, and the server is told that time so every mount shows the same.
    pub fn set_attr(&self, ino: Ino, mut change: Change) -> Result<Attr, Errno> {
        self.table().attr(ino)?;
        let kept_back = change.mode.is_none()
            && change.uid.is_none()
            && change.gid.is_none()
            && change.size.is_none();
        if kept_back {
            self.takes_changes()?;
            return self.table().set_attr(ino, &change, false);
        }
        change.mtime_ns = change.mtime_ns.or(change.size.map(|_| now_ns()));
        let change = &change;
        let ahead = |table: &mut Table| table.set_attr(ino, change, false);
        let mut backlog = match self.turn(&[], |_| false, ahead) {
            Ok(backlog) => backlog,
            Err(done) => return done,
        };
        let op = Op::SetAttr {
            ino: ino,
            mode: change.mode,
            uid: change.uid,
            gid: change.gid,
            size: change.size,
            atime_ns: change.atime_ns,
            mtime_ns: change.mtime_ns,
        };
        self.settle(&mut backlog, vec![op])?;
        let attr = self.applied(self.table().set_attr(ino, change, true));
        self.catch_up(&mut backlog);

        attr
    }

    /// Sends everything that changed to the server. With `durable` it returns only when the
    /// server has it on stable storage. On failure the changes stay queued for the next call.
    /// Fails once the lease was lost with changes dropped, checked under the backlog, which a
    /// loss holds: an fsync queued before the loss must not succeed after it.
    pub fn ship(&self, durable: bool) -> anyhow::Result<()> {
        let mut backlog = lock(&self.backlog);
        if self.lost() {
            bail!("the lease was lost and changes of this mount were dropped");
        }
        if self.read_only() {
            return Ok(());
        }
        if self.frozen() && !backlog.has_unshipped() && !self.table().has_unshipped() {
            return Ok(());
        }
        let result = self.ship_all(&mut backlog, durable);
        if result.is_err() {
            self.lose_if_ended(&mut backlog);
        }
        let message = result.as_ref().err().map(|error| format!("{error:#}"));
        let message = message.unwrap_or_default();
        let before = std::mem::replace(&mut *lock(&self.ship_error), message.clone());
        if !message.is_empty() && before != message {
            eprintln!("file-system: ship failed, will retry: {message}");
        }
        drop(backlog);
        self.release_parked();

        result
    }

    /// Asks the background loop to ship now.
    pub fn ship_soon(&self) {
        self.ship_wanted.store(true, Ordering::Relaxed);
        self.kick();
    }

    pub fn table(&self) -> Held<'_> {
        Held {
            record: self.record.get(),
            table: lock(&self.table),
        }
    }

    /// Removes a name. `dir` tells `rmdir` from `unlink`.
    pub fn unlink(&self, parent: Ino, name: &[u8], dir: bool) -> Result<(), Errno> {
        let local = |table: &Table| table.owns(parent);
        let ahead = |table: &mut Table| table.unlink(parent, name, dir, true);
        let mut backlog = match self.turn(&[(parent, name)], local, ahead) {
            Ok(backlog) => backlog,
            Err(done) => return done,
        };
        let op = Op::Unlink {
            parent: parent,
            name: name.to_vec(),
        };
        self.settle(&mut backlog, vec![op])?;
        match self.table().unlink(parent, name, dir, false) {
            Ok(()) | Err(libc::ENOENT) => {}
            Err(_) => self.reload_soon(),
        }
        self.catch_up(&mut backlog);

        Ok(())
    }

    /// What the server never confirmed. Call after the last `ship`.
    fn unshipped(&self) -> Unshipped {
        let backlog = lock(&self.backlog);
        let queued = backlog
            .items
            .iter()
            .filter(|item| !matches!(item, Item::Data { .. }))
            .count();
        let built = backlog.built.as_ref().map_or(0, |built| built.ops.len());
        let ops = queued.max(built);

        Unshipped {
            bytes: self.in_flight_bytes.load(Ordering::Relaxed),
            ops: ops,
        }
    }

    /// True under the whole lease: a change is made in the table and shipped later.
    pub fn works_ahead(&self) -> bool {
        self.works_ahead.load(Ordering::Relaxed)
    }

    /// Passes on the result of making a change in the table that the server already took.
    /// When the table could not follow, it is reloaded from the server.
    fn applied<T>(&self, result: Result<T, Errno>) -> Result<T, Errno> {
        if result.is_err() {
            self.reload_soon();
        }

        result
    }

    /// Builds one commit from the front of the backlog. While it is sorted out, the bytes of files
    /// that miss some already are left out, up to where a file is emptied. It ends before bytes that
    /// the cache does not give.
    fn build_commit(&self, backlog: &Backlog) -> anyhow::Result<Front> {
        let mut front = Front::default();
        let mut bytes = 0;
        let mut short = backlog.short.clone();
        for (at, item) in backlog.items.iter().enumerate() {
            if bytes >= COMMIT_BYTES || front.ops.len() >= COMMIT_OPS {
                break;
            }
            match item {
                Item::Meta(op, was) => {
                    if let Op::SetAttr {
                        ino, size: Some(0), ..
                    } = op
                    {
                        short.remove(ino);
                    }
                    let size = META_BYTES + held_bytes(op);
                    if !front.ops.is_empty() && bytes + size > COMMIT_BYTES {
                        break;
                    }
                    bytes += size;
                    front.ops.push(op.clone());
                    front.was.push(*was);
                    front.of.push(at);
                }
                Item::Data { ino, .. } if short.contains(ino) => {}
                Item::Data {
                    ino,
                    slab,
                    start,
                    end,
                    append,
                    ..
                } => {
                    let pieces = (end - start).div_ceil(WRITE_OP_BYTES) as usize;
                    if *append
                        && !front.ops.is_empty()
                        && (bytes + (end - start) as usize > COMMIT_BYTES
                            || front.ops.len() + pieces > COMMIT_OPS)
                    {
                        break;
                    }
                    let shift = slab.unwrap_or(0);
                    let before = front.ops.len();
                    let file = match self.table().cached_file(*ino, slab.is_some()) {
                        Err(error) if is_short_of_room(&error) => {
                            return Err(error).context("reading the mount's cache");
                        }
                        file => file.ok(),
                    };
                    let mut cursor = *start;
                    let room = |front: &Front, bytes: usize| {
                        bytes < COMMIT_BYTES && front.ops.len() < COMMIT_OPS
                    };
                    while cursor < *end && (*append || room(&front, bytes)) {
                        let stop = (*end).min(cursor + WRITE_OP_BYTES);
                        let read =
                            |file: &Arc<File>| read_range(file, shift + cursor, shift + stop).ok();
                        let Some(data) = file.as_ref().and_then(read) else {
                            if *append {
                                front.ops.truncate(before);
                                front.was.truncate(before);
                                front.of.truncate(before);
                                cursor = *start;
                            }
                            front.unread = front.ops.is_empty() && front.done == 0;
                            front.partial = if cursor > *start { cursor } else { 0 };
                            return Ok(front);
                        };
                        bytes += data.len();
                        let op = match (data.is_empty(), *append) {
                            (true, _) => None,
                            (false, true) => Some(Op::Append {
                                ino: *ino,
                                data: data,
                            }),
                            (false, false) => Some(Op::Write {
                                ino: *ino,
                                offset: cursor,
                                data: data,
                            }),
                        };
                        if let Some(op) = op {
                            front.ops.push(op);
                            front.was.push(Was::default());
                            front.of.push(at);
                        }
                        cursor = stop;
                    }
                    if cursor < *end {
                        front.partial = cursor;
                        return Ok(front);
                    }
                }
            }
            front.done += 1;
        }

        Ok(front)
    }

    /// Pulls now when a change this mount just made showed that others committed before it,
    /// so what the caller does next sees their changes, as a lock file protocol expects. The
    /// link knows that even when the background loop took `pull_wanted` first.
    fn catch_up(&self, backlog: &mut Backlog) {
        let wanted = self.pull_wanted.swap(false, Ordering::Relaxed);
        if wanted || lock(&self.link).behind() {
            self.pull(backlog, false);
        }
    }

    /// Drops what a confirmed commit covered: `done` whole items and the next data item up to
    /// `partial`. Files it appended to are read from the server again where it did.
    fn confirm(&self, backlog: &mut Backlog, done: usize, partial: u64) {
        let mut confirmed = 0;
        let mut appended = Vec::new();
        let mut table = self.table();
        for item in backlog.items.drain(..done) {
            if let Item::Meta(
                Op::SetAttr {
                    ino,
                    mtime_ns: Some(mtime_ns),
                    ..
                },
                _,
            ) = item
            {
                table.sent_time(ino, mtime_ns);
            } else if let Item::Data {
                id,
                ino,
                start,
                end,
                append,
                ..
            } = item
            {
                confirmed += end - start;
                table.sent(ino, id, end);
                if append {
                    appended.push((ino, start));
                }
            }
        }
        if let Some(Item::Data { id, ino, start, .. }) = backlog.items.front_mut()
            && partial > *start
        {
            confirmed += partial - *start;
            table.sent(*ino, *id, partial);
            *start = partial;
        }
        drop(table);
        self.settle_appends(appended);
        self.in_flight_bytes.fetch_sub(confirmed, Ordering::Relaxed);
        self.release_parked();
    }

    /// Drops what the backlog holds for inodes a restore replaced, and the commit built from
    /// its front, which is built again from what is left. A file that is made in the backlog itself
    /// is none of them: the server has yet to hear of it.
    fn drop_replaced(&self, backlog: &mut Backlog, replaced: &mut HashSet<Ino>) {
        backlog.built = None;
        for item in &backlog.items {
            if let Item::Meta(Op::Create { ino, .. }, _) = item {
                replaced.remove(ino);
            }
        }
        let mut dropped = 0;
        let mut table = self.table();
        backlog.items.retain(|item| {
            let ino = match item {
                Item::Data { ino, .. } => Some(*ino),
                Item::Meta(op, _) => named_ino(op),
            };
            let keep = ino.is_none_or(|ino| !replaced.contains(&ino));
            if let (
                false,
                Item::Data {
                    id,
                    ino,
                    start,
                    end,
                    ..
                },
            ) = (keep, item)
            {
                dropped += end - start;
                table.sent(*ino, *id, *end);
            }

            keep
        });
        drop(table);
        self.in_flight_bytes.fetch_sub(dropped, Ordering::Relaxed);
        self.release_parked();
    }

    /// One commit round trip. Ok holds the inode numbers the server picked. Asks for a pull
    /// when the answer shows that other clients committed in between.
    fn exchange(&self, request: &Request, deadline: Option<Instant>) -> Result<Vec<Ino>, Failed> {
        self.exchange_each(request, deadline, &mut None)
    }

    /// `exchange`, also for a `CommitEach`: `each` then gets what was refused and the files that miss
    /// bytes.
    fn exchange_each(
        &self,
        request: &Request,
        deadline: Option<Instant>,
        each: &mut Option<Sorted>,
    ) -> Result<Vec<Ino>, Failed> {
        while self.readers_waiting.load(Ordering::Relaxed) > 0 {
            std::thread::sleep(Duration::from_micros(200));
        }
        let mut link = lock(&self.link);
        let answer = link.call(request, deadline);
        if let Ok(answer) = &answer {
            self.note_unsynced(request, answer);
        }
        match answer {
            Ok(Response::Committed {
                seq,
                created,
                delegated,
                inos,
                lost,
            }) => {
                if !lost.is_empty() {
                    self.edited_away(&lost);
                }
                if !link.follow(seq) {
                    self.pull_soon();
                }
                if !delegated.is_empty() || inos.is_some() {
                    let mut held = link.delegated().to_vec();
                    for dir in &delegated {
                        if !held.contains(dir) {
                            held.push(*dir);
                        }
                    }
                    link.set_delegated(held);
                    drop(link);
                    self.table().delegate(&delegated, inos);
                }

                Ok(created)
            }
            Ok(Response::CommittedEach {
                seq,
                refused,
                short,
                lost,
            }) => {
                if !lost.is_empty() {
                    self.edited_away(&lost);
                }
                if !link.follow(seq) {
                    self.pull_soon();
                }
                *each = Some(Sorted {
                    refused: refused,
                    short: short,
                });

                Ok(Vec::new())
            }
            Ok(Response::Error { code, message }) => {
                if code == libc::ESTALE {
                    self.pull_soon();
                }

                Err(Failed::Refused(code, message))
            }
            Ok(_) => Err(Failed::Broken(anyhow!(
                "the server answered a commit with something else"
            ))),
            Err(error) => Err(Failed::Broken(error)),
        }
    }

    /// Remembers what a confirmed commit changed until the server has it on its disk.
    fn note_unsynced(&self, request: &Request, answer: &Response) {
        let (id, ops, durable) = match request {
            Request::Commit {
                id, ops, durable, ..
            } => (*id, ops.as_slice(), *durable),
            Request::CommitEach { id, ops, .. } => (*id, ops.as_slice(), false),
            Request::Replace { id, .. } => (*id, &[][..], false),
            _ => return,
        };
        let made = match answer {
            Response::Committed { created, .. } => created.as_slice(),
            Response::CommittedEach { .. } => &[],
            _ => return,
        };
        let mut unsynced = lock(&self.unsynced);
        // An answer that the link made up (seq 0) does not say that anything was synced.
        if durable && matches!(answer, Response::Committed { seq: 1.., .. }) {
            return unsynced.clear();
        }
        let mut made = made.iter();
        let mut changed: Vec<Ino> = ops
            .iter()
            .flat_map(|op| match op {
                Op::Accessed { .. } => [0, 0],
                Op::Create { ino: 0, .. } => [made.next().copied().unwrap_or(0), 0],
                Op::Create { ino, .. } => [*ino, 0],
                Op::Unlink { parent, .. } => [*parent, 0],
                Op::Rename {
                    parent, new_parent, ..
                }
                | Op::Exchange {
                    parent, new_parent, ..
                } => [*parent, *new_parent],
                op => [named_ino(op).unwrap_or(0), 0],
            })
            .filter(|ino| *ino != 0)
            .collect();
        changed.sort_unstable();
        changed.dedup();
        while unsynced
            .front()
            .is_some_and(|(_, at, _)| at.elapsed() > UNSYNCED_FOR)
        {
            unsynced.pop_front();
        }
        unsynced.push_back((id, Instant::now(), changed));
    }

    /// The server's machine stopped before its latest commits were on its disk. What it had confirmed
    /// to this mount, after commit `kept`, is named, and an fsync of it fails. What the mount kept back
    /// was made on a tree that is gone: it loses its place.
    fn go_back(&self, backlog: &mut Backlog, kept: u64) {
        self.name_forgotten(kept);
        match self.read_only() {
            true => self.reload_soon(),
            false => self.lose_lease(
                backlog,
                "the server's machine stopped and lost its latest commits",
            ),
        }
    }

    /// Names what the commits of this mount after commit `kept` changed, which the server confirmed
    /// and lost.
    fn name_forgotten(&self, kept: u64) {
        let mut unsynced = lock(&self.unsynced);
        let kept = unsynced.partition_point(|(id, _, _)| *id <= kept);
        let gone = unsynced.drain(kept..);
        let gone: BTreeSet<Ino> = gone.flat_map(|(_, _, changed)| changed).collect();
        drop(unsynced);
        let mut table = self.table();
        let there = |ino: &Ino| table.attr(*ino).is_ok_and(|attr| attr.nlink > 0);
        let gone: Vec<Ino> = gone.into_iter().filter(there).collect();
        if gone.is_empty() {
            return;
        }
        let files = gone.iter().map(|ino| table.path(*ino)).collect();
        gone.into_iter().for_each(|ino| table.note_lost(ino));
        drop(table);
        self.tell_lost(
            "the server's machine stopped before they were on its disk",
            files,
        );
    }

    /// Fetches the nodes that listed directories name and the table lacks, as `(directory,
    /// inode)`, and fills them in. The caller holds the connection, so the answer is not older
    /// than the table unless the server went back, and then the table waits for a reload.
    fn fill(&self, link: &mut Link, missing: Vec<(Ino, Ino)>) {
        if missing.is_empty() {
            return;
        }
        let wanted: Vec<(Ino, bool)> = missing.iter().map(|(_, ino)| (*ino, false)).collect();
        let Some((head_seq, _, nodes)) = fetch_nodes(link, &wanted) else {
            return;
        };
        if head_seq < link.seen() {
            return;
        }
        let named = missing.into_iter().zip(nodes);
        let named = named.filter_map(|((dir, _), node)| Some((dir, node?)));
        self.table().take_named(named.collect());
    }

    /// Lists again the directories that came without their entries, while the caller holds the
    /// connection. One that changes between pages is left for its next use.
    fn relist(&self, link: &mut Link) {
        let give_up = Instant::now() + READ_TIMEOUT;
        let outdated = self.table().outdated();
        for dir in outdated {
            if let Ok(Listing::Agreed(listing)) = read_listing(link, dir, give_up) {
                let stale = self.table().take_listing(dir, listing);
                self.notice(stale.unwrap_or_default());
            }
        }
    }

    /// Acts on the lease the server says this mount has. The caller holds the backlog.
    fn follow_lease(&self, backlog: &mut Backlog, lease: Lease, recall: bool) {
        let mine = lock(&self.link).lease();
        match (mine, lease) {
            (Lease::Whole | Lease::Shared, Lease::Whole) if recall => self.share(backlog),
            (Lease::Shared | Lease::Whole, Lease::Whole)
                if !self.works_ahead() && self.stands(backlog) =>
            {
                self.work_ahead(backlog);
            }
            _ => {}
        }
    }

    /// True while the table shows the disk as the server has it but for what is in the queue: only
    /// then it may work ahead.
    fn stands(&self, backlog: &Backlog) -> bool {
        !self.reload_wanted.load(Ordering::Relaxed) && !backlog.mending && !backlog.reloading
    }

    /// Moves everything that changed from the table to the end of the backlog.
    fn gather(&self, backlog: &mut Backlog) {
        let (items, bytes) = self.table().take();
        self.in_flight_bytes.fetch_add(bytes, Ordering::Relaxed);
        backlog.items.extend(items);
    }

    /// Acts on a `Pulled` of a disk that is `frozen`, or no longer is. While it is, every change is
    /// refused when it is made. A change answered just before stays queued with the place it was
    /// made under, for when the disk thaws: then the mount joins again and either gets that place
    /// back or loses the change as anyone who was away does. One that holds nothing follows the disk
    /// meanwhile. False when the rest of the answer is not for this table.
    fn freeze(&self, backlog: &mut Backlog, link: &mut Link, frozen: bool) -> bool {
        self.frozen.store(frozen, Ordering::Relaxed);
        if !frozen {
            link.rejoin();
            self.pull_soon();
            return false;
        }
        let mut table = self.table();
        if backlog.has_unshipped() || table.has_unshipped() {
            return false;
        }
        backlog.items.clear();
        backlog.built = None;
        table.set_shared(true);
        table.forget_delegations();
        self.works_ahead.store(false, Ordering::Relaxed);
        link.set_delegated(Vec::new());
        link.set_lease(Lease::Shared);

        true
    }

    /// Gives up the delegations on `dirs`: a change inside goes to the server from now on,
    /// everything made so far is shipped, and the next pull releases them. False when the ship
    /// failed; the release then waits for a later one.
    fn give_up(&self, backlog: &mut Backlog, dirs: &[Ino]) -> bool {
        {
            let mut table = self.table();
            table.undelegate(dirs);
            let (items, bytes) = table.take();
            self.in_flight_bytes.fetch_add(bytes, Ordering::Relaxed);
            backlog.items.extend(items);
        }
        for dir in dirs {
            if !backlog.releasing.contains(dir) {
                backlog.releasing.push(*dir);
            }
        }
        let shipped = self.ship_backlog(backlog, false);
        self.release_parked();
        if let Err(error) = &shipped {
            eprintln!("file-system: could not send what is kept back yet, will retry: {error:#}");
        }

        shipped.is_ok()
    }

    /// Asks the server with a pull whether this mount still has its place, and acts on the answer.
    /// False when none came within `CHECK_WAIT`. A mount that lost changes never gets it back.
    fn check(&self) -> bool {
        let check = self.checks.fetch_add(1, Ordering::SeqCst) + 1;
        let give_up = Instant::now() + CHECK_WAIT;
        self.pull_soon();
        while !self.lost() && self.checked.load(Ordering::SeqCst) < check {
            if Instant::now() >= give_up {
                return false;
            }
            std::thread::sleep(Duration::from_millis(1));
        }

        true
    }

    /// `lose_lease` for a mount that holds changes and will never be let in again.
    fn lose_if_ended(&self, backlog: &mut Backlog) {
        let holds = backlog.has_unshipped() || self.table().has_unshipped();
        if holds && !self.read_only() && self.shown.1.ended().is_some() {
            self.lose_lease(backlog, "another writer took over");
        }
    }

    /// The server no longer counts this mount as the writer it thinks it is: it was silent for
    /// too long while someone else wanted to write, or the server restarted, or lost its latest commits,
    /// as `why` says. What it kept back was made on a tree that others have changed since, so it is
    /// dropped, listed in the log, and the mount turns read-only; fsync and the close of a file it
    /// dropped say EIO. A mount that kept nothing back just joins again.
    fn lose_lease(&self, backlog: &mut Backlog, why: &str) {
        self.take_refused(backlog);
        let lost: Vec<String> = {
            let mut table = self.table();
            let (items, _) = table.take();
            backlog.items.extend(items);
            backlog
                .items
                .retain(|item| !matches!(item, Item::Meta(Op::Accessed { .. }, _)));
            table.set_shared(true);
            table.forget_delegations();
            self.works_ahead.store(false, Ordering::Relaxed);
            let lost = backlog.items.iter().map(|item| table.describe(item));
            let lost = lost.collect();
            let dropped = backlog.items.iter().filter_map(|item| match item {
                Item::Data { ino, .. } | Item::Meta(Op::Create { ino, .. }, _) => Some(*ino),
                Item::Meta(op, _) => named_ino(op),
            });
            table.note_dropped(dropped);
            let made = backlog.items.iter().filter_map(|item| match item {
                Item::Meta(Op::Create { ino, .. }, _) => Some(*ino),
                _ => None,
            });
            let made: Vec<Ino> = made.collect();
            table.disown(&made);
            table.mend();
            for item in &backlog.items {
                if let Item::Data { id, ino, end, .. } = item {
                    table.sent(*ino, *id, *end);
                }
            }

            lost
        };
        backlog.items.clear();
        backlog.built = None;
        backlog.durable = true;
        backlog.releasing.clear();
        backlog.settled();
        self.tell_refused(backlog);
        self.in_flight_bytes.store(0, Ordering::Relaxed);
        let ended = self.shown.1.ended();
        let why = ended.unwrap_or_else(|| why.to_string());
        let mut link = lock(&self.link);
        link.set_delegated(Vec::new());
        link.rejoin();
        if lost.is_empty() {
            link.set_lease(Lease::Shared);
        } else {
            link.set_lease(Lease::ReadOnly);
            let mut reason = lock(&self.read_only_reason);
            self.read_only.store(true, Ordering::Relaxed);
            *reason = Some(format!(
                "the lease was lost while {} changes had not reached the server",
                lost.len()
            ));
            if let Some(record) = self.record.get() {
                record.lost(&format!(
                    "the workspace was cut off ({why}) and {} changes were not saved:\n{}",
                    lost.len(),
                    names(&lost)
                ));
            }
            self.lost.store(true, Ordering::Relaxed);
            drop(reason);
            eprintln!(
                "file-system: LEASE LOST: {why} while {} changes of this mount had \
                 not reached the server. They are dropped and the mount is now read-only:",
                lost.len()
            );
            for line in lost.iter().take(LOST_LINES) {
                eprintln!("file-system: lost: {line}");
            }
            if lost.len() > LOST_LINES {
                eprintln!("file-system: lost: and {} more", lost.len() - LOST_LINES);
            }
        }
        drop(link);
        // Told, so the mark is not to tell it again, unless something was written meanwhile.
        let table = lock(&self.table);
        if let Some(record) = self.record.get()
            && !table.has_unshipped()
        {
            record.settle();
        }
        drop(table);
        self.reload(backlog);
        self.release_parked();
    }

    /// Waits until the kernel was told everything queued so far, up to `TOLD_TIMEOUT`: the
    /// kernel may hold a call to forget a name until the mount answered a request that is
    /// itself waiting.
    fn told(&self) {
        let (done, told) = std::sync::mpsc::channel();
        self.notice(vec![Stale::Barrier(done)]);
        let _ = told.recv_timeout(TOLD_TIMEOUT);
    }

    /// Queues what the kernel must forget.
    fn notice(&self, stale: Vec<Stale>) {
        for entry in stale {
            let _ = self.notices.send(entry);
        }
    }

    /// Asks the server what other clients changed and which lease this mount has, and acts on
    /// both. With `release` it gives up the whole lease first. Delegations given up in the
    /// table are released once everything is confirmed. The caller holds the backlog, so no
    /// change of this mount is on its way while the table takes the answer in. When the
    /// server asks for a flush, for a snapshot, it ships everything and says so at once; when
    /// it recalls delegations, it gives them up. Returns true when it took in a restore this
    /// mount had not seen.
    fn pull(&self, backlog: &mut Backlog, release: bool) -> bool {
        let check = self.checks.load(Ordering::SeqCst);
        let mut restored = false;
        if self.reload_wanted.swap(false, Ordering::Relaxed) {
            restored = self.reload(backlog);
        }
        let released = match backlog.items.is_empty() && backlog.built.is_none() {
            true => std::mem::take(&mut backlog.releasing),
            false => Vec::new(),
        };
        let holding = self.table().holding();
        let mut link = lock(&self.link);
        let request = Request::Pull {
            since: link.seen(),
            release: release,
            flushed: backlog.flushed,
            released: released.clone(),
            holding: holding,
            rules: link.rules().to_vec(),
        };
        let response = link.call(&request, Some(Instant::now() + PULL_TIMEOUT));
        if let Some(back) = link.take_went_back() {
            drop(link);
            self.go_back(backlog, back);
            self.checked.fetch_max(check, Ordering::SeqCst);
            return restored;
        }
        if response.is_ok() && !released.is_empty() {
            let held = link
                .delegated()
                .iter()
                .filter(|dir| !released.contains(dir));
            let held = held.copied().collect();
            link.set_delegated(held);
        }
        let Ok(Response::Pulled {
            head_seq,
            lease,
            recall,
            changes,
            flush,
            recalled,
            held,
            usage,
            frozen,
            rules,
        }) = response
        else {
            drop(link);
            backlog.releasing.extend(released);
            self.lose_if_ended(backlog);
            if self.shown.1.replaced() {
                self.end(backlog);
            }
            return restored;
        };
        if !self.read_only() && (frozen || self.frozen()) {
            self.checked.fetch_max(check, Ordering::SeqCst);
            if !self.freeze(backlog, &mut link, frozen) {
                return restored;
            }
        }
        let lost = !self.read_only()
            && !frozen
            && matches!(
                (link.lease(), lease),
                (_, Lease::ReadOnly) | (Lease::Whole, Lease::Shared)
            );
        if lost {
            drop(link);
            self.lose_lease(backlog, "another writer took over");
            self.checked.fetch_max(check, Ordering::SeqCst);
            return restored;
        }
        self.checked.fetch_max(check, Ordering::SeqCst);
        let sent = backlog.items.is_empty() && backlog.built.is_none();
        self.table().note_usage(usage, sent);
        if link.rules() != rules {
            self.table().set_rules(&rules);
            link.set_rules(rules);
        }
        match changes {
            Some(changes) => {
                let (stale, missing) = self.table().adopt(changes);
                self.notice(stale);
                link.saw(head_seq);
                self.fill(&mut link, missing);
                self.relist(&mut link);
                drop(link);
            }
            None if self.works_ahead() => {
                link.saw(head_seq);
                drop(link);
            }
            // The queue goes with the seq it was made at, and then the table is loaded again.
            None if backlog.mending => drop(link),
            None => {
                drop(link);
                restored |= self.reload(backlog);
            }
        }
        self.hold(held);
        if !release && !frozen {
            self.follow_lease(backlog, lease, recall);
        }
        if let Some(flush) = flush.filter(|flush| *flush > backlog.flushed)
            && !self.read_only()
            && self.kernel_wrote(flush)
            && self.ship_all(backlog, false).is_ok()
        {
            backlog.flushed = flush;
            self.release_parked();
            restored |= self.pull(backlog, false);
        } else if !recalled.is_empty() && !self.read_only() && self.give_up(backlog, &recalled) {
            restored |= self.pull(backlog, false);
        }

        restored
    }

    /// Asks the background loop to pull now.
    fn pull_soon(&self) {
        self.pull_wanted.store(true, Ordering::Relaxed);
        self.kick();
    }

    /// Answers the parked writes that nothing holds back any more. When the server refuses the mount
    /// they fail: what they wait for will not happen.
    fn release_parked(&self) {
        let waiting = self.table().unshipped_bytes() + self.in_flight_bytes.load(Ordering::Relaxed);
        let refused = self.shown.1.refused().filter(|_| !self.shown.1.expired());
        let mut parked = lock(&self.parked);
        if let Some((code, _)) = refused {
            return parked.drain(..).for_each(|write| write.reply.error(code));
        }
        if waiting > self.max_dirty_bytes {
            return;
        }
        for write in std::mem::take(&mut *parked) {
            match write.held.is_some_and(|ino| self.holds(ino)) {
                true => parked.push(write),
                false => write.reply.written(write.written),
            }
        }
    }

    /// Says which files lost data because another writer replaced them while this mount was
    /// away. Their fsync and close say EIO.
    fn edited_away(&self, lost: &[Ino]) {
        let mut table = self.table();
        for ino in lost {
            let what = format!(
                "{}: another writer replaced it or a rule hid it, what was written before \
                 that is dropped",
                table.path(*ino)
            );
            eprintln!("file-system: lost: {what}");
            if let Some(record) = self.record.get() {
                record.lost(&what);
            }
        }
        table.note_dropped(lost.iter().copied());
    }

    /// Takes in which files other writers hold, from a `Pulled`, and answers the writes to the
    /// others.
    fn hold(&self, held: Vec<Ino>) {
        let until = Instant::now() + HOLD;
        {
            let _table = self.table();
            let held = held.into_iter().map(|ino| (ino, until));
            let before = std::mem::replace(&mut *lock(&self.held), held.collect());
            if before.is_empty() {
                return;
            }
        }
        self.release_parked();
    }

    fn holds(&self, ino: Ino) -> bool {
        let held = lock(&self.held);

        [ino, ROOT_INO]
            .iter()
            .filter_map(|ino| held.get(ino))
            .any(|until| Instant::now() < *until)
    }

    /// True when the mount has what the kernel cached before the server asked for `flush`. Has
    /// it written back otherwise, after which this mount pulls again.
    fn kernel_wrote(&self, flush: u64) -> bool {
        let Some(kernel) = self.kernel.get() else {
            return true;
        };
        if kernel.synced.load(Ordering::SeqCst) >= flush {
            return true;
        }
        if kernel.asked.fetch_max(flush, Ordering::SeqCst) < flush {
            let _ = kernel.sync.send(flush);
        }

        false
    }

    /// Loads everything the table holds again, when the server cannot say what changed since
    /// the last pull or the table no longer adds up. Returns true when that comes from a
    /// restore this mount had not seen; what it kept back for the files the restore replaced
    /// is then dropped. The caller holds the backlog. The answers are taken in while this
    /// mount holds the connection, and the table then stands at the seq of the first one.
    fn reload(&self, backlog: &mut Backlog) -> bool {
        let before = lock(&self.link).seen();
        if !backlog.reloading && !self.send_first(backlog) {
            self.reload_wanted.store(true, Ordering::Relaxed);
            return false;
        }
        let mut link = lock(&self.link);
        let seen = link.seen();
        let wanted = self.table().loaded();
        let Some((head_seq, restored, nodes)) = fetch_nodes(&mut link, &wanted) else {
            self.reload_wanted.store(true, Ordering::Relaxed);
            return false;
        };
        let nodes = nodes.into_iter().flatten().collect();
        let new = restored
            .as_ref()
            .is_some_and(|restored| restored.seq > before);
        let stale = match restored.filter(|restored| restored.seq > seen) {
            Some(restored) => {
                let (stale, mut replaced) = self.table().restore(nodes, restored.time_ns);
                self.drop_replaced(backlog, &mut replaced);
                let mending = match backlog.mending {
                    true => ", while refused changes were sorted out",
                    false => "",
                };
                eprintln!(
                    "file-system: the disk was restored at seq {}{mending}: {} files replaced",
                    restored.seq,
                    replaced.len()
                );
                stale
            }
            None => self.table().resync(nodes),
        };
        self.notice(stale);
        link.saw(head_seq);
        let missing = {
            let table = self.table();
            table.missing_in(&table.listed_dirs())
        };
        self.fill(&mut link, missing);
        self.relist(&mut link);

        new
    }

    /// Before a reload, which takes a file that the server does not have for a deleted one and drops
    /// what was written to it: the table makes nothing ahead any more, and what it holds is sent, so
    /// the server says what is lost. False when that failed.
    fn send_first(&self, backlog: &mut Backlog) -> bool {
        let held = {
            let mut table = self.table();
            let held = table.delegations();
            let made = |item: &Item| matches!(item, Item::Meta(Op::Create { .. }, _));
            let writes = table.has_unshipped() && !backlog.mending;
            if held.is_empty() && table.is_shared() && !writes && !backlog.items.iter().any(made) {
                return true;
            }
            table.set_shared(true);
            self.works_ahead.store(false, Ordering::Relaxed);
            held
        };
        let now = Instant::now();
        if backlog.send_again.is_some_and(|at| now < at) {
            return false;
        }
        backlog.reloading = true;
        let sent = self.give_up(backlog, &held);
        backlog.reloading = false;
        backlog.send_again = (!sent).then(|| Instant::now() + SHIP_INTERVAL);

        sent
    }

    /// Asks the background loop to load the whole tree again.
    fn reload_soon(&self) {
        self.reload_wanted.store(true, Ordering::Relaxed);
        self.kick();
    }

    /// Sends a namespace change, one op or several in one commit, to the server and waits for
    /// its answer: the errno for the caller, or the inode numbers the server picked. A change refused because the disk was
    /// restored meanwhile is sent once more onto the restored tree, unless it names an inode
    /// the restore replaced. A change that waits for another mount to give up a delegation is
    /// sent again until it goes through; meanwhile this mount pulls, so it gives up what
    /// others wait for and stays alive. A refused change catches up with what others did, as
    /// the caller does after applying one that went through. The caller holds the backlog.
    fn settle(&self, backlog: &mut Backlog, changes: Vec<Op>) -> Result<Vec<Ino>, Errno> {
        let give_up = Instant::now() + RECALL_TIMEOUT;
        let mut nap = RECALL_FIRST_NAP;
        let named = |table: &Table| changes.iter().map(|op| table.named_by(op)).collect();
        let meant: Vec<Was> = named(&self.table());
        let meant = (meant.as_slice(), self.mends.load(Ordering::SeqCst));
        let mut rejoined = false;
        let settled = loop {
            match self.settle_once(backlog, &changes, meant) {
                Err(libc::ESTALE) if self.pull(backlog, false) => {
                    let named = changes.first().and_then(named_ino);
                    match named.map(|ino| self.table().attr(ino)) {
                        Some(Err(code)) => break Err(code),
                        _ => break self.settle_once(backlog, &changes, meant),
                    }
                }
                Err(libc::ESTALE) if self.read_only() => break Err(libc::EROFS),
                // It lost its place, held nothing that is lost with that, and joined again.
                Err(libc::ESTALE) if !rejoined => rejoined = true,
                Err(libc::EAGAIN) if Instant::now() < give_up => {
                    self.pull(backlog, false);
                    std::thread::sleep(nap);
                    nap = (nap * 2).min(RECALL_LONGEST_NAP);
                }
                other => break other,
            }
        };
        if settled.is_err() {
            self.catch_up(backlog);
        }

        settled
    }

    /// One try of `settle`. What the backlog holds goes in the same commit, before the change,
    /// when it fits in one and makes no inode: the server applies a commit in order, all or
    /// nothing. When the server refuses that commit, the backlog goes alone and then the
    /// change, so the caller gets the errno of the change. When something in the backlog was refused
    /// for good meanwhile, the change goes only while its names lead where they did (`meant`, at
    /// `mends`), and no file that misses bytes takes another's place. When the connection breaks, the
    /// backlog is sent again under the same commit id without the change, which the server
    /// applies only if it did not have that id yet.
    fn settle_once(
        &self,
        backlog: &mut Backlog,
        changes: &[Op],
        (meant, mends): (&[Was], u64),
    ) -> Result<Vec<Ino>, Errno> {
        let mut front = self.build_commit(backlog).map_err(|_| libc::EIO)?;
        let fits = backlog.built.is_none()
            && !backlog.mending
            && front.done == backlog.items.len()
            && front.partial == 0
            && !front.ops.iter().any(|op| matches!(op, Op::Create { .. }));
        if !fits {
            if self.ship_backlog(backlog, false).is_err() {
                return Err(self.no_answer());
            }
            front = Front::default();
        }
        {
            let mut table = self.table();
            if let Some(code) = changes.iter().find_map(|op| table.never_was(op)) {
                return Err(code);
            }
            let moved = |(op, was): (&Op, &Was)| {
                let misses = was.heir != was.first && table.misses(was.heir);

                misses || table.named_by(op) != *was
            };
            if self.mends.load(Ordering::SeqCst) != mends && changes.iter().zip(meant).any(moved) {
                return Err(libc::EDQUOT);
            }
            for op in changes {
                match op {
                    Op::Unlink { parent, name } => table.may_remove(*parent, name)?,
                    Op::Rename {
                        new_parent,
                        new_name,
                        ..
                    } => table.may_remove(*new_parent, new_name)?,
                    _ => {}
                }
            }
            match changes.first() {
                Some(Op::Rename {
                    parent,
                    name,
                    new_parent,
                    new_name,
                }) => table.may_replace((*parent, name), (*new_parent, new_name), false)?,
                Some(Op::Exchange {
                    parent,
                    name,
                    new_parent,
                    new_name,
                }) => table.may_replace((*parent, name), (*new_parent, new_name), true)?,
                _ => {}
            }
        }
        let Front {
            mut ops,
            done,
            was,
            of,
            ..
        } = front;
        let id = backlog.next_id;
        ops.extend(changes.iter().cloned());
        let request = Request::Commit {
            id: id,
            seen: lock(&self.link).seen(),
            ops: ops,
            durable: false,
        };
        backlog.next_id += 1;
        backlog.durable = false;
        let result = self.exchange(&request, Some(Instant::now() + READ_TIMEOUT));
        let Request::Commit { mut ops, .. } = request else {
            return Err(libc::EIO);
        };
        ops.truncate(ops.len() - changes.len());
        match result {
            Ok(created) => {
                self.confirm(backlog, done, 0);
                Ok(created)
            }
            Err(Failed::Refused(..)) if done > 0 => match self.ship_backlog(backlog, false) {
                Ok(()) => self.settle_once(backlog, changes, (meant, mends)),
                Err(_) => Err(self.no_answer()),
            },
            Err(Failed::Refused(code, _)) => {
                self.pull_soon();
                Err(code)
            }
            Err(Failed::Broken(error)) => {
                if done > 0 {
                    backlog.built = Some(Built {
                        done: done,
                        id: id,
                        ops: ops,
                        partial: 0,
                        was: was,
                        of: of,
                    });
                }
                eprintln!("file-system: a change did not reach the server: {error:#}");
                self.reload_soon();
                Err(self.no_answer())
            }
        }
    }

    /// Gives up the whole lease because someone else wants to write: switches the table to
    /// shared mode, ships everything that was kept back, then tells the server.
    fn share(&self, backlog: &mut Backlog) {
        let started = Instant::now();
        backlog.ahead_after = false;
        {
            let mut table = self.table();
            let (items, bytes) = table.take();
            table.set_shared(true);
            self.works_ahead.store(false, Ordering::Relaxed);
            self.in_flight_bytes.fetch_add(bytes, Ordering::Relaxed);
            backlog.items.extend(items);
        }
        if let Err(error) = self.ship_backlog(backlog, false) {
            eprintln!("file-system: could not flush for another writer yet, will retry: {error:#}");
            return;
        }
        lock(&self.link).set_lease(Lease::Shared);
        self.pull(backlog, true);
        self.release_parked();
        eprintln!(
            "file-system: another writer joined: lease is now shared, flushed in {} ms",
            started.elapsed().as_millis()
        );
    }

    /// Takes everything that changed from the table and ships it with what is queued.
    fn ship_all(&self, backlog: &mut Backlog, durable: bool) -> anyhow::Result<()> {
        self.gather(backlog);
        self.take_refused(backlog);
        self.tell_refused(backlog);

        self.ship_backlog(backlog, durable)
    }

    /// Takes over the files whose changes the table itself refused, while it still knows their names.
    fn take_refused(&self, backlog: &mut Backlog) {
        let (refused, stale) = self.table().take_refused();
        self.notice(stale);
        for (path, code) in refused {
            backlog.refuse(path, code);
        }
    }

    /// Begins to sort out the queue after the server refused one of its changes for good: from now on
    /// each change goes out with what it was made on (`CommitEach`), and the server takes every one
    /// that still stands. The table shows what the server will not have, so it stops working ahead.
    fn sort_out(&self, backlog: &mut Backlog) {
        backlog.mending = true;
        backlog.ahead_after = self.works_ahead();
        let mut table = self.table();
        let held = table.delegations();
        table.undelegate(&held);
        let (items, bytes) = table.take();
        table.set_shared(true);
        self.works_ahead.store(false, Ordering::Relaxed);
        drop(table);
        self.in_flight_bytes.fetch_add(bytes, Ordering::Relaxed);
        backlog.items.extend(items);
        for dir in held {
            if !backlog.releasing.contains(&dir) {
                backlog.releasing.push(dir);
            }
        }
    }

    /// Notes which changes of commit `built` were refused, and why, before the queue lets go of them:
    /// the files are named at once, their handles and those of the directories get an error, and
    /// nothing more is written to them. So does the file that a name still leads to because a rename
    /// was refused: who saved it that way asks it, and not the directory, whether it is safe.
    fn note_refusals(&self, backlog: &mut Backlog, of: &[usize], refused: &[(u32, Errno)]) {
        let mut table = self.table();
        for (index, raw) in refused {
            let item = of
                .get(*index as usize)
                .and_then(|at| backlog.items.get(*at));
            let Some(item) = item else {
                continue;
            };
            // What only builds on a refused change is refused for the same reason.
            let follows = [libc::ECANCELED, libc::ENOENT].contains(raw) && backlog.cause != 0;
            let code = if follows { backlog.cause } else { *raw };
            if code != UNKNOWN || backlog.cause == 0 {
                backlog.cause = code;
            }
            match item {
                Item::Data { ino, .. }
                | Item::Meta(
                    Op::SetAttr {
                        ino, size: Some(_), ..
                    },
                    _,
                ) => table.note_refused(*ino, code, Left::Short),
                Item::Meta(Op::Create { ino, parent, .. }, _) => {
                    if *raw == libc::EINVAL {
                        table.drop_numbers();
                    }
                    let left = match *raw {
                        UNKNOWN => Left::Whole,
                        _ => Left::Gone,
                    };
                    table.note_refused(*ino, code, left);
                    table.note_refused(*parent, code, Left::Whole);
                }
                Item::Meta(Op::SetXattr { ino, .. } | Op::RemoveXattr { ino, .. }, _) => {
                    table.note_refused(*ino, code, Left::Whole);
                }
                Item::Meta(op, was) => {
                    let dirs = match op {
                        Op::Link { parent, .. } | Op::Unlink { parent, .. } => [*parent, 0],
                        Op::Rename {
                            parent, new_parent, ..
                        }
                        | Op::Exchange {
                            parent, new_parent, ..
                        } => [*parent, *new_parent],
                        _ => [0, 0],
                    };
                    let touched = dirs.into_iter().chain([was.first, was.second]);
                    for ino in touched.filter(|ino| *ino != 0) {
                        table.note_refused(ino, code, Left::Whole);
                    }
                }
            }
            if let Item::Meta(op, _) = item
                && *raw != UNKNOWN
            {
                table.note_unmade(op, code);
            }
            // The program deleted what was never made: both agree.
            let moot = *raw == libc::ENOENT && matches!(item, Item::Meta(Op::Unlink { .. }, _));
            for file in table.subjects(item).into_iter().filter(|_| !moot) {
                backlog.refuse(file, code);
            }
        }
        drop(table);
        self.tell_refused(backlog);
    }

    /// Ends what `sort_out` began, once the queue is empty: the table takes the server's word for
    /// everything it holds, and goes back to working ahead when it did before, unless a reload waits
    /// for this: that lets it go on.
    fn mend(&self, backlog: &mut Backlog) -> anyhow::Result<()> {
        if crate::server::fault("die-in-mend") {
            std::process::abort();
        }
        if crate::server::fault("wait-in-mend") {
            std::thread::sleep(Duration::from_secs(3));
        }
        self.reload(backlog);
        if self.reload_wanted.load(Ordering::Relaxed) {
            bail!("the server did not say how the disk stands after it refused a change");
        }
        let mut link = lock(&self.link);
        let usage = link.call(&Request::Usage, Some(Instant::now() + USAGE_TIMEOUT));
        drop(link);
        let mut table = self.table();
        if let Ok(Response::Usage(usage)) = usage {
            table.note_usage(usage, true);
        }
        table.mend();
        let ahead = backlog.ahead_after && !backlog.reloading;
        table.set_shared(!ahead);
        self.works_ahead.store(ahead, Ordering::Relaxed);
        drop(table);
        backlog.settled();
        self.mends.fetch_add(1, Ordering::SeqCst);

        Ok(())
    }

    /// Names the files that were dropped: in the log, in `file-system status` and, for `file-system
    /// session`, in a notice.
    fn tell_refused(&self, backlog: &mut Backlog) {
        let mut files = std::mem::take(&mut backlog.refused);
        files.sort();
        files.dedup();
        if files.is_empty() {
            return;
        }
        let why = match backlog.refused_why {
            libc::EDQUOT => "the workspace is full, the disk is over its limit".to_string(),
            libc::EACCES => "the server does not allow them".to_string(),
            UNKNOWN => "the connection broke while the workspace was full, and nobody knows whether they were saved".to_string(),
            libc::ECANCELED => "another mount changed the same names meanwhile".to_string(),
            libc::ENOENT => "the files were deleted or hidden meanwhile".to_string(),
            libc::ENOSPC => "the mount's cache is full".to_string(),
            code => format!("the mount could not keep them (errno {code})"),
        };
        self.tell_lost(&why, files);
    }

    fn tell_lost(&self, why: &str, files: Vec<String>) {
        let what = format!(
            "{why}: the last changes of {} files were not saved",
            files.len()
        );
        eprintln!("file-system: {what}:");
        for file in files.iter().take(LOST_LINES) {
            eprintln!("file-system: not saved: {file}");
        }
        if let Some(record) = self.record.get() {
            record.lost(&format!("{what}:\n{}", names(&files)));
        }
        let mut not_saved = lock(&self.not_saved);
        not_saved.1 += files.len();
        not_saved.0.extend(files);
        let old = not_saved.0.len().saturating_sub(TOLD_LINES);
        not_saved.0.drain(..old);
    }

    /// Takes the first item out of the queue, data that the cache does not give any more, as if the
    /// server had refused it: what comes after it is sorted out.
    fn drop_unread(&self, backlog: &mut Backlog) {
        if !backlog.mending {
            self.sort_out(backlog);
        }
        self.note_refusals(backlog, &[0], &[(0, libc::EIO)]);
        if let Some(Item::Data { ino, .. }) = backlog.items.front() {
            backlog.short.insert(*ino);
        }
        self.confirm(backlog, 1, 0);
    }

    fn ship_backlog(&self, backlog: &mut Backlog, durable: bool) -> anyhow::Result<()> {
        loop {
            if backlog.built.is_none() {
                let front = self.build_commit(backlog)?;
                if front.unread {
                    self.drop_unread(backlog);
                    continue;
                }
                if front.ops.is_empty() && (front.done > 0 || front.partial > 0) {
                    self.confirm(backlog, front.done, front.partial);
                    continue;
                }
                if front.ops.is_empty() && backlog.mending {
                    self.mend(backlog)?;
                    continue;
                }
                if front.ops.is_empty() && (!durable || backlog.durable) {
                    break;
                }
                backlog.built = Some(Built {
                    done: front.done,
                    id: backlog.next_id,
                    ops: front.ops,
                    partial: front.partial,
                    was: front.was,
                    of: front.of,
                });
                backlog.next_id += 1;
            }
            let Some(built) = backlog.built.take() else {
                break;
            };
            let last = built.done == backlog.items.len();
            let seen = lock(&self.link).seen();
            let request = match backlog.mending {
                true => Request::CommitEach {
                    id: built.id,
                    seen: seen,
                    ops: built.ops,
                    was: built.was.clone(),
                    short: backlog.short.iter().copied().collect(),
                },
                false => Request::Commit {
                    id: built.id,
                    seen: seen,
                    ops: built.ops,
                    durable: durable && last,
                },
            };
            if backlog.mending && crate::server::standing_fault("slow-mend") {
                std::thread::sleep(Duration::from_millis(500));
            }
            let reconnects = self.stats.reconnects.load(Ordering::Relaxed);
            let mut each = None;
            let result = self.exchange_each(&request, backlog.until, &mut each);
            let (Request::Commit { ops, .. } | Request::CommitEach { ops, .. }) = request else {
                break;
            };
            match result {
                Ok(_) => {}
                Err(Failed::Broken(error)) => {
                    backlog.built = Some(Built { ops: ops, ..built });
                    return Err(error);
                }
                Err(Failed::Refused(code, _)) if is_final(code) => {
                    if !backlog.mending {
                        self.sort_out(backlog);
                        continue;
                    }
                    // The same again next time: none of it is taken.
                    let written = ops.iter().filter_map(written_ino);
                    each = Some(Sorted {
                        refused: (0..ops.len() as u32).map(|at| (at, code)).collect(),
                        short: backlog.short.iter().copied().chain(written).collect(),
                    });
                }
                Err(Failed::Refused(code, message)) => {
                    backlog.built = Some(Built { ops: ops, ..built });
                    if code == libc::ESTALE {
                        if self.pull(backlog, false) {
                            continue;
                        }
                        // The disk was restored: what is left goes on from there.
                        if backlog.mending && backlog.built.is_some() && self.reload(backlog) {
                            continue;
                        }
                        // It lost its place, held nothing that is lost with that, and joined again.
                        if backlog.built.is_none() && !self.read_only() {
                            backlog.durable = false;
                            continue;
                        }
                    }
                    bail!("the server refused a commit: {message} (errno {code})");
                }
            }
            let resent = self.stats.reconnects.load(Ordering::Relaxed) != reconnects;
            backlog.durable = durable && last && !resent && !backlog.mending;
            let shipped: usize = ops
                .iter()
                .map(|op| match op {
                    Op::Write { data, .. } | Op::Append { data, .. } => data.len(),
                    _ => 0,
                })
                .sum();
            self.stats
                .bytes_shipped
                .fetch_add(shipped as u64, Ordering::Relaxed);
            if shipped > 0 && crate::server::fault("die-after-data") {
                std::process::abort();
            }
            if let Some(sorted) = each {
                backlog.short = sorted.short.into_iter().collect();
                self.note_refusals(backlog, &built.of, &sorted.refused);
            }
            self.confirm(backlog, built.done, built.partial);
        }

        Ok(())
    }

    /// Ships the backlog and sends `request` (its commit id and the seq the table stands at)
    /// after it, once `whole` lets it and no delegation of this mount covers `dirs`, again while
    /// another mount gives up one that does. The table stops working ahead for it, which a pull in between
    /// may have started; the caller, who holds the backlog, lets it go on.
    fn replace_shipped(
        &self,
        backlog: &mut Backlog,
        dirs: &[Ino],
        whole: impl Fn() -> Result<(), Errno>,
        request: impl Fn(u64, u64) -> Request,
    ) -> Result<(), Errno> {
        let give_up = Instant::now() + RECALL_TIMEOUT;
        let mut nap = RECALL_FIRST_NAP;
        backlog.ahead_after = false;
        loop {
            {
                let mut table = self.table();
                let (items, bytes) = table.take();
                table.set_shared(true);
                self.works_ahead.store(false, Ordering::Relaxed);
                self.in_flight_bytes.fetch_add(bytes, Ordering::Relaxed);
                backlog.items.extend(items);
            }
            let owned: Vec<Ino> = {
                let table = self.table();
                dirs.iter().filter_map(|dir| table.owner_of(*dir)).collect()
            };
            if !owned.is_empty() {
                if !self.give_up(backlog, &owned) {
                    return Err(self.no_answer());
                }
                continue;
            }
            self.ship_all(backlog, false)
                .map_err(|_| self.no_answer())?;
            whole()?;
            let id = backlog.next_id;
            backlog.next_id += 1;
            backlog.durable = false;
            let request = request(id, lock(&self.link).seen());
            match self.exchange(&request, Some(Instant::now() + READ_TIMEOUT)) {
                Ok(_) => return Ok(()),
                Err(Failed::Refused(libc::EAGAIN, _)) if Instant::now() < give_up => {
                    self.pull(backlog, false);
                    std::thread::sleep(nap);
                    nap = (nap * 2).min(RECALL_LONGEST_NAP);
                }
                Err(Failed::Refused(libc::ESTALE, _)) => {
                    self.pull(backlog, false);
                    return Err(match self.read_only() {
                        true => libc::EROFS,
                        false => libc::ECANCELED,
                    });
                }
                Err(Failed::Refused(code, _)) => {
                    self.pull_soon();
                    return Err(code);
                }
                Err(Failed::Broken(error)) => {
                    eprintln!(
                        "file-system: nobody knows whether a replace went through: {error:#}"
                    );
                    self.reload_soon();
                    return Err(self.no_answer());
                }
            }
        }
    }

    /// Stores what a read brought, `FILL_SLICE` at a time, so reads from the cache get the
    /// table between slices. Stops, keeping nothing more, once cached data was dropped since
    /// the read was planned (`epoch`).
    fn store_read(
        &self,
        ino: Ino,
        start: u64,
        asked: u32,
        data: &[u8],
        epoch: u64,
    ) -> Result<(), Errno> {
        let mut at = 0;
        while at < asked as usize {
            let len = FILL_SLICE.min(asked as usize - at);
            let mut table = self.table();
            if table.data_epoch() != epoch {
                return Ok(());
            }
            let piece = &data[at.min(data.len())..(at + len).min(data.len())];
            table.fill(ino, start + at as u64, len as u32, piece)?;
            at += len;
        }

        Ok(())
    }

    /// An extra connection for a read: a free one, else the next in turn.
    fn reader(&self) -> MutexGuard<'_, Link> {
        for link in &self.readers {
            if let Ok(free) = link.try_lock() {
                return free;
            }
        }
        let turn = self.reader_turn.fetch_add(1, Ordering::Relaxed);

        lock(&self.readers[turn % self.readers.len()])
    }

    /// Sends the reads of `plan` in one exchange and stores what comes back, unless cached
    /// data was dropped meanwhile (`epoch`). Only the first read's failure counts. Then trims
    /// the cache, keeping `keep`, the bytes a read is about to answer from.
    fn fetch(
        &self,
        mut link: MutexGuard<Link>,
        plan: Vec<(Ino, u64, u32)>,
        epoch: u64,
        keep: (Ino, u64, u64),
    ) -> Result<(), Errno> {
        let requests: Vec<Request> = plan
            .iter()
            .map(|(ino, start, length)| Request::Read {
                ino: *ino,
                offset: *start,
                len: *length,
            })
            .collect();
        let responses = link.call_many(&requests, Some(Instant::now() + READ_TIMEOUT));
        drop(link);
        let responses = responses.map_err(|error| {
            eprintln!("file-system: read of inode {} failed: {error:#}", keep.0);
            self.no_answer()
        })?;
        for (index, ((wanted, start, length), response)) in
            plan.into_iter().zip(responses).enumerate()
        {
            match response {
                Response::Data { data } => {
                    self.stats
                        .bytes_fetched
                        .fetch_add(data.len() as u64, Ordering::Relaxed);
                    let filled = self.store_read(wanted, start, length, &data, epoch);
                    if index == 0 {
                        filled?;
                    }
                }
                Response::Error {
                    code: libc::ENOENT, ..
                } if index == 0 => return Err(libc::ESTALE),
                Response::Error { code, .. } if index == 0 => return Err(code),
                _ if index == 0 => return Err(libc::EIO),
                _ => {}
            }
        }
        self.table().trim_cache(keep);

        Ok(())
    }

    /// After appends reached the server: each file takes the server's size and drops what it
    /// cached from where its first append started, since the server may have put them further on.
    fn settle_appends(&self, appended: Vec<(Ino, u64)>) {
        if appended.is_empty() {
            return;
        }
        let mut from: HashMap<Ino, u64> = HashMap::new();
        for (ino, start) in appended {
            let at = from.entry(ino).or_insert(start);
            *at = (*at).min(start);
        }
        let wanted: Vec<(Ino, bool)> = from.keys().map(|ino| (*ino, false)).collect();
        let fetched = fetch_nodes(&mut lock(&self.link), &wanted);
        let nodes = fetched.map_or(Vec::new(), |(_, _, nodes)| nodes);
        let sizes: HashMap<Ino, u64> = nodes
            .into_iter()
            .flatten()
            .map(|node| (node.attr.ino, node.attr.size))
            .collect();
        let mut stale = Vec::new();
        let mut table = self.table();
        for (ino, start) in from {
            let known = table.attr(ino).map_or(0, |attr| attr.size);
            let size = sizes.get(&ino).copied().unwrap_or(known);
            stale.extend(table.appended(ino, start, size));
        }
        drop(table);
        self.notice(stale);
    }

    /// Waits for `interval` or a kick. Returns true when the mount is going away.
    fn sleep(&self, interval: Duration) -> bool {
        let woken = lock(&self.woken);
        let (mut woken, _) = self
            .wake
            .wait_timeout_while(woken, interval, |woken| !*woken)
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        *woken = false;

        self.closing.load(Ordering::Relaxed)
    }

    /// Has the server set inode numbers aside when fewer than `least` are left. Everything that is sent
    /// waits meanwhile, so a server that is away has `READ_TIMEOUT`.
    pub fn ask_numbers(&self, least: u64) -> Result<(), Errno> {
        let enough = || self.table().numbers_left() >= least;
        if enough() {
            return Ok(());
        }
        let mut backlog = lock(&self.backlog);
        if enough() {
            return Ok(());
        }
        self.gather(&mut backlog);

        backlog.until = Some(Instant::now() + READ_TIMEOUT);
        let asked = self.settle(&mut backlog, vec![Op::Numbers]);
        backlog.until = None;

        asked.map(drop)
    }

    /// Decides who makes a change of `names`, once their directories are listed. Under
    /// the whole lease, and in shared mode where `local` says the change stays inside this
    /// mount's delegations, the table does, with `ahead`, and Err holds the result. Otherwise
    /// Ok holds the backlog, with everything kept back in it: the caller sends the change to
    /// the server under it, after or with that, so the server sees the changes of this mount
    /// in the order they were made. A directory `ahead` stops at is listed and it runs again, as it does
    /// once there are inode numbers for what it makes.
    fn turn<T>(
        &self,
        names: &[(Ino, &[u8])],
        local: impl Fn(&Table) -> bool,
        ahead: impl Fn(&mut Table) -> Result<T, Errno>,
    ) -> Result<MutexGuard<'_, Backlog>, Result<T, Errno>> {
        self.takes_changes().map_err(Err)?;
        for (dir, _) in names {
            self.list(*dir).map_err(Err)?;
        }
        let led = |table: &Table| -> Vec<(Ino, Ino, bool)> {
            let led = names.iter().map(|(dir, name)| {
                let ino = table.leads(*dir, name);
                let heir = table.heir(*dir, name);

                (ino, heir, heir != ino && table.misses(heir))
            });

            led.collect()
        };
        let mends = self.mends.load(Ordering::SeqCst);
        let meant = led(&self.table());
        let here = |table: &mut Table| (!table.is_shared() || local(table)).then(|| ahead(table));
        loop {
            let first = here(&mut self.table());
            let done = match first {
                Some(done) => done,
                None => {
                    let mut backlog = lock(&self.backlog);
                    // Changes were refused while this call waited, and its names are other files' now.
                    if self.mends.load(Ordering::SeqCst) != mends && led(&self.table()) != meant {
                        return Err(Err(libc::EDQUOT));
                    }
                    let second = here(&mut self.table());
                    let Some(done) = second else {
                        self.gather(&mut backlog);
                        return Ok(backlog);
                    };
                    done
                }
            };
            match done {
                Err(NOT_LISTED) => {}
                Err(NO_NUMBERS) => {
                    self.ask_numbers(1).map_err(Err)?;
                    continue;
                }
                done => return Err(done),
            }
            let lacking = self.table().lacking();
            self.list(lacking.ok_or(Err(libc::EIO))?).map_err(Err)?;
        }
    }

    /// Goes back to working ahead of the server: the other writers left and the server gave
    /// this mount the whole lease, in the answer that brought its table up to date, or what stopped it
    /// under the whole lease is over. The whole lease takes the place of its delegations.
    fn work_ahead(&self, backlog: &mut Backlog) {
        {
            let mut table = self.table();
            table.set_shared(false);
            let held = table.delegations();
            table.undelegate(&held);
        }
        backlog.releasing.clear();
        let mut link = lock(&self.link);
        let before = link.lease();
        link.set_delegated(Vec::new());
        link.set_lease(Lease::Whole);
        drop(link);
        self.works_ahead.store(true, Ordering::Relaxed);
        if before != Lease::Whole {
            eprintln!("file-system: the other writers left: lease is now whole");
        }
    }
}

/// How much an op takes in a commit besides `META_BYTES`.
fn held_bytes(op: &Op) -> usize {
    match op {
        Op::Create { name, target, .. } => name.len() + target.as_ref().map_or(0, Vec::len),
        Op::Link { name, .. } | Op::Unlink { name, .. } | Op::RemoveXattr { name, .. } => {
            name.len()
        }
        Op::Rename { name, new_name, .. } | Op::Exchange { name, new_name, .. } => {
            name.len() + new_name.len()
        }
        Op::SetXattr { name, value, .. } => name.len() + value.len(),
        Op::Accessed { .. }
        | Op::SetAttr { .. }
        | Op::Append { .. }
        | Op::Write { .. }
        | Op::Numbers => 0,
    }
}

/// The file an op writes bytes to, or gives another size.
fn written_ino(op: &Op) -> Option<Ino> {
    match op {
        Op::Write { ino, .. }
        | Op::Append { ino, .. }
        | Op::SetAttr {
            ino, size: Some(_), ..
        } => Some(*ino),
        _ => None,
    }
}

/// The inode an op changes by number: its data, attributes or a new link to it.
fn named_ino(op: &Op) -> Option<Ino> {
    match op {
        Op::Link { ino, .. }
        | Op::SetAttr { ino, .. }
        | Op::Accessed { ino, .. }
        | Op::Write { ino, .. }
        | Op::Append { ino, .. }
        | Op::SetXattr { ino, .. }
        | Op::RemoveXattr { ino, .. } => Some(*ino),
        Op::Create { .. }
        | Op::Rename { .. }
        | Op::Exchange { .. }
        | Op::Unlink { .. }
        | Op::Numbers => None,
    }
}

/// Asks for the nodes in `wanted`, `NODES_PER_REQUEST` at a time: the seq and latest restore
/// of the first answer, and every node in order, None for one that is gone. None when the
/// server did not answer.
pub fn fetch_nodes(
    link: &mut Link,
    wanted: &[(Ino, bool)],
) -> Option<(u64, Option<Restored>, Vec<Option<Node>>)> {
    let deadline = Some(Instant::now() + READ_TIMEOUT);
    let mut first = None;
    let mut nodes = Vec::with_capacity(wanted.len());
    for chunk in wanted.chunks(NODES_PER_REQUEST) {
        let request = Request::Nodes {
            inos: chunk.to_vec(),
        };
        let Ok(Response::Nodes {
            head_seq,
            restored,
            nodes: answered,
        }) = link.call(&request, deadline)
        else {
            return None;
        };
        first.get_or_insert((head_seq, restored));
        nodes.extend(answered);
    }
    let (head_seq, restored) = first?;

    Some((head_seq, restored, nodes))
}

/// The first `TOLD_LINES` of `files`, a line each, and how many more there are.
fn names(files: &[String]) -> String {
    let mut lines = files[..files.len().min(TOLD_LINES)].join("\n");
    if files.len() > TOLD_LINES {
        lines += &format!("\nand {} more", files.len() - TOLD_LINES);
    }

    lines
}

/// How `file-system status` and the mount line name a lease.
pub fn lease_name(lease: Lease) -> &'static str {
    match lease {
        Lease::Whole => "whole",
        Lease::Shared => "shared",
        Lease::ReadOnly => "read-only",
    }
}

fn errno_error(errno: Errno) -> anyhow::Error {
    std::io::Error::from_raw_os_error(errno).into()
}

/// A lookup after the table was filled: a name whose inode is still not loaded is gone on the
/// server since, so it answers ENOENT.
fn filled(found: Result<Found, Errno>) -> Result<Found, Errno> {
    match found {
        Err(NOT_LISTED) => Err(libc::ENOENT),
        found => found,
    }
}

fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// Reads every page of directory `dir` for `Shared::list`, while the caller holds the
/// connection, until a page shows the directory changed or the server behind the table. Fails with
/// None when the server did not answer.
fn read_listing(link: &mut Link, dir: Ino, give_up: Instant) -> Result<Listing, Option<Errno>> {
    let seen = link.seen();
    let mut listing = Vec::new();
    let mut version = None;
    let mut after = None;
    loop {
        let request = Request::List {
            dir: dir,
            after: after.take(),
        };
        let response = link.call(&request, Some(give_up)).map_err(|error| {
            eprintln!("file-system: listing inode {dir} failed: {error:#}");
            None
        })?;
        let (head_seq, restored, attr, entries, next) = match response {
            Response::Listed {
                head_seq,
                restored,
                dir,
                entries,
                next,
            } => (head_seq, restored, dir, entries, next),
            Response::Error { code, .. } => return Err(Some(code)),
            _ => return Err(None),
        };
        if head_seq < seen || restored.is_some_and(|restored| restored.seq > seen) {
            return Ok(Listing::Behind);
        }
        if *version.get_or_insert(attr.ctime_ns) != attr.ctime_ns {
            return Ok(Listing::Changed);
        }
        listing.extend(entries);
        match next {
            Some(next) => after = Some(next),
            None => return Ok(Listing::Agreed(listing)),
        }
    }
}

/// True for an error that is over once the mount has room for another open file.
fn is_short_of_room(error: &std::io::Error) -> bool {
    let code = error.raw_os_error().unwrap_or(0);

    [libc::EMFILE, libc::ENFILE, libc::ENOMEM].contains(&code)
}

/// Reads `start..end` of a cache file. Shorter when the file was cut since; a hole reads as zeros.
fn read_range(file: &File, start: u64, end: u64) -> std::io::Result<Vec<u8>> {
    let mut data = vec![0u8; (end - start) as usize];
    let mut filled = 0;
    while filled < data.len() {
        match file.read_at(&mut data[filled..], start + filled as u64)? {
            0 => break,
            count => filled += count,
        }
    }
    data.truncate(filled);

    Ok(data)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::client::link::TokenSource;
    use crate::proto::{
        Audience, Changed, Claims, Kind, Node, Opened, ROOT_INO, mint_token, read_frame, unix_now,
        unix_now_ms, write_frame,
    };
    use std::io::{Read, Write};
    use std::net::{TcpListener, TcpStream};
    use std::path::Path;

    /// How the server of a test finds its disk.
    const FIRST: Opened = Opened {
        run: 1,
        seq: u64::MAX,
    };

    const USAGE: Usage = Usage {
        bytes: 0,
        inodes: 1,
        max_bytes: None,
        max_inodes: None,
    };

    /// What a server has: the files in the root of its disk.
    #[derive(Default)]
    struct Files {
        bytes: HashMap<Ino, Vec<u8>>,
        names: Vec<(Vec<u8>, Ino)>,
        seq: u64,
    }

    impl Files {
        fn commit(&mut self, ops: &[Op]) -> Response {
            let mut created = Vec::new();
            self.seq += 1;
            for op in ops {
                match op {
                    Op::Create { name, ino, .. } => {
                        let made = if *ino == 0 { 100 + self.seq } else { *ino };
                        if *ino == 0 {
                            created.push(made);
                        }
                        self.names.push((name.clone(), made));
                        self.bytes.insert(made, Vec::new());
                    }
                    Op::Write { ino, data, .. } => self.bytes.get_mut(ino).unwrap().extend(data),
                    _ => {}
                }
            }

            Response::Committed {
                seq: self.seq,
                created: created,
                delegated: Vec::new(),
                inos: None,
                lost: Vec::new(),
            }
        }

        fn read(&self, name: &[u8]) -> Option<&[u8]> {
            let (_, ino) = self.names.iter().find(|(named, _)| named == name)?;

            Some(&self.bytes[ino])
        }

        /// The answer to what changes nothing. The mount has the whole lease.
        fn say(&self, request: &Request, last_commit: u64, opened: Opened) -> Response {
            let node = |ino: Ino| match ino {
                ROOT_INO => Some(Node {
                    entries: Some(self.names.clone()),
                    ..root()
                }),
                ino => self.bytes.get(&ino).map(|bytes| Node {
                    attr: Attr {
                        ino: ino,
                        kind: Kind::File,
                        nlink: 1,
                        size: bytes.len() as u64,
                        ..root().attr
                    },
                    entries: None,
                    target: None,
                }),
            };
            match request {
                Request::Hello { .. } => Response::Welcome {
                    identity: "one".to_string(),
                    disk: "d".to_string(),
                    lease: Lease::Whole,
                    next_ino: 2,
                    head_seq: self.seq,
                    last_commit: last_commit,
                    opened: opened,
                    usage: USAGE,
                    frozen: false,
                    rules: Vec::new(),
                },
                Request::Nodes { inos } => Response::Nodes {
                    head_seq: self.seq,
                    restored: None,
                    nodes: inos.iter().map(|(ino, _)| node(*ino)).collect(),
                },
                Request::Pull { .. } => pulled(self.seq, Lease::Whole, Some(Vec::new())),
                Request::Usage => Response::Usage(USAGE),
                _ => refuse(libc::EPROTO),
            }
        }
    }

    fn pulled(head_seq: u64, lease: Lease, changes: Option<Vec<Changed>>) -> Response {
        Response::Pulled {
            head_seq: head_seq,
            lease: lease,
            recall: false,
            changes: changes,
            flush: None,
            held: Vec::new(),
            recalled: Vec::new(),
            usage: USAGE,
            frozen: false,
            rules: Vec::new(),
        }
    }

    fn refuse(code: Errno) -> Response {
        Response::Error {
            code: code,
            message: "for a test".to_string(),
        }
    }

    fn taken(seq: u64) -> Response {
        Response::CommittedEach {
            seq: seq,
            refused: Vec::new(),
            short: Vec::new(),
            lost: Vec::new(),
        }
    }

    /// A server that answers as `answer` says, which also hears how often the mount came back. None
    /// breaks the connection.
    fn serving(
        mut answer: impl FnMut(usize, Request) -> Option<Response> + Send + 'static,
    ) -> String {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let address = listener.local_addr().unwrap().to_string();
        std::thread::spawn(move || {
            for (joined, stream) in listener.incoming().flatten().enumerate() {
                let (_, _, hello, _) =
                    read_frame::<(u32, u32, Request, String)>(&mut &stream).unwrap();
                let requests = std::iter::from_fn(|| read_frame::<Request>(&mut &stream).ok());
                for request in std::iter::once(hello).chain(requests) {
                    let Some(response) = answer(joined, request) else {
                        break;
                    };
                    write_frame(&mut &stream, &response).unwrap();
                }
            }
        });

        address
    }

    /// A line to `server` that takes 2 MiB/s, and how many bytes it still takes before it stands still.
    fn slow_line(server: String) -> (String, Arc<AtomicU64>) {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let address = listener.local_addr().unwrap().to_string();
        let left = Arc::new(AtomicU64::new(u64::MAX));
        let line_left = Arc::clone(&left);
        std::thread::spawn(move || {
            for mut near in listener.incoming().flatten() {
                let mut far = TcpStream::connect(&server).unwrap();
                let (mut back, mut answers) = (near.try_clone().unwrap(), far.try_clone().unwrap());
                std::thread::spawn(move || std::io::copy(&mut answers, &mut back));
                let left = Arc::clone(&line_left);
                std::thread::spawn(move || {
                    let mut piece = [0u8; 64 << 10];
                    while let Ok(read @ 1..) = near.read(&mut piece) {
                        while left.load(Ordering::Relaxed) < read as u64 {
                            std::thread::sleep(Duration::from_millis(50));
                        }
                        left.fetch_sub(read as u64, Ordering::Relaxed);
                        std::thread::sleep(Duration::from_secs(1) * read as u32 / (2 << 20));
                        far.write_all(&piece[..read]).unwrap();
                    }
                });
            }
        });

        (address, left)
    }

    /// A server that hands out the whole lease, then says at the first commit or pull that it was lost.
    /// Joined again, the mount is a writer among others.
    fn losing_server() -> String {
        let mut files = Files::default();
        serving(move |joined, request| {
            Some(match request {
                Request::Commit { .. } if joined == 0 => refuse(libc::ESTALE),
                Request::Commit { ops, .. } => files.commit(&ops),
                Request::Pull { .. } if joined == 0 => pulled(1, Lease::ReadOnly, Some(Vec::new())),
                Request::Pull { .. } => pulled(1, Lease::Shared, Some(Vec::new())),
                Request::Hello { .. } if joined > 0 => {
                    let mut welcome = files.say(&request, 0, FIRST);
                    if let Response::Welcome { lease, .. } = &mut welcome {
                        *lease = Lease::Shared;
                    }
                    welcome
                }
                Request::Bye => return None,
                request => files.say(&request, 0, FIRST),
            })
        })
    }

    fn root() -> Node {
        Node {
            attr: Attr {
                ino: ROOT_INO,
                kind: Kind::Dir,
                mode: 0o755,
                uid: 0,
                gid: 0,
                size: 0,
                nlink: 2,
                atime_ns: 0,
                mtime_ns: 0,
                ctime_ns: 0,
            },
            entries: Some(Vec::new()),
            target: None,
        }
    }

    fn mounted(cache: &Path, server: String) -> Shared {
        let claims = Claims {
            aud: Audience::Mount,
            disk: "d".to_string(),
            exp: unix_now() + 60,
            iat_ms: unix_now_ms(),
            write: true,
            sub: None,
            root: None,
            once: false,
            anywhere: false,
        };
        let target = Target {
            ca: None,
            client_id: "c".to_string(),
            mode: crate::proto::WriteMode::Auto,
            server: server,
            tls: false,
            token: TokenSource::Fixed(mint_token(b"secret", &claims)),
            given: Arc::default(),
            session: Arc::default(),
        };
        let (stats, closing) = (Arc::new(Stats::default()), Arc::new(AtomicBool::new(false)));
        let link = Link::connect(target, stats.clone(), closing.clone(), false).unwrap();
        let mut table = Table::load(vec![root()], cache.join("cache"), false).unwrap();
        table.delegate(&[], Some((2, 1 << 20)));
        let (notices, _stale) = std::sync::mpsc::channel();
        Shared::new(
            table,
            (link, Vec::new()),
            stats,
            closing,
            (cache.to_path_buf(), 64 << 20),
            (None, false),
            notices,
        )
    }

    /// Makes file `name` as a program does. Its number.
    fn write(shared: &Shared, name: &[u8], bytes: &[u8]) -> Ino {
        let file = NewInode {
            gid: 0,
            kind: Kind::File,
            mode: 0o644,
            mtime_ns: now_ns(),
            target: None,
            uid: 0,
        };
        let ino = shared.create(ROOT_INO, name, &file, true).unwrap().attr.ino;
        for (at, piece) in bytes.chunks(1 << 20).enumerate() {
            let offset = (at << 20) as u64;
            shared.table().write(ino, offset, piece).unwrap();
        }

        ino
    }

    /// An fsync that was queued while the lease was held and runs after the background pull
    /// dropped this mount's changes fails instead of saying they are durable.
    #[test]
    fn a_queued_fsync_fails_after_the_lease_was_lost() {
        let cache = tempfile::tempdir().unwrap();
        let shared = mounted(cache.path(), losing_server());
        let kept = write(&shared, b"kept-back", b"");
        shared.table().refuse_answered(kept, libc::EDQUOT);

        shared.pull(&mut lock(&shared.backlog), false);
        assert!(shared.lost() && shared.read_only());
        assert!(shared.ship(true).is_err());
        assert_eq!(lock(&shared.not_saved).0, ["/kept-back"]);
        // So does the close of the file, though it is empty.
        assert_eq!(shared.table().dropped(kept, 0), Some(libc::EIO));
    }
    /// With nothing unsent, an fsync that is the first to hear of it joins again and succeeds.
    #[test]
    fn an_fsync_outlives_a_lost_lease_with_nothing_unsent() {
        let cache = tempfile::tempdir().unwrap();
        let shared = mounted(cache.path(), losing_server());
        lock(&shared.backlog).durable = false;
        shared.ship(true).unwrap();
        assert!(!shared.lost() && !shared.read_only());
    }

    /// A file that a program makes while the mount loads its table again, after a refusal that took two
    /// tries to sort out: its bytes are on the server or it is named.
    #[test]
    fn r1_a_file_made_during_a_reload_is_sent_or_named() {
        let files = Arc::new(Mutex::new(Files::default()));
        let mount: Arc<std::sync::OnceLock<std::sync::Weak<Shared>>> = Arc::default();
        let (program, there) = (Arc::new(Mutex::new(None)), Arc::clone(&files));
        let (started, of) = (Arc::clone(&program), Arc::clone(&mount));
        let (mut each, mut loads) = (0, 0);
        let server = serving(move |_, request| {
            let mut files = there.lock().unwrap();
            Some(match &request {
                Request::Commit { .. } if each == 0 => refuse(libc::EDQUOT),
                Request::Commit { ops, .. } => files.commit(ops),
                Request::CommitEach { ops, .. } => {
                    each += 1;
                    if each == 1 {
                        return Some(refuse(libc::ENOSPC));
                    }
                    files.commit(ops);
                    taken(files.seq)
                }
                Request::Nodes { .. } => {
                    loads += 1;
                    let answer = files.say(&request, 0, FIRST);
                    drop(files);
                    if loads == 2 {
                        let shared = of.get().unwrap().upgrade().unwrap();
                        let write = move || write(&shared, b"late", b"late");
                        *started.lock().unwrap() = Some(std::thread::spawn(write));
                        std::thread::sleep(Duration::from_millis(200));
                    }
                    answer
                }
                Request::Bye => return None,
                request => files.say(request, 0, FIRST),
            })
        });
        let cache = tempfile::tempdir().unwrap();
        let shared = Arc::new(mounted(cache.path(), server));
        mount.set(Arc::downgrade(&shared)).unwrap();
        write(&shared, b"first", b"first");
        assert!(shared.ship(false).is_err());
        // As a mount does that heard that the server's machine lost power.
        shared.reload_soon();
        shared.pull(&mut lock(&shared.backlog), false);
        program.lock().unwrap().take().unwrap().join().unwrap();
        shared.ship(false).unwrap();
        shared.pull(&mut lock(&shared.backlog), false);
        shared.ship(false).unwrap();
        let files = files.lock().unwrap();
        let named = lock(&shared.not_saved).0.contains(&"/late".to_string());
        assert_eq!(files.read(b"first"), Some(&b"first"[..]));
        assert!(
            named || files.read(b"late") == Some(b"late"),
            "{:?}",
            files.read(b"late")
        );
        assert!(shared.works_ahead());
    }

    /// No commit holds more changes than the server takes one by one, also when the last of them is a
    /// large file, and an append is not cut for that.
    #[test]
    fn r2_a_commit_holds_no_more_changes_than_the_server_takes() {
        for appends in [false, true] {
            let cache = tempfile::tempdir().unwrap();
            let shared = mounted(cache.path(), losing_server());
            write(&shared, b"big", &vec![1u8; 12 << 20]);
            let mut backlog = lock(&shared.backlog);
            for _ in 0..COMMIT_OPS - 2 {
                let small = Op::Accessed {
                    ino: ROOT_INO,
                    atime_ns: 0,
                };
                backlog.items.push_back(Item::Meta(small, Was::default()));
            }
            shared.gather(&mut backlog);
            for item in &mut backlog.items {
                if let Item::Data { append, .. } = item {
                    *append = appends;
                }
            }
            let (mut commits, mut sent) = (Vec::new(), 0);
            while !backlog.items.is_empty() {
                let front = shared.build_commit(&backlog).unwrap();
                commits.push(front.ops.len());
                sent += (front.ops.iter())
                    .map(|op| match op {
                        Op::Write { data, .. } | Op::Append { data, .. } => data.len(),
                        _ => 0,
                    })
                    .sum::<usize>();
                assert!(front.done > 0 || front.partial > 0);
                shared.confirm(&mut backlog, front.done, front.partial);
            }
            let first = COMMIT_OPS - usize::from(appends);
            assert_eq!(commits, [first, COMMIT_OPS + 4 - first], "{appends}");
            assert_eq!(sent, 12 << 20);
        }
    }

    /// The server's machine loses power after it confirmed two files, of which it kept `kept`, and the
    /// connection breaks once more, `again`, before anything is answered. What was lost is named.
    fn names_what_the_server_lost(kept: usize, head: u64, again: bool) {
        let (mut files, mut ids, mut broke) = (Files::default(), 0, !again);
        let server = serving(move |joined, request| {
            let opened = match joined {
                0 => FIRST,
                1 => Opened {
                    run: 2,
                    seq: kept as u64,
                },
                _ => Opened { run: 2, ..FIRST },
            };
            Some(match &request {
                Request::Hello { .. } if joined == 1 => {
                    files.names.truncate(kept);
                    files.seq = head;
                    ids = kept as u64;
                    files.say(&request, ids, opened)
                }
                Request::Hello { .. } => files.say(&request, ids, opened),
                Request::Commit { id: 3, .. } if joined == 0 => return None,
                Request::Bye => return None,
                request => {
                    let answer = match request {
                        Request::Commit { id, ops, .. } => {
                            ids = *id;
                            files.commit(ops)
                        }
                        request => files.say(request, ids, opened),
                    };
                    if joined == 1 && !broke {
                        broke = true;
                        return None;
                    }
                    answer
                }
            })
        });
        let cache = tempfile::tempdir().unwrap();
        let shared = mounted(cache.path(), server);
        for name in ["one", "two", "three"] {
            write(&shared, name.as_bytes(), b"bytes");
            let _ = shared.ship(false);
        }
        let mut named = lock(&shared.not_saved).0.clone();
        named.retain(|name| name != "/");
        assert_eq!(named, &["/one", "/two"][kept..]);
    }

    #[test]
    fn r3_a_second_break_forgets_no_loss() {
        names_what_the_server_lost(1, 1, false);
        names_what_the_server_lost(1, 1, true);
    }

    /// The answer to a commit was lost, and the server said after the break that it has it. Then its machine
    /// lost power, before it said anything else.
    #[test]
    fn f3_a_commit_the_server_only_named_can_be_lost_too() {
        let mut files = Files::default();
        let server = serving(move |joined, request| {
            let opened = match joined {
                0 | 1 => FIRST,
                _ => Opened { run: 2, seq: 0 },
            };
            Some(match &request {
                Request::Hello { .. } if joined < 2 => files.say(&request, joined as u64, opened),
                Request::Hello { .. } => {
                    if joined == 2 {
                        files = Files::default();
                    }
                    files.say(&request, 0, opened)
                }
                Request::Commit { ops, .. } if joined == 0 => {
                    files.commit(ops);
                    return None;
                }
                Request::Bye => return None,
                _ if joined < 2 => return None,
                Request::Commit { ops, .. } => files.commit(ops),
                request => files.say(request, 0, opened),
            })
        });
        let cache = tempfile::tempdir().unwrap();
        let shared = mounted(cache.path(), server);
        write(&shared, b"one", b"bytes");
        for _ in 0..3 {
            let _ = shared.ship(false);
            shared.pull(&mut lock(&shared.backlog), false);
        }
        assert!(lock(&shared.not_saved).0.contains(&"/one".to_string()));
    }

    /// Other mounts brought the disk past where this one last saw it before it came back, and the
    /// server knows nothing of it any more.
    #[test]
    fn r9_a_loss_is_named_when_others_wrote_since() {
        names_what_the_server_lost(0, 9, false);
    }

    /// A mount that has lost nothing itself still loads its table again when the disk went back.
    #[test]
    fn r9_a_disk_that_went_back_is_loaded_again() {
        let files = Files {
            seq: 9,
            ..Files::default()
        };
        let (told, loads) = std::sync::mpsc::channel();
        let server = serving(move |joined, request| {
            if matches!(request, Request::Nodes { .. }) {
                told.send(()).unwrap();
            }
            let opened = Opened {
                run: joined as u64,
                seq: 7 * joined as u64,
            };
            match request {
                Request::Bye => None,
                Request::Pull { .. } if joined == 0 => None,
                request => Some(files.say(&request, 0, opened)),
            }
        });
        let cache = tempfile::tempdir().unwrap();
        let shared = mounted(cache.path(), server);
        lock(&shared.link).saw(8);
        shared.pull(&mut lock(&shared.backlog), false);
        shared.pull(&mut lock(&shared.backlog), false);
        assert_eq!(loads.try_iter().count(), 1);
        assert!(shared.works_ahead() && !shared.read_only());
    }

    /// A call that is the first to hear that the mount lost its place, with nothing unsent, goes
    /// through once the mount has joined again.
    #[test]
    fn a_call_outlives_a_lost_lease_with_nothing_unsent() {
        let cache = tempfile::tempdir().unwrap();
        let shared = mounted(cache.path(), losing_server());
        shared.table().set_shared(true);
        shared.works_ahead.store(false, Ordering::Relaxed);
        write(&shared, b"file", b"");
        assert!(!shared.lost() && !shared.read_only());
    }

    /// The disk was restored while a file that a program just made waits to be sent: it is no file that
    /// the restore replaced.
    #[test]
    fn s3_a_file_made_as_the_disk_is_restored_is_saved() {
        let files = Arc::new(Mutex::new(Files::default()));
        let there = Arc::clone(&files);
        let server = serving(move |_, request| {
            let mut files = there.lock().unwrap();
            Some(match &request {
                Request::Commit { seen, .. } if *seen < 5 => {
                    files.seq = 5;
                    refuse(libc::ESTALE)
                }
                Request::Commit { ops, .. } => files.commit(ops),
                Request::Pull { since, .. } if *since < 5 => pulled(5, Lease::Whole, None),
                Request::Nodes { .. } => {
                    let mut answer = files.say(&request, 0, FIRST);
                    if let Response::Nodes { restored, .. } = &mut answer {
                        *restored = Some(Restored { seq: 5, time_ns: 5 });
                    }
                    answer
                }
                Request::Bye => return None,
                request => files.say(request, 0, FIRST),
            })
        });
        let cache = tempfile::tempdir().unwrap();
        let shared = mounted(cache.path(), server);
        write(&shared, b"file", b"bytes");
        shared.reload_soon();
        shared.pull(&mut lock(&shared.backlog), false);
        assert_eq!(files.lock().unwrap().read(b"file"), Some(&b"bytes"[..]));
    }

    /// The server goes away while the mount has changes to send and no inode number left. Who asks for some
    /// gives up in time, and the queue is free again with everything in it.
    #[test]
    fn numbers_from_a_server_that_is_away_hold_nothing_up() {
        let files = Files::default();
        let server = serving(move |joined, request| match request {
            Request::Hello { .. } if joined == 0 => Some(files.say(&request, 0, FIRST)),
            _ => None,
        });
        let cache = tempfile::tempdir().unwrap();
        let shared = Arc::new(mounted(cache.path(), server));
        write(&shared, b"file", b"bytes");
        shared.table().drop_numbers();
        let (told, asked) = std::sync::mpsc::channel();
        let asks = shared.clone();
        std::thread::spawn(move || told.send(asks.ask_numbers(1)));
        assert_eq!(
            asked.recv_timeout(READ_TIMEOUT + Duration::from_secs(15)),
            Ok(Err(libc::EIO))
        );
        assert!(lock(&shared.backlog).has_unshipped());
    }

    /// A server that keeps the connection open and says nothing gets no longer than the caller has.
    #[test]
    fn a_silent_server_is_left_at_the_deadline() {
        let files = Files::default();
        let server = serving(move |joined, request| match request {
            Request::Hello { .. } if joined == 0 => Some(files.say(&request, 0, FIRST)),
            _ => {
                std::thread::sleep(Duration::from_secs(20));
                None
            }
        });
        let cache = tempfile::tempdir().unwrap();
        let shared = mounted(cache.path(), server);
        let started = Instant::now();
        let deadline = Some(started + Duration::from_secs(2));
        assert!(lock(&shared.link).call(&Request::Bye, deadline).is_err());
        assert!(started.elapsed() < Duration::from_secs(10));
    }

    /// A commit that takes longer to leave than anyone waits for an answer is one upload on one
    /// connection. When the line stands still in the middle of the next one, the mount notices.
    #[test]
    fn a_slow_line_is_no_dead_line() {
        const WAIT: Duration = Duration::from_secs(1);
        let mut files = Files::default();
        let server = serving(move |_, request| {
            Some(match &request {
                Request::Commit { ops, .. } => files.commit(ops),
                request => files.say(request, 0, FIRST),
            })
        });
        let (line, left) = slow_line(server);
        let cache = tempfile::tempdir().unwrap();
        let shared = mounted(cache.path(), line);
        let send = |id: u64| {
            let mut ops = vec![Op::Create {
                parent: ROOT_INO,
                name: id.to_string().into_bytes(),
                ino: 0,
                kind: Kind::File,
                mode: 0o644,
                uid: 0,
                gid: 0,
                target: None,
                mtime_ns: 0,
            }];
            ops.push(Op::Write {
                ino: 100 + id,
                offset: 0,
                data: vec![7; 8 << 20],
            });
            let request = Request::Commit {
                id: id,
                seen: id - 1,
                ops: ops,
                durable: false,
            };
            let started = Instant::now();
            let answer = lock(&shared.link).call(&request, Some(started + WAIT));

            (answer, started.elapsed())
        };

        let (answer, took) = send(1);
        assert!(
            matches!(answer, Ok(Response::Committed { seq: 1, .. })),
            "{answer:?}"
        );
        assert!(took > WAIT * 2, "the line was no slow one: {took:?}");
        assert_eq!(shared.stats.reconnects.load(Ordering::Relaxed), 0);

        left.store(4 << 20, Ordering::Relaxed);
        let (answer, took) = send(2);
        assert!(answer.is_err(), "{answer:?}");
        assert!(took < WAIT * 6, "noticed after {took:?}");
    }

    /// A mount that shares the disk has a directory of its own and no inode number left. A rename that
    /// leaves a whiteout behind gets some, like any other call that makes a file.
    #[test]
    fn m1_a_whiteout_needs_no_numbers_at_hand() {
        let mut files = Files::default();
        let server = serving(move |_, request| {
            Some(match &request {
                Request::Commit { ops, .. } => {
                    let mut answer = files.commit(ops);
                    if let Response::Committed { inos, .. } = &mut answer {
                        *inos = ops.contains(&Op::Numbers).then_some((1 << 30, 1 << 31));
                    }
                    answer
                }
                Request::Bye => return None,
                request => files.say(request, 0, FIRST),
            })
        });
        let cache = tempfile::tempdir().unwrap();
        let shared = mounted(cache.path(), server);
        write(&shared, b"file", b"");
        shared.table().set_shared(true);
        shared.works_ahead.store(false, Ordering::Relaxed);
        shared.table().delegate(&[ROOT_INO], Some((9, 9)));
        let whiteout = NewInode {
            gid: 0,
            kind: Kind::Whiteout,
            mode: 0,
            mtime_ns: now_ns(),
            target: None,
            uid: 0,
        };
        let (told, renamed) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let names = ((ROOT_INO, &b"file"[..]), (ROOT_INO, &b"moved"[..]));
            let _ = told.send(shared.rename(names.0, names.1, false, Some(&whiteout)));
        });
        assert_eq!(renamed.recv_timeout(Duration::from_secs(10)), Ok(Ok(())));
    }

    /// What a listing showed counts as seen, also when no pull told of it yet: a server that lost it
    /// gets nothing that was made on it.
    #[test]
    fn f2_what_a_listing_showed_can_be_lost_too() {
        let files = Files {
            seq: 1,
            ..Files::default()
        };
        let (told, commits) = std::sync::mpsc::channel();
        let server = serving(move |joined, request| {
            let opened = Opened {
                run: joined as u64,
                seq: 0,
            };
            match request {
                Request::Bye => None,
                Request::Usage if joined == 0 => None,
                Request::Commit { .. } => {
                    told.send(()).unwrap();
                    Some(refuse(libc::EPROTO))
                }
                request => Some(files.say(&request, 0, opened)),
            }
        });
        let cache = tempfile::tempdir().unwrap();
        let shared = mounted(cache.path(), server);
        {
            let mut link = lock(&shared.link);
            link.saw(0);
            assert_eq!(fetch_nodes(&mut link, &[(ROOT_INO, true)]).unwrap().0, 1);
            link.call(&Request::Usage, None).unwrap();
        }
        write(&shared, b"file", b"");
        let _ = shared.ship(false);
        assert_eq!(commits.try_iter().count(), 0);
    }

    /// A server that said something unasked before it went away, as a TLS server does, is away too.
    #[test]
    fn f5_a_connection_with_unread_bytes_is_over() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let address = listener.local_addr().unwrap().to_string();
        let server = std::thread::spawn(move || {
            let (stream, _) = listener.accept().unwrap();
            read_frame::<(u32, u32, Request, String)>(&mut &stream).unwrap();
            let hello = Request::Hello {
                token: String::new(),
                client_id: String::new(),
                identity: None,
                resume_at: None,
                delegated: Vec::new(),
                mode: crate::proto::WriteMode::Auto,
                rules: Vec::new(),
                run: 0,
            };
            let welcome = Files::default().say(&hello, 0, FIRST);
            write_frame(&mut &stream, &welcome).unwrap();
            write_frame(&mut &stream, &refuse(libc::EKEYEXPIRED)).unwrap();
        });
        let cache = tempfile::tempdir().unwrap();
        let shared = mounted(cache.path(), address);
        server.join().unwrap();
        assert!(!lock(&shared.link).reach());
    }

    /// The disk is restored while a mount sorts out its queue: what is left of the queue goes on from
    /// the restored disk, and the mount works ahead again.
    #[test]
    fn f3_a_restore_while_mending_does_not_hold_the_queue_for_good() {
        let mut files = Files::default();
        let server = serving(move |_, request| {
            Some(match &request {
                Request::Commit { .. } if files.seq < 7 => refuse(libc::EDQUOT),
                Request::CommitEach { seen, .. } if *seen < 7 => {
                    files.seq = 7;
                    refuse(libc::ESTALE)
                }
                Request::CommitEach { ops, .. } => {
                    files.commit(ops);
                    taken(files.seq)
                }
                Request::Commit { ops, .. } => files.commit(ops),
                Request::Pull { since, .. } if *since < 7 => pulled(7, Lease::Whole, None),
                Request::Nodes { .. } => {
                    let mut answer = files.say(&request, 0, FIRST);
                    if let Response::Nodes { restored, .. } = &mut answer {
                        *restored = Some(Restored { seq: 7, time_ns: 7 });
                    }
                    answer
                }
                Request::Bye => return None,
                request => files.say(request, 0, FIRST),
            })
        });
        let cache = tempfile::tempdir().unwrap();
        let shared = mounted(cache.path(), server);
        write(&shared, b"file", b"bytes");
        for _ in 0..3 {
            let _ = shared.ship(false);
            shared.pull(&mut lock(&shared.backlog), false);
        }
        assert!(!lock(&shared.backlog).has_unshipped());
        assert!(shared.works_ahead() && !shared.read_only());
    }

    /// A pull that comes before the queue is sent leaves the queue the seq it was made at, by which the
    /// server knows what the mount cannot have seen.
    #[test]
    fn r7_a_pull_while_mending_does_not_date_the_queue() {
        let (told, seen_at) = std::sync::mpsc::channel();
        let mut files = Files::default();
        let server = serving(move |_, request| {
            Some(match &request {
                Request::Commit { .. } => refuse(libc::EDQUOT),
                Request::CommitEach { seen, ops, .. } => {
                    told.send(*seen).unwrap();
                    if files.seq == 0 {
                        files.seq = 7;
                        return Some(refuse(libc::ENOSPC));
                    }
                    files.commit(ops);
                    taken(files.seq)
                }
                Request::Pull { .. } => pulled(7, Lease::Whole, None),
                Request::Bye => return None,
                request => files.say(request, 0, FIRST),
            })
        });
        let cache = tempfile::tempdir().unwrap();
        let shared = mounted(cache.path(), server);
        write(&shared, b"file", b"bytes");
        assert!(shared.ship(false).is_err());
        shared.pull(&mut lock(&shared.backlog), false);
        shared.ship(false).unwrap();
        assert_eq!(seen_at.try_iter().collect::<Vec<u64>>(), [0, 0]);
    }

    /// While the server says not now, a reload does not send the queue again at every tick.
    #[test]
    fn r6_a_reload_sends_the_queue_once_in_a_while() {
        let (told, tries) = std::sync::mpsc::channel();
        let files = Files::default();
        let server = serving(move |_, request| {
            Some(match &request {
                Request::Commit { .. } => {
                    told.send(()).unwrap();
                    refuse(libc::ENOSPC)
                }
                Request::Bye => return None,
                request => files.say(request, 0, FIRST),
            })
        });
        let cache = tempfile::tempdir().unwrap();
        let shared = mounted(cache.path(), server);
        write(&shared, b"file", b"bytes");
        shared.reload_soon();
        for _ in 0..5 {
            shared.pull(&mut lock(&shared.backlog), false);
        }
        assert_eq!(tries.try_iter().count(), 1);
        std::thread::sleep(SHIP_INTERVAL);
        shared.pull(&mut lock(&shared.backlog), false);
        assert_eq!(tries.try_iter().count(), 1);
    }
}
