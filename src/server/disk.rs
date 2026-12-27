//! One disk: its table in memory, its log on local disk, and its segments, checkpoints and
//! snapshots in the object store.
//!
//! Everything a caller waits for is made durable on local disk only, unless the disk asks for
//! `Ack::Store`: a durable commit then also waits for its segment in the store. A commit, a snapshot and a
//! snapshot delete are records appended to the active log file under `wal/`; a new disk or
//! branch is a `seed` file. The uploader then brings the store up to date in the background:
//! it publishes the seed, puts sealed log files in the store as segment objects (keeping them
//! under `seg/` as read cache), puts and deletes snapshot objects, and writes checkpoints.
//! Recovery loads the seed or the newest checkpoint, then replays later segments from the
//! store, then local log files that never reached the store.
//!
//! A plain disk keeps all of that in a store of its own under the data dir, and `plain.rs`
//! mirrors its files to the customer's bucket as ordinary objects.

use super::cache::SegCache;
use super::changes::{Changes, Entry};
use super::conn::TOKEN_GRACE;
use super::each::Room;
use super::exclude::{Placed, below};
use super::extent::{BUCKET, Extent, ExtentMap, Piece};
use super::lease::{Join, LeaseTable, Resume, Settling};
use super::line::{self, LINE, Line};
use super::locks::{Denied, Held, Locks};
use super::orphans::Orphans;
use super::plain::{self, Plain};
use super::segment::{self, Body, Header, OtherVersion, Writer};
use super::store;
use super::table::{self, LogOp, Owner, Place, Refusal, Source, Table, Usage};
use crate::proto::{
    Changed, DISK_LISTING, HOLD, Ino, Lease, MAX_COMMIT_BYTES, MAX_IAT_AHEAD_SECS, Op, Opened,
    ROOT_INO, Response, Restored, WriteMode, unix_now, unix_now_ms,
};
use anyhow::{Context, bail, ensure};
use futures_util::{StreamExt, TryStreamExt};
use imbl::Vector;
use ipnet::IpNet;
use object_store::{GetResult, ObjectStore, ObjectStoreExt, PutMode, UpdateVersion};
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::fmt::Display;
use std::fs::File;
use std::io::Write;
use std::net::IpAddr;
use std::os::unix::fs::FileExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, OnceLock, PoisonError};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};
use tokio::sync::{Notify, watch};
use tokio::task::block_in_place;

/// Bucket bytes of a plain disk are fetched in ranges of at most this size, several at once.
const BUCKET_RANGE_BYTES: u64 = 1 << 20;
const CHECKPOINT_SEGMENTS: u32 = 64;
const CHECKPOINTS_KEPT: usize = 2;
const DUMP_BYTES_PER_INODE: usize = 160;
const FETCHES_AT_ONCE: usize = 16;
/// How many directory entries one `Pulled` or `Nodes` answer carries at most. A directory past
/// what is left comes without them, and the mount lists it page by page.
const ANSWER_ENTRIES: usize = 50_000;
/// How long a reading of the data dir's free space is trusted.
const FREE_SPACE_EVERY: Duration = Duration::from_secs(1);
/// How long the `pause-segment` test hook holds an upload before its put, to let another server act.
const FAULT_PAUSE: Duration = Duration::from_secs(3);
/// How often a change of a record in the store is tried while other servers write it.
pub const RECORD_TRIES: usize = 5;
const FORMAT: u32 = 11;
/// How many inode numbers a mount with delegations gets set aside at a time.
pub(super) const INO_POOL: u64 = 1 << 16;
/// How far above the numbers in use the mark goes (`State::mark`): inode numbers are given out below
/// it, and it goes up in the background once half of them are gone.
const INO_STEP: u64 = 1 << 28;
/// Where local copies of bucket objects that removed files still read are made.
const KEPT_DIR: &str = "kept";
/// The start of every S3 access key's session; revoked ones are never pruned.
pub const KEY_SESSION_PREFIX: &str = "s3-";
/// How long a new writer waits for the holder of the whole lease to share it.
const JOIN_TIMEOUT: Duration = Duration::from_secs(45);
const MAX_BACKOFF: Duration = Duration::from_secs(30);
const MIN_BACKOFF: Duration = Duration::from_millis(100);
/// How every refusal of `Disk::ready` starts.
const LISTING: &str = "the disk is still listing its bucket";
/// How often an API write that waits for a recalled delegation asks again, at the latest.
const RECALL_POLL: Duration = Duration::from_millis(50);
/// A log file is closed at this size. Its upload starts from the beginning when the connection breaks,
/// and the commits in it count as stored together.
const ROLL_BYTES: u64 = 16 << 20;
/// How far ahead of its records the active log is zeroed. A commit then overwrites zeros: an
/// fdatasync of it flushes the data alone, where one that grows the file also commits the size.
const ZERO_AHEAD: u64 = 256 << 10;
/// How long the server waits for other mounts' answers before a mount asks again.
const SETTLE_WAIT: Duration = Duration::from_millis(50);
/// How many ranges of inode numbers a disk keeps for one client: a mount uses up the one before the
/// latest, and may ask again when an answer was lost.
const RANGES_KEPT: usize = 4;
/// For how many clients that are forgotten otherwise a disk keeps their ranges of inode numbers. A mount
/// that was away for long can still send what it made with one.
const POOLS_KEPT: usize = 10_000;
const SMALL_WRITE: usize = 128 << 10;
/// How many of its latest runs a disk remembers.
const RUNS_KEPT: usize = 256;
const WAIT_AHEAD_BYTES: u64 = 8 << 20;

/// What a commit asks for: ops with the data their writes point into, in order, a whole table
/// to put in place of the live one (after saving the head as the named snapshot first, when
/// one is named), or a snapshot to take or drop.
pub enum Change<'a> {
    Ops(Vec<LogOp>, Vec<&'a [u8]>),
    Restore(Table, Option<String>),
    Snapshot(String),
    DropSnapshot(String),
}

/// The inode numbers picked for `Create` ops that came without one, and the range a `Reserve` got.
type Numbered = (Vec<Ino>, Option<(Ino, Ino)>);

/// What a commit did: the seq of the disk after it, and the inode numbers picked for its
/// `Create` ops that came without one. `created` is empty for a resend. For a shared writer,
/// `delegated` and `inos` are what `Response::Committed` says. `time_ns` is the time of its
/// record, the ctime of every inode it changed; 0 for a resend.
pub struct Committed {
    pub seq: u64,
    pub created: Vec<Ino>,
    pub delegated: Vec<Ino>,
    pub inos: Option<(Ino, Ino)>,
    pub time_ns: i64,
}

/// What one garbage collection round did.
#[derive(Default, Serialize)]
pub struct Collected {
    pub deleted: usize,
    pub condemned: usize,
    pub segments: usize,
}

/// An open disk. Shared by every connection and API call that uses it. `store` holds its
/// segments and checkpoints: the server's store, or for a plain disk one under the data dir,
/// whose directory is `local_store` when the store is a `file://` one.
pub struct Disk {
    pub id: String,
    pub plain: Option<Plain>,
    /// For a managed disk made over an existing bucket: the import of that bucket.
    pub import: Option<Arc<super::import::Import>>,
    commit_kick: Notify,
    /// Commits and fsync latencies since the disk opened, for `/metrics`.
    pub counters: super::metrics::DiskCounters,
    /// Mount connections to this disk now, notification connections included.
    connections: Arc<AtomicUsize>,
    checkpoint_bytes: Mutex<Option<u64>>,
    /// What the store has as the disk's usage, to write it only when it changed.
    measured: Mutex<Option<Measured>>,
    mounts: Mounts,
    flush_kick: Notify,
    /// What the operator calls the disk. Kept in the store.
    label: Mutex<Option<String>>,
    /// When a request or connection last asked for the disk, for closing idle ones.
    last_used: Mutex<Instant>,
    /// Set when the server closes the disk for being idle: its tasks stop and it takes no
    /// more commits; the next request opens it again.
    retired: AtomicBool,
    /// The uploader and the bucket mirror, awaited when the disk is closed.
    tasks: Mutex<Vec<tokio::task::JoinHandle<()>>>,
    /// The most the disk may hold. Kept in the store.
    limits: Mutex<DiskLimits>,
    lease_kick: Notify,
    local_store: Option<PathBuf>,
    maintenance: tokio::sync::Mutex<Maintenance>,
    owner: OnceLock<OwnerRecord>,
    /// Tokens issued before this, in Unix seconds, are refused. Kept in the store.
    revoked: watch::Sender<Arc<Revocation>>,
    /// Held while a revocation, the access record, the label or the limits are written to the
    /// store, so the store keeps the latest one.
    revoking: tokio::sync::Mutex<()>,
    /// Immutability, the address allowlist and the one-use sessions used. Kept in the store.
    access: watch::Sender<Arc<Access>>,
    /// True once the store has all that was acknowledged before `Ack::Store` took force. Held while the
    /// rule changes.
    all_stored: tokio::sync::Mutex<bool>,
    /// How the uploads to the store are doing. A plain disk's own store is in the data dir.
    line: Arc<Line>,
    pub birth: Birth,
    shared: Arc<Shared>,
    state: Mutex<State>,
    store: Arc<dyn ObjectStore>,
    /// Whether it was in the trash when it was opened.
    pub standing: Standing,
    sync: Mutex<SyncState>,
    synced: Condvar,
    upload_gate: tokio::sync::Mutex<()>,
    uploaded: watch::Sender<u64>,
    /// Wakes the notification connections of the disk: after a commit, a recall or a flush
    /// asked of the writers.
    watchers: watch::Sender<()>,
}

/// A connection's place among a disk's connections, and a mount's among its mounts, given
/// back when it is dropped.
pub struct Connected {
    count: Arc<AtomicUsize>,
    mount: Option<(u64, Mounts)>,
}

/// The request connections of a disk's mounts, by connection number.
type Mounts = Arc<Mutex<HashMap<u64, Mount>>>;

impl Drop for Connected {
    fn drop(&mut self) {
        self.count.fetch_sub(1, Ordering::SeqCst);
        if let Some((connection, mounts)) = &self.mount {
            mounts
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .remove(connection);
        }
    }
}

/// The request connection of one mount, as `GET /v1/disks/{id}/clients` shows it. `client`
/// is its name among the writers (`ro:` before it for a read-only one).
pub struct Mount {
    pub address: String,
    pub client: String,
    pub connected_at: u64,
    pub io: Arc<Io>,
    pub sub: Option<String>,
    pub write: bool,
}

/// What one connection asked for and moved, counted as it goes.
#[derive(Default)]
pub struct Io {
    pub bytes_in: AtomicU64,
    pub bytes_out: AtomicU64,
    pub commits: AtomicU64,
    pub requests: AtomicU64,
}

/// One mount in `Disk::clients`, with the lease it works under now.
#[derive(Serialize)]
pub struct ClientStatus {
    pub address: String,
    pub bytes_in: u64,
    pub bytes_out: u64,
    pub client: String,
    pub commits: u64,
    pub connected_at: u64,
    pub delegations: usize,
    pub lease: &'static str,
    pub requests: u64,
    pub sub: Option<String>,
    pub write: bool,
}

/// Who writes a disk now, for `GET /v1/disks/{id}/leases`.
#[derive(Serialize)]
pub struct LeaseStatus {
    pub delegations: Vec<DelegationStatus>,
    /// The holder of the whole lease when it holds the disk exclusively.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub exclusive: Option<String>,
    pub whole: Option<String>,
    pub writers: Vec<WriterStatus>,
}

#[derive(Serialize)]
pub struct DelegationStatus {
    pub dir: Ino,
    pub holder: String,
    pub path: Option<String>,
    pub recalled: bool,
}

/// A writer, `connected` false while its connection is gone and it is within the grace.
#[derive(Serialize)]
pub struct WriterStatus {
    pub client: String,
    pub connected: bool,
}

/// The table of a disk at `seq`: the body of a checkpoint or snapshot object. `writers` is
/// filled in checkpoints only.
#[derive(Deserialize, Serialize)]
pub struct Dump {
    pub format: u32,
    pub seq: u64,
    pub writers: Writers,
    pub table: Table,
}

/// The content of one file at one moment, for reading without holding the disk lock. `kept` is
/// a local copy of the `source` object, which bucket bytes are then read from.
#[derive(Clone)]
pub struct FileView {
    pub size: u64,
    disks: Vector<String>,
    extents: ExtentMap,
    kept: Option<Arc<File>>,
    source: Option<Box<Source>>,
}

/// What a disk made now starts with.
fn birth() -> Result<Birth, Refusal> {
    Ok(Birth {
        identity: super::random_id().map_err(storage)?,
        tokens_from: unix_now_ms() + 1,
    })
}

/// The most a disk may hold, set by the operator. None is no limit.
#[derive(Clone, Copy, Debug, Default, Deserialize, PartialEq, Eq, Serialize)]
pub struct DiskLimits {
    pub bytes: Option<u64>,
    pub inodes: Option<u64>,
}

/// What every disk of this server shares. `local_store` is the directory of a `file://` store.
/// `pending_pins` holds, per disk, the segments that branches not yet in the store point into.
/// `plain_quiet` and `plain_relist` time the bucket mirror of plain disks.
pub struct Shared {
    pub cache: SegCache,
    pub checkpoint_every: Duration,
    pub instance: String,
    pub local_store: Option<PathBuf>,
    pub pending_pins: Mutex<HashMap<String, HashMap<String, HashSet<u64>>>>,
    pub plain_quiet: Duration,
    pub plain_relist: Duration,
    /// Bytes a plain disk may hold that its bucket does not have yet.
    pub plain_backlog_cap: u64,
    /// Which buckets beyond public endpoints a plain disk may use.
    pub plain_reach: plain::Reach,
    /// How long a client must have been gone before its commit ids may be forgotten.
    pub evict_after: Duration,
    pub store: Arc<dyn ObjectStore>,
    pub upload_delay: Duration,
    /// The longest a mount token may live, `exp - iat` in seconds: a longer one is refused.
    pub max_token_life: u64,
    /// How much of a customer's bucket one listing may take in, and how long a request waits.
    pub listing: plain::ListingCaps,
    /// The most named checkpoints one disk may have; 0 for no cap.
    pub max_snapshots: u64,
    /// Where disks keep their logs, and the free space below which no commit is taken.
    pub data_dir: PathBuf,
    pub min_free: u64,
    /// The free space of `data_dir` and when it was read.
    pub free: Mutex<Option<(Instant, u64)>>,
    pub imports: super::import::Registry,
}

impl Shared {
    /// How long after its revocation a session stays listed: until every token issued for it
    /// before then has expired, one stamped ahead by as much as admission takes too, and the grace
    /// of its last connection has run out.
    pub fn revocation_kept(&self) -> u64 {
        self.max_token_life
            .saturating_add(MAX_IAT_AHEAD_SECS)
            .saturating_add(super::conn::TOKEN_GRACE.as_secs())
    }

    /// Refuses one more snapshot on a disk that has `held`, once that is `--max-snapshots`.
    fn admits_snapshot(&self, held: usize) -> Result<(), Refusal> {
        match self.max_snapshots > 0 && held as u64 >= self.max_snapshots {
            true => Err(Refusal::new(
                libc::EDQUOT,
                &format!(
                    "the disk has {held} checkpoints, the most this server keeps for one (--max-snapshots): delete one first"
                ),
            )),
            false => Ok(()),
        }
    }

    /// True while the data dir has `min_free` bytes free, read at most once a second.
    pub fn has_room(&self) -> bool {
        let mut free = self.free.lock().unwrap_or_else(PoisonError::into_inner);
        let now = Instant::now();
        let bytes = match *free {
            Some((at, bytes)) if now.duration_since(at) < FREE_SPACE_EVERY => bytes,
            _ => {
                let bytes = free_bytes(&self.data_dir).unwrap_or(u64::MAX);
                *free = Some((now, bytes));
                bytes
            }
        };

        bytes >= self.min_free
    }
}

/// `ANSWER_ENTRIES`, or so few that nearly every directory comes without its entries, for the tests.
pub fn answer_entries() -> usize {
    match crate::server::standing_fault("few-entries") {
        true => 1,
        false => ANSWER_ENTRIES,
    }
}

/// Bytes an unprivileged process may still write in the filesystem of `path`.
pub fn free_bytes(path: &Path) -> Option<u64> {
    use std::os::unix::ffi::OsStrExt;
    let name = std::ffi::CString::new(path.as_os_str().as_bytes()).ok()?;
    let mut stat: libc::statvfs = unsafe { std::mem::zeroed() };
    if unsafe { libc::statvfs(name.as_ptr(), &mut stat) } != 0 {
        return None;
    }

    let bytes = u128::from(stat.f_bavail) * u128::from(stat.f_frsize);

    Some(u64::try_from(bytes).unwrap_or(u64::MAX))
}

#[derive(Serialize)]
pub struct SnapshotInfo {
    pub name: String,
    pub created: String,
    pub in_store: bool,
}

/// What a disk holds, for `GET /v1/disks?usage=1`. Kept in the store when the disk closes and
/// at each checkpoint, so it is known of a disk that is not open.
#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub struct Measured {
    pub bytes: u64,
    pub owned_bytes: u64,
    pub shared_bytes: u64,
    pub inodes: u64,
}

/// `in_store` is true when the store holds everything this disk was asked to keep.
#[derive(Serialize)]
pub struct Status {
    pub id: String,
    #[serde(flatten)]
    pub birth: Birth,
    pub head_seq: u64,
    pub uploaded_seq: u64,
    pub in_store: bool,
    /// For how long the store, or the bucket of a plain disk, has taken nothing that waits for it.
    pub store_behind_secs: u64,
    pub gc_horizon: u64,
    pub inodes: usize,
    /// The sum of the file sizes.
    pub bytes: u64,
    /// File data in this disk's own segments or bucket: what it adds to the store.
    pub owned_bytes: u64,
    /// File data a branch still reads from the segments of the disk it branched from.
    pub shared_bytes: u64,
    /// Bytes of the disk's segments that only its checkpoints still read, as the latest garbage
    /// collection found them. None before the first since the disk opened.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub checkpoint_bytes: Option<u64>,
    pub next_ino: Ino,
    /// The client that holds the whole lease. None while the disk is shared or not mounted.
    pub lease_holder: Option<String>,
    pub writers: usize,
    /// How many directory subtrees a shared writer changes alone.
    pub delegations: usize,
    pub fenced: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub label: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub limits: Option<DiskLimits>,
    /// For a disk over a bucket, plain or an import: false until the bucket was listed once, and
    /// why the latest try of that failed. Until then nothing but the disk's settings is served.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub listed: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub listing_error: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub plain: Option<plain::Status>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub import: Option<super::import::Status>,
    /// Which tokens the disk refuses, for anyone that checks tokens of this disk itself. Left out
    /// of a create's answer: the list may be long, and a create may be asked for each command.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub revoked: Option<Revocation>,
    /// When durable commits are acknowledged.
    pub ack: Ack,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub immutable: bool,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub allowed_ips: Vec<IpNet>,
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub consumed: BTreeMap<String, Consumed>,
}

/// One stretch of the change feed: what the commits after `since` up to `to` changed, as the
/// head has it. `more` while commits after `to` wait for the next call.
#[derive(Serialize)]
pub struct ChangeFeed {
    /// Another one than the caller had means another disk: walk it again.
    pub identity: String,
    pub since: u64,
    pub to: u64,
    pub head_seq: u64,
    pub more: bool,
    pub changes: Vec<FeedChange>,
}

/// One path in the change feed: `change` is `created`, `changed` or `removed`; a path that is
/// there has the version of its inode now. A directory whose entries changed is `changed`; a
/// removed directory took everything under its path with it.
#[derive(Serialize)]
pub struct FeedChange {
    pub path: String,
    pub change: &'static str,
    pub kind: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub version: Option<String>,
}

/// What a disk remembers about the clients that wrote it: per client the id and seq of its
/// last commit, so a resend is spotted, and who changed the tree last, so a client that comes
/// back with changes made on an older tree is spotted. `other_seq` is the latest change by
/// anyone but `changed_by`. `pools` are the latest ranges `[first, end)` of inode numbers set aside for a
/// client. `runs` are the latest runs. `restored` and `latest_ns`,
/// the time of the latest record, are not in checkpoints, so after a restart only replayed records
/// count.
#[derive(Clone, Deserialize, Serialize)]
pub struct Writers {
    changed_by: Option<String>,
    changed_seq: u64,
    last: HashMap<String, (u64, u64)>,
    other_seq: u64,
    pools: HashMap<String, VecDeque<(Ino, Ino)>>,
    runs: VecDeque<Run>,
    #[serde(skip)]
    restored: Option<Restored>,
    #[serde(skip)]
    latest_ns: i64,
}

/// One time that a server had the disk open, from `seq` on. `first_ino` is the first inode number it
/// may give out, above all that any run before gave out, so it names the run too.
#[derive(Clone, Copy, Debug, Default, Deserialize, PartialEq, Eq, Serialize)]
struct Run {
    first_ino: Ino,
    seq: u64,
}

/// The log file that commits are appended to. Past `len` it holds zeros up to `zeroed`, written
/// ahead, so a commit overwrites zeros and its fdatasync flushes data, not a new file size.
struct Active {
    obj: u64,
    file: Arc<File>,
    len: u64,
    zeroed: u64,
}

/// A snapshot put or delete that the store has not seen yet. It may run once the store has
/// the log up to `seq`.
#[derive(Clone)]
struct Lifecycle {
    seq: u64,
    name: String,
    put: bool,
}

/// Held by everything that decides which segments are alive: snapshot, branch, restore and
/// garbage collection. `condemned` are segments the last collection found dead; they are
/// deleted when the next one still finds them dead, which gives running reads time to finish.
#[derive(Default)]
struct Maintenance {
    condemned: HashSet<u64>,
    snapshot_segments: HashMap<String, HashSet<u64>>,
}

/// Which server instance may write the disk. A newer epoch in the store fences this one. Every inode
/// number it gives out is below `mark`: the next owner starts there. `run` is the latest one, there before
/// its first answer: what an earlier run has after its begin, in the store or a data dir, was lost to it.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Serialize)]
struct OwnerRecord {
    #[serde(default)]
    format: u32,
    instance: String,
    epoch: u64,
    birth: Birth,
    #[serde(default)]
    mark: Ino,
    #[serde(default)]
    run: Run,
}

/// What a disk gets when it is made and keeps for its life.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub struct Birth {
    /// Drawn at random: tells the disk from every other that has or had its id.
    pub identity: String,
    /// Tokens and keys issued before this, in Unix milliseconds, were for an earlier disk of this id:
    /// the millisecond after it was made.
    pub tokens_from: u64,
}

/// The state of a disk after some record: what recovery rebuilds and a checkpoint stores.
#[derive(Clone)]
struct Point {
    seq: u64,
    table: Table,
    writers: Writers,
}

/// What recovery has rebuilt so far. `latest` is the latest run that the owner object knew.
#[derive(Clone)]
struct Recovered {
    head: Point,
    latest: Run,
    lifecycle: VecDeque<Lifecycle>,
    snapshots: BTreeMap<String, Snapshot>,
}

/// A closed log file waiting for upload, with the disk as it was at its last record.
struct Sealed {
    obj: u64,
    file: Arc<File>,
    point: Point,
}

/// The start of a disk that is not in the store yet: a new disk or a branch. It lives in the
/// `seed` file of the disk's local directory until the uploader has published it.
#[derive(Clone, Deserialize, Serialize)]
struct Seed {
    birth: Birth,
    seq: u64,
    table: Table,
}

/// A disk as a caller saw it. The seq of one made again under the same id starts at 0 too, so only both
/// together say that nothing changed since.
#[derive(Clone, Debug)]
pub struct Seen {
    pub seq: u64,
    pub identity: String,
}

/// Whether a disk is in the trash and what may take it out or put it in, as the store keeps it. One
/// record, so that the fence and what came with it are kept or lost together.
#[derive(Clone, Copy, Debug, Default, Deserialize, PartialEq, Eq, Serialize)]
pub struct Standing {
    /// When it went to the trash, in Unix milliseconds. None when it is not in there.
    pub deleted_at: Option<u64>,
    /// The highest fence of a delete, purge or undelete that was accepted.
    pub fence: u64,
    /// Set before the first object of a purged disk goes: it does not come back from then on.
    pub purging: bool,
    /// With `purging`: the files of a plain disk go from its bucket too.
    #[serde(default)]
    pub files: bool,
}

/// When a durable commit of a disk is acknowledged: once its log record is synced in the data
/// dir (`local`, the default), or once the segment holding it is in the store (`store`), so
/// losing the data dir loses no acknowledged write and another server can take the disk over
/// from the store alone.
#[derive(Clone, Copy, Debug, Default, Deserialize, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Ack {
    #[default]
    Local,
    Store,
}

/// Who may use a disk besides what its tokens say, as its store keeps it: `immutable` refuses
/// every change; `allowed_ips`, when not empty, the networks mounts may come from (a token
/// with `anywhere` mounts from any); `consumed` the one-use sessions that mounted, by session.
/// `ack` is when its durable commits are acknowledged. `principals` are the workload
/// identities that mount it without a token (`identity.rs`).
#[derive(Clone, Debug, Default, Deserialize, PartialEq, Eq, Serialize)]
pub struct Access {
    #[serde(default)]
    pub ack: Ack,
    #[serde(default)]
    pub immutable: bool,
    #[serde(default)]
    pub allowed_ips: Vec<IpNet>,
    #[serde(default)]
    pub consumed: BTreeMap<String, Consumed>,
    #[serde(default)]
    pub principals: Vec<super::identity::Principal>,
}

impl Access {
    /// True when a mount from `peer` may use the disk.
    pub fn admits(&self, peer: IpAddr, anywhere: bool) -> bool {
        let peer = peer.to_canonical();

        anywhere
            || self.allowed_ips.is_empty()
            || self.allowed_ips.iter().any(|net| net.contains(&peer))
    }
}

/// The mount a one-use session went to: its client id, when in Unix seconds, and when the
/// token expires, after which the entry is dropped: admission refuses the token by then.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub struct Consumed {
    pub client: String,
    pub at: u64,
    pub exp: u64,
}

#[derive(Deserialize, Serialize)]
struct LabelRecord {
    label: String,
}

/// The revocation of a disk as the store keeps it: tokens issued before `before`, every token of the
/// sessions in `subs`, and the tokens of a session in `sub_before` issued before its time there. Times
/// are in Unix milliseconds. `revoked_at` says when each of `subs` was revoked, in Unix seconds; a
/// record from before it had them counts its sessions as revoked when it was read.
#[derive(Clone, Debug, Default, Deserialize, PartialEq, Eq, Serialize)]
pub struct Revocation {
    pub before: u64,
    #[serde(default)]
    pub subs: BTreeSet<String>,
    #[serde(default)]
    pub sub_before: BTreeMap<String, u64>,
    #[serde(default)]
    pub revoked_at: BTreeMap<String, u64>,
}

impl Revocation {
    /// True when a token issued at `iat_ms` for session `sub` is refused.
    pub fn refuses(&self, iat_ms: u64, sub: Option<&str>) -> bool {
        let ended = |sub| {
            self.subs.contains(sub)
                || self
                    .sub_before
                    .get(sub)
                    .is_some_and(|before| iat_ms < *before)
        };

        iat_ms < self.before || sub.is_some_and(ended)
    }

    /// Forgets the mount sessions revoked more than `keep` seconds before `now`. With `keep` the
    /// longest a token may live plus the furthest ahead it may be stamped plus the grace of a live
    /// connection, every token of such a session issued before its revocation has expired, so
    /// admission refuses it anyway. S3 key sessions stay: a key may live longer than any mount token.
    pub fn pruned(&self, now: u64, keep: u64) -> Revocation {
        let mut kept = Revocation {
            before: self.before,
            subs: BTreeSet::new(),
            sub_before: self.sub_before.clone(),
            revoked_at: BTreeMap::new(),
        };
        let counts = |sub: &str, at: u64| {
            sub.starts_with(KEY_SESSION_PREFIX) || at.saturating_add(keep) >= now
        };
        kept.sub_before
            .retain(|sub, before| counts(sub, before.div_ceil(1000)));
        for sub in &self.subs {
            let at = self.revoked_at.get(sub).copied().unwrap_or(now);
            if counts(sub, at) {
                kept.subs.insert(sub.clone());
                kept.revoked_at.insert(sub.clone(), at);
            }
        }

        kept
    }
}

/// One snapshot. `table` is held while the store does not have the snapshot object yet.
#[derive(Clone)]
struct Snapshot {
    created_ns: i64,
    seq: Option<u64>,
    table: Option<Table>,
}

struct State {
    active: Option<Active>,
    changes: Changes,
    /// The time of the latest record. The next one is later, even when the wall clock went
    /// back, so a changed inode always gets a new ctime: its version for the file API.
    clock_ns: i64,
    closed: bool,
    /// Set while the disk is being deleted: no writable mount may join.
    deleting: bool,
    /// Why the disk takes no more commits: another server took it over, or the log could not
    /// be made durable. None while it is healthy.
    fenced: Option<Refusal>,
    gc_horizon: u64,
    head: Point,
    leases: LeaseTable,
    lifecycle: VecDeque<Lifecycle>,
    /// Every inode number that was ever given out is below it. It is kept, in the data dir and in the
    /// owner object once there is one, before any number is given out, so what the server loses with
    /// its machine or its data dir, the next run starts above all of them.
    mark: Ino,
    orphans: Orphans,
    locks: Locks,
    /// What the files of the head's tree hold, kept up to date by each record.
    usage: Usage,
    /// Per client: its live connections, and when the last one ended.
    connected: HashMap<String, (usize, Instant)>,
    /// Per client that loads its table lazily: the directories it asked for the entries of. A
    /// pull sends it the entries of those only. A client not in here gets every directory's.
    listed: HashMap<String, HashSet<Ino>>,
    /// Where a plain disk's excluded prefixes sit in the head's tree, once a commit asked.
    placed: Option<Placed>,
    /// After a change of a plain disk's patterns, the writers that said they keep to the new ones:
    /// nobody works ahead until all have. None once they did.
    ruled: Option<HashSet<String>>,
    sealed: VecDeque<Sealed>,
    snapshots: BTreeMap<String, Snapshot>,
    unpublished: Option<Seed>,
    /// When the oldest commit that the uploader has not picked up yet was made.
    waiting_since: Option<Instant>,
}

impl State {
    /// After a checkpoint at `covered`: forgets the commit ids of clients it holds that have no
    /// live connection and have been gone for `gone`, so the remembered clients stay few. A
    /// client back later than that gets `last_commit` 0, as a new one does.
    fn evict_clients(&mut self, covered: u64, gone: Duration) {
        let now = Instant::now();
        let connected = &mut self.connected;
        connected
            .retain(|_, (count, left)| *count > 0 || now.saturating_duration_since(*left) < gone);
        self.listed
            .retain(|client_id, _| connected.contains_key(client_id));
        let writers = &self.leases;
        let keep = |client_id: &str| connected.contains_key(client_id) || writers.knows(client_id);
        self.head.writers.evict(covered, keep);
    }
}

/// `failed` once an fsync of the log failed: no later sync can tell what reached the disk.
/// `stored_seq` is the latest seq whose segment is in the store.
struct SyncState {
    failed: bool,
    leader: bool,
    stored_seq: u64,
    synced_seq: u64,
}

impl Disk {
    /// Makes a new disk that starts as a copy of this one, at a snapshot or at the head. No file
    /// data is copied: the new table points at this disk's segments. The branch is durable on
    /// local disk when this returns and reaches the store in the background. Returns its
    /// starting seq.
    pub async fn branch(&self, new_id: &str, from_snapshot: Option<&str>) -> Result<u64, Refusal> {
        if from_snapshot.is_none() {
            self.flush_mounts().await?;
        }
        let _maintenance = self.maintenance.lock().await;
        let (table, seq) = match from_snapshot {
            Some(name) => self.snapshot_table(name).await?,
            None => self.head(),
        };
        block_in_place(|| self.wait_durable(seq.min(self.head().1))).map_err(storage)?;
        let seed = Seed {
            birth: birth()?,
            seq: seq,
            table: table.branch(new_id),
        };
        block_in_place(|| {
            pin_seed(&self.shared, new_id, &seed.table);
            match write_seed(&self.shared, new_id, &seed) {
                Ok(true) => Ok(seq),
                Ok(false) => Err(Refusal::new(libc::EEXIST, "disk already exists")),
                Err(error) => {
                    unpin(&self.shared, new_id);
                    Err(storage(error))
                }
            }
        })
    }

    /// Starts a delete: refused while a writable mount is connected or within its grace. From then on no
    /// writable mount may join and nobody's change is taken (`commit_with`), until `cancel_delete`. When
    /// the disk is not as `seen`, nothing starts and this answers the seq it stands at, mounted or not.
    pub fn begin_delete(&self, seen: Option<&Seen>) -> Result<Option<u64>, Refusal> {
        let mut state = self.lock();
        let seq = state.head.seq;
        if seen.is_some_and(|seen| seen.seq != seq || seen.identity != self.birth.identity) {
            return Ok(Some(seq));
        }
        if state.leases.busy(Instant::now()) {
            return Err(Refusal::new(libc::EBUSY, "a client has the disk mounted"));
        }
        state.deleting = true;

        Ok(None)
    }

    /// Lets writers in again after a delete that did not go through.
    pub fn cancel_delete(&self) {
        self.lock().deleting = false;
    }

    /// Deletes segment objects that nothing points into any more: not the head, not a snapshot,
    /// not a branch. A segment goes only when two rounds in a row found it dead and a checkpoint
    /// covers it, so recovery never needs to replay it. Nothing is compacted.
    pub async fn collect(&self) -> Result<Collected, Refusal> {
        let maintenance = self.maintenance.lock().await;

        self.sweep(maintenance).await
    }

    /// Validates, logs and applies one change. `build` runs under the disk lock: it checks the
    /// caller's lease and may read the table to decide what to change. `origin` is the mount
    /// client and its commit id: an id that was applied before is answered and not applied
    /// again. `seen` is the seq the mount's tree stands at: a change it made before it took in
    /// the latest restore is refused with ESTALE. Call from blocking context.
    pub fn commit<'a>(
        &self,
        durable: bool,
        origin: Option<(&str, u64)>,
        seen: Option<u64>,
        build: impl FnOnce(&LeaseTable, &Table) -> Result<Change<'a>, Refusal>,
    ) -> Result<Committed, Refusal> {
        self.commit_with(durable, origin, |state| {
            let restored = state
                .head
                .writers
                .restored
                .map_or(0, |restored| restored.seq);
            if seen.is_some_and(|seen| seen < restored) {
                return Err(Refusal::new(
                    libc::ESTALE,
                    "the disk was restored after this mount last looked",
                ));
            }

            build(&state.leases, &state.head.table)
        })
    }

    /// `commit` for a mount whose changes are taken one by one: `build` is told how much room there is.
    pub fn commit_each<'a>(
        &self,
        origin: (&str, u64),
        seen: u64,
        build: impl FnOnce(&LeaseTable, &Table, &Room) -> Result<Change<'a>, Refusal>,
    ) -> Result<Committed, Refusal> {
        self.commit_with(false, Some(origin), |state| {
            let restored = state.head.writers.restored;
            if restored.is_some_and(|restored| seen < restored.seq) {
                return Err(Refusal::new(
                    libc::ESTALE,
                    "the disk was restored after this mount last looked",
                ));
            }
            let admits = |placed: Option<&Placed>, table: &Table, op: &LogOp| {
                let op = std::slice::from_ref(op);
                check_inos(state, origin.0, op)?;

                match &self.plain {
                    Some(plain) => plain.check_namespace(placed, table, op),
                    None => Ok(None),
                }
            };
            let plain = self.plain.as_ref();
            let room = Room {
                admits: &admits,
                bytes: state.usage.bytes,
                limits: self.limits(),
                resent: origin.1 <= state.head.writers.last_commit(origin.0),
                placed: plain
                    .and_then(|plain| plain.placement(state.placed.as_ref(), &state.head.table)),
            };

            build(&state.leases, &state.head.table, &room)
        })
    }

    /// Looks at the disk as it stands, with no commit in between.
    pub fn look<T>(&self, look: impl FnOnce(&LeaseTable, &Table) -> T) -> T {
        let state = self.lock();

        look(&state.leases, &state.head.table)
    }

    /// Commits a change that does not come from a mount as one more shared writer: waits until
    /// no mount holds the whole lease or a delegation the change reaches into, and asks again
    /// when a mount took one between that wait and the commit.
    pub async fn commit_shared<'a>(
        &self,
        origin: Option<(&str, u64)>,
        build: impl Fn(&Table) -> Result<Change<'a>, Refusal>,
    ) -> Result<Committed, Refusal> {
        self.commit_settled(origin, |_| None, build).await
    }

    /// `commit_shared` for a change that `build` makes on a condition on the file `target` names:
    /// every mount commits what it held first and holds back its writes to that file until the
    /// commit, so the condition sees all that was written before it. None for no condition.
    pub async fn commit_settled<'a>(
        &self,
        origin: Option<(&str, u64)>,
        target: impl Fn(&Table) -> Option<Ino>,
        build: impl Fn(&Table) -> Result<Change<'a>, Refusal>,
    ) -> Result<Committed, Refusal> {
        let give_up = Instant::now() + JOIN_TIMEOUT;
        let mut held: Vec<Ino> = Vec::new();
        loop {
            self.share().await?;
            let changed = self.lease_kick.notified();
            tokio::pin!(changed);
            changed.as_mut().enable();
            let edited = target(&self.head().0);
            held.extend(edited.filter(|ino| !held.contains(ino)));
            let commit = || {
                self.commit(true, origin, None, |leases, table| {
                    if leases.whole().is_some() {
                        return Err(Refusal::new(libc::EAGAIN, "a client holds the whole lease"));
                    }
                    if target(table).is_some_and(|ino| !leases.settled(ino, None, Instant::now())) {
                        return Err(unsettled());
                    }
                    build(table)
                })
            };
            let committed = match edited.map(|ino| self.hold(ino, None)) {
                Some(Err(refusal)) => Err(refusal),
                Some(Ok(())) | None => block_in_place(commit),
            };
            match committed {
                Err(refusal) if refusal.code == libc::EAGAIN && Instant::now() < give_up => {
                    tokio::select! {
                        _ = changed => {}
                        _ = tokio::time::sleep(RECALL_POLL) => {}
                    }
                }
                other => {
                    for ino in held {
                        self.unhold(ino, None);
                    }
                    return other;
                }
            }
        }
    }

    /// Deletes a snapshot. Durable on local disk when this returns; the object leaves the store
    /// in the background.
    pub async fn delete_snapshot(&self, name: &str) -> Result<(), Refusal> {
        let mut maintenance = self.maintenance.lock().await;
        block_in_place(|| {
            self.commit_with(true, None, |state| {
                match state.snapshots.contains_key(name) {
                    true => Ok(Change::DropSnapshot(name.to_string())),
                    false => Err(Refusal::new(libc::ENOENT, "no such snapshot")),
                }
            })
        })?;
        maintenance.snapshot_segments.remove(name);

        Ok(())
    }

    /// Deletes the disk from the store and from local disk. The caller checks leases and children.
    /// The disk is closed from the start, and stays closed when this fails partway: calling it
    /// again removes what is left.
    pub async fn destroy(&self) -> Result<(), Refusal> {
        let ancestors: Vec<String> = {
            let mut state = self.lock();
            state.closed = true;
            let own = state.head.table.own_disk() as usize;

            state.head.table.disks.iter().take(own).cloned().collect()
        };
        self.flush_kick.notify_one();
        // Whoever writes to the store under one of these is done, or finds the disk closed: a
        // disk made again under this id has its objects at the same names.
        let _maintenance = self.maintenance.lock().await;
        let _gate = self.upload_gate.lock().await;
        let _changing = self.revoking.lock().await;
        let store = &self.store;
        let checkpoints = store::ckpts(&self.id);
        let mut objects = store::list(store.as_ref(), &store::disk_root(&self.id))
            .await
            .map_err(storage)?;
        objects.sort_by_key(|meta| meta.location.prefix_matches(&checkpoints));
        // Goes last: until then it says that this is what a purge left.
        let standing = store::standing(&self.id);
        objects.retain(|meta| meta.location != standing);
        for meta in objects {
            store.delete(&meta.location).await.map_err(storage)?;
            if super::fault("crash-mid-purge") {
                std::process::abort();
            }
        }
        for ancestor in ancestors {
            let _ = store.delete(&store::child(&ancestor, &self.id)).await;
        }
        if super::fault("crash-before-purged") {
            std::process::abort();
        }
        delete_standing(store.as_ref(), &self.id)
            .await
            .map_err(storage)?;
        unpin(&self.shared, &self.id);
        let _ = std::fs::remove_dir_all(self.shared.cache.disk_dir(&self.id));
        self.shared.cache.drop_disk(&self.id);

        Ok(())
    }

    /// Pushes everything to the store now and waits for it, and for a plain disk every file to
    /// its bucket too. For shutdown and for deleting a plain disk, so removed files that mounts
    /// held go now: they do not outlive the process anyway.
    pub async fn flush(&self) -> Result<(), Refusal> {
        self.lock().orphans = Orphans::default();

        self.push().await
    }

    /// Pushes everything to the store now and waits for it, and for a plain disk every file to
    /// its bucket too.
    pub async fn push(&self) -> Result<(), Refusal> {
        seal(&mut self.lock());
        self.flush_kick.notify_one();
        if let Some(plain) = &self.plain {
            plain.hurry();
        }
        let began = Instant::now();
        while !self.status().in_store || self.plain_pending() > 0 {
            let patient = self.lines().map(|line| line.patient_until(began)).max();
            if patient < Some(Instant::now()) || self.lock().fenced.is_some() {
                return Err(Refusal::new(
                    libc::EAGAIN,
                    "the store did not take everything in time",
                ));
            }
            tokio::time::sleep(Duration::from_millis(20)).await;
        }

        Ok(())
    }

    /// The branches that still read this disk's segments, sorted.
    pub async fn children(&self) -> Result<Vec<String>, Refusal> {
        let mut children: BTreeSet<String> = {
            let pins = self.shared.pending_pins.lock();
            let pins = pins.unwrap_or_else(PoisonError::into_inner);
            let pending = pins.get(&self.id).into_iter();
            pending.flat_map(|pins| pins.keys().cloned()).collect()
        };
        let markers = store::list(self.store.as_ref(), &store::children(&self.id))
            .await
            .map_err(storage)?;
        let marked = markers
            .iter()
            .filter_map(|marker| marker.location.filename());
        children.extend(marked.map(str::to_string));

        Ok(children.into_iter().collect())
    }

    /// The table and seq right now. Cheap: the table shares structure with the live one.
    pub fn head(&self) -> (Table, u64) {
        let state = self.lock();

        (state.head.table.clone(), state.head.seq)
    }

    /// Notes that a request or connection asked for the disk.
    pub fn used(&self) {
        *self
            .last_used
            .lock()
            .unwrap_or_else(PoisonError::into_inner) = Instant::now();
    }

    /// When a request or connection last asked for the disk.
    pub fn last_used(&self) -> Instant {
        *self
            .last_used
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
    }

    /// True when the disk can be closed and opened again later losing nothing: no connection,
    /// no writer within its grace, no removed file kept, everything in the store and, for a
    /// plain disk, in the bucket.
    pub fn quiet(&self) -> bool {
        if self.connections.load(Ordering::SeqCst) > 0 {
            return false;
        }
        {
            let mut state = self.lock();
            if state.leases.busy(Instant::now()) || !state.orphans.is_empty() || state.closed {
                return false;
            }
        }

        let importing = self.import.as_ref().is_some_and(|import| import.busy());

        self.status().in_store && self.plain_pending() == 0 && !importing
    }

    /// Stops the disk's tasks and waits for them. Called once it is out of the server's map.
    pub async fn retire(&self) {
        self.retired.store(true, Ordering::SeqCst);
        self.flush_kick.notify_one();
        if let Some(plain) = &self.plain {
            plain.changed();
        }
        if let Some(import) = &self.import {
            import.changed();
        }
        let tasks = std::mem::take(&mut *self.tasks.lock().unwrap_or_else(PoisonError::into_inner));
        for task in tasks {
            let _ = task.await;
        }
        self.keep_usage().await;
    }

    /// What the disk holds now.
    pub fn measure(&self) -> Measured {
        let state = self.lock();

        Measured {
            bytes: state.usage.bytes,
            owned_bytes: state.usage.owned,
            shared_bytes: state.usage.shared,
            inodes: state.head.table.inodes.len() as u64,
        }
    }

    /// Puts what the disk holds in the store when it changed since the last time, for a server
    /// that lists the disk without opening it. Best effort: a failure only makes it older.
    pub async fn keep_usage(&self) {
        let now = self.measure();
        let kept = *self.measured.lock().unwrap_or_else(PoisonError::into_inner);
        let Ok(_changing) = self.changing().await else {
            return;
        };
        if kept == Some(now) || self.lock().fenced.is_some() {
            return;
        }
        let Ok(bytes) = serde_json::to_vec(&now) else {
            return;
        };
        match self.store.put(&store::usage(&self.id), bytes.into()).await {
            Ok(_) => {
                let mut measured = self.measured.lock().unwrap_or_else(PoisonError::into_inner);
                *measured = Some(now);
            }
            Err(error) => eprintln!(
                "file-system: disk {}: its usage was not kept: {error}",
                self.id
            ),
        }
    }

    /// A place for one more connection, or None when the disk has `max` already. `mount` is
    /// the request connection of a mount, by its connection number, listed until it ends.
    pub fn connect(&self, max: usize, mount: Option<(u64, Mount)>) -> Option<Connected> {
        if self.connections.fetch_add(1, Ordering::SeqCst) >= max {
            self.connections.fetch_sub(1, Ordering::SeqCst);
            return None;
        }
        let mount = mount.map(|(connection, mount)| {
            let mut mounts = self.mounts.lock().unwrap_or_else(PoisonError::into_inner);
            mounts.insert(connection, mount);

            (connection, self.mounts.clone())
        });

        Some(Connected {
            count: self.connections.clone(),
            mount: mount,
        })
    }

    /// The mounts connected now, oldest first, each with the lease it works under and what it
    /// moved so far.
    pub fn clients(&self) -> Vec<ClientStatus> {
        let state = self.lock();
        let delegations = state.leases.delegation_list();
        let mounts = self.mounts.lock().unwrap_or_else(PoisonError::into_inner);
        let mut clients: Vec<(u64, ClientStatus)> = mounts
            .iter()
            .map(|(connection, mount)| {
                let lease = match () {
                    _ if state.leases.whole() == Some(mount.client.as_str()) => "whole",
                    _ if state.leases.writes(&mount.client, *connection) => "shared",
                    _ => "read-only",
                };
                let held = delegations
                    .iter()
                    .filter(|(_, holder, _)| *holder == mount.client);
                let status = ClientStatus {
                    address: mount.address.clone(),
                    bytes_in: mount.io.bytes_in.load(Ordering::Relaxed),
                    bytes_out: mount.io.bytes_out.load(Ordering::Relaxed),
                    client: mount.client.clone(),
                    commits: mount.io.commits.load(Ordering::Relaxed),
                    connected_at: mount.connected_at,
                    delegations: held.count(),
                    lease: lease,
                    requests: mount.io.requests.load(Ordering::Relaxed),
                    sub: mount.sub.clone(),
                    write: mount.write,
                };

                (*connection, status)
            })
            .collect();
        clients.sort_by_key(|(connection, _)| *connection);

        clients.into_iter().map(|(_, status)| status).collect()
    }

    /// Who holds the whole lease and which delegations, and every writer.
    pub fn leases(&self) -> LeaseStatus {
        let mut state = self.lock();
        state.leases.busy(Instant::now());
        let table = &state.head.table;
        let delegations = state.leases.delegation_list().into_iter();

        LeaseStatus {
            delegations: delegations
                .map(|(dir, holder, recalled)| DelegationStatus {
                    dir: dir,
                    holder: holder,
                    path: table.dir_path(dir),
                    recalled: recalled,
                })
                .collect(),
            exclusive: state.leases.exclusive().map(str::to_string),
            whole: state.leases.whole().map(str::to_string),
            writers: state
                .leases
                .writer_list()
                .into_iter()
                .map(|(client, connected)| WriterStatus {
                    client: client,
                    connected: connected,
                })
                .collect(),
        }
    }

    /// Takes the whole lease, the delegations and the place as a writer away from `client`,
    /// at an operator's word. The mount learns it at its next pull: what it kept back is
    /// dropped and listed, and it turns read-only; one that kept nothing back joins again.
    /// False when `client` is not a writer of the disk.
    pub fn release(&self, client: &str) -> bool {
        let released = self.lock().leases.evict(client, Instant::now());
        if released {
            self.lease_kick.notify_waiters();
            self.watchers.send_replace(());
        }

        released
    }

    /// The client that holds this disk exclusively.
    pub fn exclusive(&self) -> Option<String> {
        self.lock().leases.exclusive().map(str::to_string)
    }

    /// What the commits after `since` changed, about `limit` paths at a time, for a caller
    /// that keeps an index of the disk. Err with the oldest seq the history still holds when
    /// `since` is older: the caller walks the tree again.
    pub fn change_feed(&self, since: u64, limit: usize) -> Result<ChangeFeed, u64> {
        let state = self.lock();
        let floor = state.changes.floor();
        let feed = state
            .changes
            .feed(since, state.head.seq, limit)
            .ok_or(floor)?;
        let table = &state.head.table;
        let made: HashSet<Ino> = feed.made.iter().copied().collect();
        let mut seen = HashSet::new();
        let mut changes = Vec::new();
        for ino in feed.touched.iter().filter(|ino| seen.insert(**ino)) {
            let (Some((path, kind)), Some(inode)) = (table.path_of(*ino), table.inodes.get(ino))
            else {
                continue;
            };
            changes.push(FeedChange {
                path: path,
                change: if made.contains(ino) {
                    "created"
                } else {
                    "changed"
                },
                kind: table::kind_name(kind),
                version: Some(super::admin::version_of(*ino, inode.ctime_ns)),
            });
        }
        let there: HashSet<String> = changes.iter().map(|change| change.path.clone()).collect();
        let mut removed = HashSet::new();
        for (path, kind) in feed.gone {
            if !there.contains(&path) && removed.insert(path.clone()) {
                changes.push(FeedChange {
                    path: path,
                    change: "removed",
                    kind: table::kind_name(kind),
                    version: None,
                });
            }
        }

        Ok(ChangeFeed {
            identity: self.birth.identity.clone(),
            since: since,
            to: feed.to,
            head_seq: state.head.seq,
            more: feed.to < state.head.seq,
            changes: changes,
        })
    }

    /// Takes the delegation on `dir` back at an operator's word: its holder is asked to ship
    /// what it made inside and give it up, as for a change from another writer, and this waits
    /// until it has or was passed over after the grace. With `force` the holder loses its
    /// place at once, as with `release`. False when nobody holds a delegation on `dir`.
    pub async fn release_delegation(&self, dir: Ino, force: bool) -> Result<bool, Refusal> {
        let give_up = Instant::now() + JOIN_TIMEOUT;
        let mut found = false;
        loop {
            let waiting = {
                let mut state = self.lock();
                let Some(holder) = state.leases.delegation_holder(dir).map(str::to_string) else {
                    return Ok(found);
                };
                found = true;
                if force {
                    drop(state);
                    self.release(&holder);
                    return Ok(true);
                }
                state
                    .leases
                    .recall_delegations(HashSet::from([dir]), Instant::now())
            };
            self.watchers.send_replace(());
            if !waiting {
                continue;
            }
            if Instant::now() >= give_up {
                return Err(Refusal::new(
                    libc::EAGAIN,
                    "the holder has not given the delegation up yet, try again",
                ));
            }
            tokio::time::sleep(RECALL_POLL).await;
        }
    }

    /// Takes, changes or drops a file lock of a mount, or with `test` only looks. Answers the
    /// head seq and the lock of another owner in the way, None when there is none; ENOLCK when
    /// the mount or the disk holds as many locks as it may.
    pub fn file_lock(
        &self,
        ino: Ino,
        lock: Held,
        test: bool,
    ) -> Result<(u64, Option<Held>), Refusal> {
        let mut state = self.lock();
        let now = Instant::now();
        let conflict = match test {
            true => state.locks.test(ino, &lock, now),
            false => match state.locks.set(ino, lock, now) {
                Ok(()) => None,
                Err(Denied::Conflict(conflict)) => Some(conflict),
                Err(Denied::TooMany) => {
                    return Err(Refusal::new(libc::ENOLCK, "too many file locks are held"));
                }
            },
        };

        Ok((state.head.seq, conflict))
    }

    /// How many connections the disk has now.
    pub fn connection_count(&self) -> usize {
        self.connections.load(Ordering::SeqCst)
    }

    /// Notes a new connection of a mount, writable or not, so files removed from now on stay
    /// readable for it while it may hold them.
    pub fn arrive(&self, client_id: &str) {
        let mut state = self.lock();
        let head = state.head.seq;
        state.orphans.joined(client_id, head);
        state.locks.joined(client_id);
        let connected = state
            .connected
            .entry(client_id.to_string())
            .or_insert((0, Instant::now()));
        connected.0 += 1;
    }

    /// Admits a writable mount and says which lease it gets. A newcomer waits here while the
    /// holder of the whole lease flushes and shares it, or until that holder has been silent
    /// for the grace. `resume_at` is set by a client that reconnects as the holder of the
    /// whole lease or of the delegations in `delegated`: it gets `Lease::ReadOnly` when it
    /// cannot have them back, which `LeaseTable::join` decides, or when one of them is not a
    /// directory of the disk.
    pub async fn join(
        &self,
        client_id: &str,
        connection: u64,
        resume_at: Option<u64>,
        delegated: &[Ino],
        mode: WriteMode,
        (root, rules): (Option<Ino>, &[String]),
    ) -> Result<Lease, Refusal> {
        let resume = match (resume_at, delegated.is_empty()) {
            (None, _) => Resume::Nothing,
            (Some(_), true) => Resume::Whole,
            (Some(_), false) => Resume::Delegations(delegated),
        };
        let give_up = Instant::now() + JOIN_TIMEOUT;
        loop {
            let changed = self.lease_kick.notified();
            tokio::pin!(changed);
            changed.as_mut().enable();
            let until = {
                let mut state = self.lock();
                if state.deleting || state.closed {
                    return Err(Refusal::new(libc::EBUSY, "the disk is being deleted"));
                }
                let now = Instant::now();
                let not_dirs = delegated
                    .iter()
                    .any(|ino| state.head.table.dir(*ino).is_err());
                let stale = not_dirs
                    || (resume_at.is_some() && self.rules(&state.head.table, root) != rules)
                    || resume_at.is_some_and(|seq| state.head.writers.stale(seq, client_id))
                    || state.leases.nests(client_id, delegated, &state.head.table);
                match state
                    .leases
                    .join(client_id, connection, resume, stale, mode, now)
                {
                    Join::Lease(lease) => return Ok(lease),
                    Join::Busy => return Err(exclusive_refusal()),
                    Join::Late => {
                        return Err(Refusal::new(
                            libc::EAGAIN,
                            "this mount has connected again since",
                        ));
                    }
                    Join::Wait(until) => until,
                }
            };
            self.watchers.send_replace(());
            if Instant::now() >= give_up {
                return Err(Refusal::new(
                    libc::EAGAIN,
                    "the holder of the whole lease is still flushing, try again",
                ));
            }
            tokio::select! {
                _ = changed => {}
                _ = tokio::time::sleep_until(until.min(give_up).into()) => {}
            }
        }
    }

    /// Gives removed file `ino` a local copy of the bucket object `source`, see `Orphans::keep`.
    pub fn keep_orphan(&self, ino: Ino, source: &Source, kept: Option<Arc<File>>) {
        self.lock().orphans.keep(ino, source, kept);
    }

    /// What `Welcome` says to a mount that last heard of `run`.
    pub fn opened(&self, run: Ino) -> Opened {
        self.lock().head.writers.opened(run)
    }

    /// The highest commit id applied for `client_id`, 0 for none.
    pub fn last_commit(&self, client_id: &str) -> u64 {
        self.lock().head.writers.last_commit(client_id)
    }

    /// Ends the place of a connection among the mounts, and among the writers when `write`: at
    /// once after a clean goodbye, after the grace otherwise.
    pub fn leave(&self, client_id: &str, connection: u64, clean: bool, write: bool) {
        let mut state = self.lock();
        let now = Instant::now();
        if let Some(connected) = state.connected.get_mut(client_id) {
            *connected = (connected.0.saturating_sub(1), now);
        }
        if state.orphans.left(client_id, clean, now) {
            self.orphans_released();
        }
        state.locks.left(client_id, clean, now);
        if !write {
            return;
        }
        state.leases.leave(client_id, connection, clean, now);
        drop(state);
        self.lease_kick.notify_waiters();
        if let Some(plain) = self.plain.as_ref().filter(|_| clean) {
            plain.hurry();
        }
    }

    /// The head seq and what a notification connection of `client_id` sends now: whether the
    /// server waits for that mount. With `since`, nothing when the server does not wait for it
    /// and only its own commits came after that seq.
    pub fn notice(&self, client_id: &str, since: Option<u64>) -> (u64, Option<Response>) {
        let state = self.lock();
        let wanted = state.leases.wanted(client_id);
        let moved = since.is_none_or(|since| state.changes.foreign_since(since, client_id));
        let notice = Response::Notify {
            head_seq: state.head.seq,
            wanted: wanted,
        };

        (state.head.seq, (wanted || moved).then_some(notice))
    }

    /// Makes every other writer commit what it holds before `holder` (None for the API) edits
    /// file `ino` on a condition, and hold back its writes to the file until `unhold`. EAGAIN
    /// until they have: ask again. ETIMEDOUT when one is connected and does not answer. The
    /// commit itself checks `LeaseTable::settled`.
    pub fn hold(&self, ino: Ino, holder: Option<&str>) -> Result<(), Refusal> {
        let settling = self.lock().leases.hold(ino, holder, Instant::now());

        match self.waited(settling) {
            Ok(None) => Ok(()),
            Ok(Some(_)) => Err(unsettled()),
            Err(refusal) => {
                self.unhold(ino, holder);
                Err(refusal)
            }
        }
    }

    /// Asks `settling` until it no longer answers EAGAIN or another flush to wait for, for at
    /// most `SETTLE_WAIT` and only while nobody waits for `client`: it cannot answer that while
    /// it waits here, so it then asks again itself.
    pub async fn settle_soon<T>(
        &self,
        client: &str,
        settling: impl Fn() -> Result<T, Refusal>,
        waits: impl Fn(&Result<T, Refusal>) -> bool,
    ) -> Result<T, Refusal> {
        let give_up = tokio::time::Instant::now() + SETTLE_WAIT;
        let mut moved = self.watch();
        loop {
            let changed = self.lease_kick.notified();
            tokio::pin!(changed);
            changed.as_mut().enable();
            let answer = settling();
            if !waits(&answer) || self.lock().leases.wanted(client) {
                return answer;
            }
            tokio::select! {
                _ = changed => {}
                _ = moved.changed() => {}
                _ = tokio::time::sleep_until(give_up) => return answer,
            }
        }
    }

    /// Notes files a rule is about to hide, or with `hidden` false that it did not.
    pub fn note_hidden(&self, files: &HashSet<Ino>, hidden: bool) {
        self.lock().leases.note_hidden(files, hidden);
    }

    /// Lets the other writers write to `ino` again, after an edit that went through or not.
    pub fn unhold(&self, ino: Ino, holder: Option<&str>) {
        let mut state = self.lock();
        let gone = !state.head.table.inodes.contains_key(&ino);
        state.leases.unhold(ino, holder, gone);
        drop(state);
        self.watchers.send_replace(());
    }

    /// Makes every writer but `asker` commit what it holds. None once they have, else the flush
    /// to ask again with; 0 asks for a new one. ETIMEDOUT when one is connected and silent.
    pub fn settle_others(&self, flush: u64, asker: &str) -> Result<Option<u64>, Refusal> {
        let mut state = self.lock();
        let settling = state.leases.settle_others(flush, asker, Instant::now());
        drop(state);

        self.waited(settling)
    }

    /// Wakes the writers that `settling` asked for a flush only now, and says which it waits for.
    fn waited(&self, settling: Settling) -> Result<Option<u64>, Refusal> {
        match settling {
            Settling::Done => Ok(None),
            Settling::Silent => Err(Refusal::new(
                libc::ETIMEDOUT,
                "another mount of the disk does not answer, try again",
            )),
            Settling::Waiting { flush, asked } => {
                if asked {
                    self.watchers.send_replace(());
                }
                Ok(Some(flush))
            }
        }
    }

    /// Opens an existing disk: recovers its state and starts its uploader. A disk with a local
    /// seed opens without asking the store; any other is looked up there and this server takes
    /// its ownership. None when there is no such disk.
    pub async fn open(shared: &Arc<Shared>, id: &str) -> anyhow::Result<Option<Arc<Disk>>> {
        let plain = block_in_place(|| Plain::load(shared, id))?;
        let (store, local_store) = match &plain {
            Some(_) => plain::local_store(shared, id)?,
            None => (shared.store.clone(), shared.local_store.clone()),
        };
        let seed = block_in_place(|| read_seed(shared, id))?;
        let from_store = async {
            match &seed {
                Some(_) => Ok(None),
                None => recover_from_store(shared, &store, id).await,
            }
        };
        let import = async {
            match &plain {
                Some(_) => Ok(None),
                None => super::import::load(shared, id).await,
            }
        };
        let ((revoked, _), access, label, limits, from_store, import) = tokio::try_join!(
            read_revoked(store.as_ref(), id),
            read_access(store.as_ref(), id),
            read_label(store.as_ref(), id),
            read_limits(store.as_ref(), id),
            from_store,
            import
        )?;
        let import = import.map(Arc::new);
        let owner = OnceLock::new();
        let birth;
        let mut mark = block_in_place(|| read_mark(shared, id))?;
        let mut gc_horizon = 0;
        let mut recovered = match (&seed, from_store) {
            (Some(seed), _) => {
                birth = seed.birth.clone();
                Recovered {
                    head: Point {
                        seq: seed.seq,
                        table: seed.table.clone(),
                        writers: Writers::default(),
                    },
                    latest: Run::default(),
                    lifecycle: VecDeque::new(),
                    snapshots: BTreeMap::new(),
                }
            }
            (None, Some((claimed, horizon, recovered))) => {
                birth = claimed.birth.clone();
                mark = mark.max(claimed.mark - INO_STEP);
                let _ = owner.set(claimed);
                gc_horizon = horizon;
                recovered
            }
            (None, None) => return Ok(None),
        };
        let uploaded_seq = recovered.head.seq;

        let dir = shared.cache.disk_dir(id);
        std::fs::create_dir_all(dir.join("seg"))?;
        std::fs::create_dir_all(dir.join("wal"))?;
        let _ = std::fs::remove_dir_all(dir.join(KEPT_DIR));
        let mut sealed = VecDeque::new();
        for obj in local_logs(&dir.join("wal"))? {
            let path = shared.cache.wal_path(id, obj);
            let bytes = std::fs::read(&path)?;
            segment::check_layout(&bytes)?;
            let uploaded = obj <= uploaded_seq && stored(store.as_ref(), id, obj, &bytes).await?;
            if uploaded || bytes.iter().all(|byte| *byte == 0) {
                std::fs::remove_file(&path)?;
                continue;
            }
            let replayed = block_in_place(|| replay(recovered.clone(), obj, &bytes));
            let whole = |(next, good): &(Recovered, usize)| {
                *good > 0 && !next.latest.ends_at(&bytes[*good..])
            };
            let Some((next, good)) = replayed.ok().filter(whole) else {
                let aside = path.with_extension(format!("{mark}.stale"));
                eprintln!(
                    "file-system: disk {id}: local log {obj} does not follow seq {}, set aside as {}",
                    recovered.head.seq,
                    aside.display()
                );
                std::fs::rename(&path, aside)?;
                continue;
            };
            let file = File::options().read(true).write(true).open(&path)?;
            if good < bytes.len() {
                file.set_len(good as u64)?;
            }
            file.sync_all()?;
            recovered = next;
            sealed.push_back(Sealed {
                obj: obj,
                file: Arc::new(file),
                point: recovered.head.clone(),
            });
        }

        File::open(dir.join("wal"))?.sync_all()?;
        let first_ino = mark.max(recovered.head.table.next_ino);
        recovered.head.begin(first_ino);
        let mark = mark_above(first_ino)?;
        block_in_place(|| write_mark(shared, id, mark))?;
        let raised = async {
            match owner.get() {
                Some(owner) => {
                    let run = recovered.head.writers.run();
                    raise_mark(store.as_ref(), id, owner, (mark, run)).await
                }
                None => Ok(()),
            }
        };
        // Read once the disk is this server's: a purge by the one that had it asks for its owner after
        // it wrote that it began, so one of the two hears of the other.
        let ((standing, _), ()) = tokio::try_join!(read_standing(store.as_ref(), id), raised)?;
        if let Some(plain) = plain.as_ref().filter(|_| standing.purging) {
            plain.stop();
        }
        let usage = block_in_place(|| recovered.head.table.usage());
        let clock_ns = block_in_place(|| recovered.head.table.latest_ctime())
            .max(recovered.head.writers.latest_ns);
        // One that was cut off by the end of the server before has as long to come back as any.
        let known = recovered.head.writers.last.keys();
        let known = known.map(|client_id| (client_id.clone(), (0, Instant::now())));
        let known = known.collect();
        let mut leases = LeaseTable::default();
        leases.set_guarded(
            plain
                .as_ref()
                .is_some_and(|plain| !plain.config().exclude.is_empty()),
        );
        if plain.as_ref().is_some_and(Plain::has_rules) {
            leases.set_unsure_until(recovered.head.seq);
        }
        let disk = Arc::new(Disk {
            id: id.to_string(),
            plain: plain,
            import: import,
            commit_kick: Notify::new(),
            counters: Default::default(),
            connections: Arc::new(AtomicUsize::new(0)),
            checkpoint_bytes: Mutex::new(None),
            measured: Mutex::new(None),
            mounts: Arc::default(),
            flush_kick: Notify::new(),
            label: Mutex::new(label),
            last_used: Mutex::new(Instant::now()),
            retired: AtomicBool::new(false),
            tasks: Mutex::new(Vec::new()),
            limits: Mutex::new(limits),
            lease_kick: Notify::new(),
            local_store: local_store,
            maintenance: tokio::sync::Mutex::new(Maintenance::default()),
            owner: owner,
            revoked: watch::Sender::new(Arc::new(
                revoked.pruned(unix_now(), shared.revocation_kept()),
            )),
            revoking: tokio::sync::Mutex::new(()),
            access: watch::Sender::new(Arc::new(access)),
            all_stored: tokio::sync::Mutex::new(false),
            line: Arc::new(Line::new(id)),
            birth: birth,
            shared: shared.clone(),
            standing: standing,
            sync: Mutex::new(SyncState {
                failed: false,
                leader: false,
                stored_seq: uploaded_seq,
                synced_seq: recovered.head.seq,
            }),
            state: Mutex::new(State {
                active: None,
                changes: Changes::starting_at(recovered.head.seq),
                clock_ns: clock_ns,
                closed: false,
                deleting: standing.purging,
                fenced: None,
                gc_horizon: gc_horizon,
                head: recovered.head,
                leases: leases,
                lifecycle: recovered.lifecycle,
                mark: mark,
                orphans: Orphans::default(),
                locks: Locks::default(),
                usage: usage,
                connected: known,
                listed: HashMap::new(),
                placed: None,
                ruled: None,
                sealed: sealed,
                snapshots: recovered.snapshots,
                unpublished: seed,
                waiting_since: Some(Instant::now()),
            }),
            store: store,
            synced: Condvar::new(),
            upload_gate: tokio::sync::Mutex::new(()),
            uploaded: watch::Sender::new(uploaded_seq),
            watchers: watch::Sender::new(()),
        });
        let mut tasks = vec![tokio::spawn(disk.clone().run_uploader())];
        if disk.plain.is_some() {
            tasks.push(tokio::spawn(plain::run(disk.clone())));
        }
        if let Some(import) = &disk.import {
            let imports = &shared.imports;
            let mut imports = imports.lock().unwrap_or_else(PoisonError::into_inner);
            imports.insert(id.to_string(), Arc::downgrade(import));
            let copier = super::import::run(disk.clone(), shared.store.clone());
            tasks.push(tokio::spawn(copier));
        }
        *disk.tasks.lock().unwrap_or_else(PoisonError::into_inner) = tasks;

        Ok(Some(disk))
    }

    /// The removed files that still read bytes from a bucket object, with that object.
    pub fn orphan_sources(&self) -> Vec<(Ino, Source)> {
        self.lock().orphans.bucket_sources()
    }

    /// Answers `Request::Pull`: what other clients changed after `since`, as the inodes are
    /// now, and the lease of the asking connection. With `release` the caller gives up the
    /// whole lease first, and the delegations in `released`; `flushed` is the latest flush it
    /// answered; `holding` lists the removed files its kernel still holds, and `rules` the patterns
    /// it keeps to below its `root`. The last writer
    /// left gets the whole lease back here, in the same answer that brings it up to date. A
    /// lazy client gets the entries of the directories it listed, while they fit the answer.
    pub fn pull(
        &self,
        (client_id, connection): (&str, u64),
        since: u64,
        release: bool,
        flushed: u64,
        (released, holding): (&[Ino], &[Ino]),
        (root, rules): (Option<Ino>, &[String]),
    ) -> Response {
        let mut state = self.lock();
        let now = Instant::now();
        let in_force = self.rules(&state.head.table, root);
        if in_force == rules
            && let Some(ruled) = &mut state.ruled
        {
            ruled.insert(client_id.to_string());
            self.guard(&mut state);
        }
        if state.orphans.pulled(client_id, since, holding, now) {
            self.orphans_released();
        }
        if release {
            state.leases.share(client_id, connection, now);
            self.lease_kick.notify_waiters();
        }
        if !released.is_empty() {
            state.leases.release(client_id, connection, released);
            self.lease_kick.notify_waiters();
        }
        if flushed > 0 {
            state.leases.flushed(client_id, connection, flushed, now);
            self.lease_kick.notify_waiters();
        }
        let flush = state.leases.flush_due(client_id, connection);
        let (lease, recall) = state.leases.poll(client_id, connection, now);
        let held = state.leases.held(client_id, connection, now);
        let table = &state.head.table;
        let changes = state.changes.since(since, state.head.seq, client_id);
        let listed = state.listed.get(client_id);
        let mut budget = answer_entries();
        let mut unlimited = usize::MAX;
        let changes = changes.map(|changed| {
            let changed = changed.into_iter().map(|(ino, data)| {
                let budget = match listed {
                    Some(listed) => listed.contains(&ino).then_some(&mut budget),
                    None => Some(&mut unlimited),
                };

                Changed {
                    ino: ino,
                    node: table.node(ino, budget),
                    data: data,
                    hidden: state.leases.is_hidden(ino),
                }
            });

            changed.collect()
        });

        Response::Pulled {
            head_seq: state.head.seq,
            lease: lease,
            recall: recall,
            changes: changes,
            flush: flush,
            recalled: state.leases.recalled(client_id),
            held: held,
            usage: self.room(&state),
            frozen: self.immutable(),
            rules: in_force,
        }
    }

    /// Bytes of a file by inode, for `Request::Read`. A removed file that a mount may still
    /// hold reads as it was when it was removed.
    pub async fn read(&self, ino: Ino, offset: u64, len: u64) -> Result<Vec<u8>, Refusal> {
        let view = {
            let state = self.lock();
            match FileView::of(&state.head.table, ino) {
                Err(refusal) if refusal.code == libc::ENOENT => {
                    state.orphans.view(ino).ok_or(refusal)
                }
                found => found,
            }
        }?;
        let read = self.read_view(&view, offset, len).await;
        if read.is_err() && view.bucket_source().is_some() {
            let moved = self
                .lock()
                .orphans
                .view(ino)
                .filter(|now| now.kept.is_some());
            if let Some(kept) = moved {
                return self.read_view(&kept, offset, len).await;
            }
        }

        read
    }

    /// Bytes `[offset, offset + len)` of a file, shorter at end of file. Local files first; what
    /// is missing comes from the store, several pieces at a time.
    pub async fn read_view(
        &self,
        view: &FileView,
        offset: u64,
        len: u64,
    ) -> Result<Vec<u8>, Refusal> {
        let len = len.min(view.size.saturating_sub(offset));
        let mut data = vec![0u8; len as usize];
        let pieces: Vec<Piece> = view
            .extents
            .resolve(offset, len)
            .into_iter()
            .flat_map(split_bucket_piece)
            .collect();
        let slot = |piece: &Piece| {
            (piece.at - offset) as usize..(piece.at - offset + piece.extent.len) as usize
        };
        let missing: Vec<Piece> = block_in_place(|| {
            pieces
                .into_iter()
                .filter(|piece| match (piece.extent.disk, &view.kept) {
                    (BUCKET, Some(kept)) => kept
                        .read_exact_at(&mut data[slot(piece)], piece.extent.off)
                        .is_err(),
                    (BUCKET, None) => true,
                    (disk, _) => !self.read_local(
                        &view.disks[disk as usize],
                        &piece.extent,
                        &mut data[slot(piece)],
                    ),
                })
                .collect()
        });
        let bucket_end = view.bucket_end();
        let mut fetches = futures_util::stream::iter(missing)
            .map(|piece| async move {
                let fetched = match (piece.extent.disk, &view.source) {
                    (BUCKET, Some(source)) => {
                        self.read_bucket(view, source, &piece.extent, bucket_end)
                            .await
                    }
                    (BUCKET, None) => Err(storage(format!(
                        "disk {}: a file points into a bucket it does not have",
                        self.id
                    ))),
                    (disk, _) => self.fetch(&view.disks[disk as usize], &piece.extent).await,
                };
                (piece, fetched)
            })
            .buffer_unordered(FETCHES_AT_ONCE);
        while let Some((piece, fetched)) = fetches.next().await {
            data[slot(&piece)].copy_from_slice(&fetched?);
        }
        // The segments of a disk made again under this id have the same names.
        if self.deleted() {
            return Err(Refusal::new(libc::EIO, "the disk was deleted"));
        }

        Ok(data)
    }

    /// Before an answer promises bytes `[start, end)` of a file: why the bucket of a plain disk
    /// cannot give those it has to, as its credentials are missing or expired. What the server's
    /// read cache holds needs none.
    pub fn reachable(&self, view: &FileView, start: u64, end: u64) -> Result<(), &'static str> {
        let Some(Err(why)) = self.plain.as_ref().map(|plain| plain.bucket()) else {
            return Ok(());
        };
        let Some(source) = view.source.as_ref().filter(|_| view.kept.is_none()) else {
            return Ok(());
        };
        let bucket_end = view.bucket_end();
        let cached = |extent: &Extent| {
            source.etag.as_ref().is_some_and(|etag| {
                bucket_block(&source.key, etag, extent, bucket_end)
                    .is_ok_and(|(_, id)| self.shared.cache.block_path(&self.id, id).exists())
            })
        };
        let pieces = view.extents.resolve(start, end.saturating_sub(start));
        let mut pieces = pieces
            .into_iter()
            .filter(|piece| piece.extent.disk == BUCKET);
        let all = block_in_place(|| {
            pieces.all(|piece| {
                let mut blocks = split_bucket_piece(piece).into_iter();
                blocks.all(|block| cached(&block.extent))
            })
        });

        if all { Ok(()) } else { Err(why) }
    }

    /// Brings bytes `offset..offset + len` of file `ino` (to its end without `len`) next to
    /// the server, into its read cache, so they read without the store. Returns how many bytes
    /// that asked for within the file, and how many of them now read locally.
    pub async fn prefetch(
        &self,
        ino: Ino,
        offset: u64,
        len: Option<u64>,
    ) -> Result<(u64, u64), Refusal> {
        let view = FileView::of(&self.lock().head.table, ino)?;
        let len = len
            .unwrap_or(u64::MAX)
            .min(view.size.saturating_sub(offset));
        let pieces = view.extents.resolve(offset, len);
        let pieces: Vec<Piece> = pieces.into_iter().flat_map(split_bucket_piece).collect();
        let mut segments: BTreeMap<(u32, u64), u64> = BTreeMap::new();
        let mut blocks = Vec::new();
        for piece in pieces {
            match piece.extent.disk {
                BUCKET => blocks.push(piece.extent),
                disk => *segments.entry((disk, piece.extent.obj)).or_default() += piece.extent.len,
            }
        }
        let view = &view;
        let cold_blocks = futures_util::stream::iter(blocks)
            .map(|extent| async move {
                let warmed = match &view.source {
                    Some(source) => self
                        .read_bucket(view, source, &extent, view.bucket_end())
                        .await
                        .is_ok(),
                    None => false,
                };
                if warmed { 0 } else { extent.len }
            })
            .buffer_unordered(FETCHES_AT_ONCE)
            .fold(0, |sum, cold| async move { sum + cold });
        let cold_segments = futures_util::stream::iter(segments)
            .map(|((disk, obj), bytes)| async move {
                let name = &view.disks[disk as usize];
                if self.warm_segment(name, obj).await {
                    0
                } else {
                    bytes
                }
            })
            .buffer_unordered(FETCHES_AT_ONCE)
            .fold(0, |sum, cold| async move { sum + cold });
        let (cold_blocks, cold_segments) = tokio::join!(cold_blocks, cold_segments);

        Ok((len, len - cold_blocks - cold_segments))
    }

    /// Replaces the live tree with a snapshot's, as one new commit, while mounts stay. Like an
    /// API write it first recalls the whole lease, so what the holder kept back lands before
    /// the restore. Mounts take the restored tree in with their next pull. With `save_as` the
    /// mounts first flush, as for a snapshot, and the head is saved as that snapshot right
    /// before the restore, under the same hold of the disk lock, so no commit falls between.
    pub async fn restore(&self, name: &str, save_as: Option<&str>) -> Result<u64, Refusal> {
        if let Some(save_as) = save_as {
            {
                let state = self.lock();
                if state.snapshots.contains_key(save_as) {
                    return Err(Refusal::new(libc::EEXIST, "snapshot already exists"));
                }
                self.shared.admits_snapshot(state.snapshots.len())?;
            }
            self.flush_mounts().await?;
        }
        let mut maintenance = self.maintenance.lock().await;
        let (table, _) = self.snapshot_table(name).await?;
        let save_as = save_as.map(str::to_string);
        let committed = self
            .commit_shared(None, |_| {
                Ok(Change::Restore(table.clone(), save_as.clone()))
            })
            .await?;
        if let Some(save_as) = &save_as {
            maintenance.snapshot_segments.remove(save_as);
        }

        Ok(committed.seq)
    }

    /// Refuses tokens for this disk from now on and after restarts, new connections at once and live
    /// ones after the token grace: those issued before `before`, in Unix milliseconds, of session `sub`
    /// if one is given and of all otherwise. Without `before` every token of `sub`, for good. A cut
    /// only moves forward. Returns the revocation in force.
    pub async fn revoke(
        &self,
        before: Option<u64>,
        sub: Option<&str>,
    ) -> Result<Revocation, Refusal> {
        let _revoking = self.changing().await?;
        if let Some(refusal) = &self.lock().fenced {
            return Err(refusal.clone());
        }
        let now = unix_now();
        let extended = |kept: &Revocation| {
            let mut next = kept.pruned(now, self.shared.revocation_kept());
            match (before, sub) {
                (Some(before), Some(sub)) => {
                    let cut = next.sub_before.entry(sub.to_string()).or_default();
                    *cut = before.max(*cut);
                }
                (None, Some(sub)) if !next.subs.contains(sub) => {
                    next.subs.insert(sub.to_string());
                    next.revoked_at.insert(sub.to_string(), now);
                }
                (before, _) => next.before = next.before.max(before.unwrap_or(0)),
            }

            next
        };
        let current = self.revoked.borrow().clone();
        if extended(&current) == *current {
            return Ok((*current).clone());
        }
        // From the record there is: another server that has the disk now may have revoked more.
        for _ in 0..RECORD_TRIES {
            let (kept, mode) = read_revoked(self.store.as_ref(), &self.id)
                .await
                .map_err(storage)?;
            let next = extended(&kept);
            let record = serde_json::to_vec(&next).map_err(storage)?;
            let path = store::revoked(&self.id);
            if put_as(self.store.as_ref(), &path, record.into(), mode)
                .await
                .map_err(storage)?
            {
                self.revoked.send_replace(Arc::new(next.clone()));
                return Ok(next);
            }
        }

        Err(contended())
    }

    /// The lock for writing one of the disk's records to the store. ENOENT once it is deleted.
    async fn changing(&self) -> Result<tokio::sync::MutexGuard<'_, ()>, Refusal> {
        let changing = self.revoking.lock().await;
        match self.deleted() {
            true => Err(Refusal::new(libc::ENOENT, "no such disk")),
            false => Ok(changing),
        }
    }

    /// The lowest `iat_ms` the disk takes now: past its birth and what was revoked. Whoever stamps
    /// tokens with a clock behind this server's uses it instead.
    pub fn tokens_from(&self) -> u64 {
        self.birth.tokens_from.max(self.revoked.borrow().before)
    }

    /// The most the disk may hold.
    pub fn limits(&self) -> DiskLimits {
        *self.limits.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Sets the most the disk may hold, durably in its store, from the next commit on. Limits
    /// already in force are not written again.
    pub async fn set_limits(&self, limits: DiskLimits) -> Result<(), Refusal> {
        let _changing = self.changing().await?;
        if self.limits() == limits {
            return Ok(());
        }
        let bytes = serde_json::to_vec(&limits).map_err(storage)?;
        self.store
            .put(&store::limits(&self.id), bytes.into())
            .await
            .map_err(storage)?;
        *self.limits.lock().unwrap_or_else(PoisonError::into_inner) = limits;

        Ok(())
    }

    /// What the operator calls the disk.
    pub fn label(&self) -> Option<String> {
        self.label
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .clone()
    }

    /// Names the disk `label`, durably in its store, from now on and after restarts. The label
    /// it has already is not written again.
    pub async fn set_label(&self, label: &str) -> Result<(), Refusal> {
        let _changing = self.changing().await?;
        if self.label().as_deref() == Some(label) {
            return Ok(());
        }
        let record = LabelRecord {
            label: label.to_string(),
        };
        let bytes = serde_json::to_vec(&record).map_err(storage)?;
        self.store
            .put(&store::label(&self.id), bytes.into())
            .await
            .map_err(storage)?;
        *self.label.lock().unwrap_or_else(PoisonError::into_inner) = Some(label.to_string());

        Ok(())
    }

    /// Changes whenever the disk revokes tokens. Holds the revocation in force.
    pub fn revocations(&self) -> watch::Receiver<Arc<Revocation>> {
        self.revoked.subscribe()
    }

    /// Changes whenever the access record does. Holds the one in force.
    pub fn access(&self) -> watch::Receiver<Arc<Access>> {
        self.access.subscribe()
    }

    /// Lets the one-use session `sub` in for mount `client`: the first mount takes it, durably
    /// before it gets in, and only that mount's connections get in with it from then on.
    pub async fn consume(&self, sub: &str, client: &str, exp: u64) -> Result<(), Refusal> {
        self.change_access(|access| match access.consumed.get(sub) {
            Some(used) if used.client != client => Err(Refusal::new(
                libc::EACCES,
                "the one-use mount token was used already",
            )),
            Some(_) => Ok(()),
            None => {
                let used = Consumed {
                    client: client.to_string(),
                    at: unix_now(),
                    exp: exp,
                };
                access.consumed.insert(sub.to_string(), used);
                Ok(())
            }
        })
        .await
    }

    /// Sets the networks mounts may come from; empty lets any address in. A live connection
    /// from outside the new list ends at once, unless its token has `anywhere`.
    pub async fn set_allowed_ips(&self, allowed: Vec<IpNet>) -> Result<(), Refusal> {
        self.change_access(|access| {
            access.allowed_ips = allowed;
            Ok(())
        })
        .await
    }

    /// Sets the workload identities that mount the disk without a token. Mounts already in keep
    /// their connection until it ends.
    pub async fn set_principals(
        &self,
        principals: Vec<super::identity::Principal>,
    ) -> Result<(), Refusal> {
        self.change_access(|access| {
            access.principals = principals;
            Ok(())
        })
        .await
    }

    /// Makes the disk immutable, or mutable again. Before it turns immutable every writer
    /// ships what it holds; then each loses its lease until the disk is mutable again, and every
    /// change, from a mount, the file API or S3, is refused with EROFS.
    pub async fn set_immutable(&self, immutable: bool) -> Result<(), Refusal> {
        if immutable && !self.access.borrow().immutable {
            self.flush_mounts().await?;
        }
        self.change_access(|access| {
            access.immutable = immutable;
            Ok(())
        })
        .await?;
        if immutable {
            for writer in self.leases().writers {
                self.release(&writer.client);
            }
        }

        Ok(())
    }

    /// Sets when durable commits are acknowledged. Once `Ack::Store` is answered, the store also has
    /// every commit from before; a call that failed makes it so when it is made again. A plain disk
    /// keeps its log in the data dir alone, so it cannot wait for the store.
    pub async fn set_ack(&self, ack: Ack) -> Result<(), Refusal> {
        if ack == Ack::Store && self.plain.is_some() {
            return Err(Refusal::new(
                libc::EBUSY,
                "a plain disk keeps its log in the data dir: ack store is for managed disks",
            ));
        }
        let mut all_stored = self.all_stored.lock().await;
        if self.access.borrow().ack != ack {
            *all_stored = false;
            self.change_access(|access| {
                access.ack = ack;
                Ok(())
            })
            .await?;
        }
        if ack == Ack::Store && !*all_stored {
            self.push().await?;
            *all_stored = true;
        }

        Ok(())
    }

    /// Refuses whatever needs the files of a disk over a bucket that has yet to list it for the first
    /// time: the tree is empty or half there, and what is made in it would be in the way of the rest.
    /// `DISK_LISTING`, with why the latest try failed.
    pub fn ready(&self) -> Result<(), Refusal> {
        match self.listed() {
            Some(false) => {
                let why = self.listing_error().map(|why| format!(": {why}"));
                let message = format!("{LISTING}{}", why.unwrap_or_default());

                Err(Refusal::new(DISK_LISTING, &message))
            }
            _ => Ok(()),
        }
    }

    /// Whether the bucket was listed once, for a disk over one.
    fn listed(&self) -> Option<bool> {
        match (&self.plain, &self.import) {
            (Some(plain), _) => Some(!plain.unlisted()),
            (_, Some(import)) => Some(import.listed()),
            _ => None,
        }
    }

    fn listing_error(&self) -> Option<String> {
        let plain = self.plain.as_ref().map(Plain::listing_error);
        let import = self.import.as_ref().map(|import| import.listing_error());

        plain.or(import).flatten()
    }

    /// True for a disk over a bucket nobody can write to.
    pub fn keyless(&self) -> bool {
        self.plain.as_ref().is_some_and(Plain::keyless)
    }

    /// True while the disk refuses every change.
    pub fn immutable(&self) -> bool {
        self.access.borrow().immutable
    }

    /// Changes what a plain disk keeps out of to what `change` makes of the config in force, and
    /// returns the new one. Changes run one at a time, so two never lose each
    /// other's entries. While any prefix is set no writer works ahead, so a change into one
    /// is refused before its caller is answered: the whole lease and every delegation are
    /// recalled first, and a mirror round in flight finishes before the list changes. Patterns are
    /// few, so writers know them and refuse such a change themselves: they work ahead again once
    /// each has said that it knows the new ones.
    pub async fn change_exclude(
        &self,
        change: impl FnOnce(&mut plain::Config),
    ) -> Result<plain::Config, Refusal> {
        let plain = self
            .plain
            .as_ref()
            .ok_or_else(|| Refusal::new(libc::EINVAL, "not a plain disk"))?;
        let mut again_at = plain.exclude_lock().await;
        if again_at.is_some_and(|at| Instant::now() < at) {
            return Err(Refusal::new(
                libc::EAGAIN,
                "the last change of what the disk keeps out of had to wait for too long, and the \
                 writers it held back go first: try again in a few seconds",
            ));
        }
        let mut config = plain.config();
        change(&mut config);
        plain::check_exclude(&config.exclude, &config.exclude_patterns)?;
        let ruled = {
            let mut state = self.lock();
            state.leases.set_guarded(true);
            state.ruled.take()
        };
        let changed = self.exclude(plain, config).await;
        let waits = |refusal: &Refusal| refusal.code == libc::EAGAIN;
        *again_at = changed
            .as_ref()
            .is_err_and(waits)
            .then(|| Instant::now() + HOLD);
        let mut state = self.lock();
        state.ruled = match &changed {
            Ok(_) => Some(HashSet::new()),
            Err(_) => ruled,
        };
        self.guard(&mut state);

        changed
    }

    /// The patterns nothing may be made at or below, for a mount whose root is `root`.
    pub fn rules(&self, table: &Table, root: Option<Ino>) -> Vec<String> {
        let prefixes = self.plain.as_ref().map(Plain::prefixes);
        let patterns = prefixes
            .as_ref()
            .map_or(&[][..], |prefixes| prefixes.patterns());
        match root.and_then(|root| table.path_of(root)) {
            Some((path, _)) if !patterns.is_empty() => {
                let names = path.split('/').filter(|name| !name.is_empty());
                below(patterns, &names.collect::<Vec<&str>>())
            }
            _ => patterns.to_vec(),
        }
    }

    /// Lets writers work ahead unless a prefix is excluded or one of them does not know the patterns
    /// in force yet.
    fn guard(&self, state: &mut State) {
        let writers = state.leases.writer_list();
        let knows = |ruled: &HashSet<String>| writers.iter().all(|(id, _)| ruled.contains(id));
        if state.ruled.as_ref().is_some_and(knows) {
            state.ruled = None;
        }
        let excludes = self
            .plain
            .as_ref()
            .is_some_and(|plain| !plain.config().exclude.is_empty());
        state.leases.set_guarded(excludes || state.ruled.is_some());
    }

    /// Puts `config` in force for `change_exclude`, once nobody works ahead.
    async fn exclude(
        &self,
        plain: &Plain,
        config: plain::Config,
    ) -> Result<plain::Config, Refusal> {
        let give_up = Instant::now() + JOIN_TIMEOUT;
        loop {
            self.share().await?;
            let changed = self.lease_kick.notified();
            tokio::pin!(changed);
            changed.as_mut().enable();
            if !self.lock().leases.conflicts_all(Instant::now()) {
                break;
            }
            self.watchers.send_replace(());
            if Instant::now() >= give_up {
                return Err(Refusal::new(
                    libc::EAGAIN,
                    "a mount is still giving up a directory it changes alone, try again",
                ));
            }
            tokio::select! {
                _ = changed => {}
                _ = tokio::time::sleep(RECALL_POLL) => {}
            }
        }
        let give_up = Instant::now() + HOLD;
        let changed = loop {
            let changed = self.lease_kick.notified();
            tokio::pin!(changed);
            changed.as_mut().enable();
            let held = self.lock().leases.hold_all(Instant::now());
            self.watchers.send_replace(());
            let done = match held {
                true => plain.set_exclude(self, config.clone()).await,
                false => Err(unsettled()),
            };
            // Without credentials nothing gets into the bucket, however long this waits.
            let moves = !held || plain.bucket().is_ok();
            let again = |refusal: &Refusal| {
                refusal.code == libc::EAGAIN && moves && Instant::now() < give_up
            };
            if !done.as_ref().is_err_and(again) {
                break done;
            }
            tokio::select! {
                _ = changed => {}
                _ = tokio::time::sleep(RECALL_POLL) => {}
            }
        };
        self.unhold(ROOT_INO, None);

        changed.map(|()| config)
    }

    /// An unlinked file in the disk's data dir, for bytes kept only while this process runs.
    pub fn scratch_file(&self) -> std::io::Result<File> {
        let dir = self.shared.cache.disk_dir(&self.id).join(KEPT_DIR);
        std::fs::create_dir_all(&dir)?;
        let path = dir.join(super::random_id().map_err(std::io::Error::other)?);
        let file = File::options()
            .create_new(true)
            .read(true)
            .write(true)
            .open(&path)?;
        std::fs::remove_file(&path)?;

        Ok(file)
    }

    /// Makes room for a write that does not come from a mount: asks the holder of the whole
    /// lease to share it and waits until it has, or until it has been silent for the grace.
    /// Refused while a mount holds the disk exclusively.
    pub async fn share(&self) -> Result<(), Refusal> {
        let give_up = Instant::now() + JOIN_TIMEOUT;
        loop {
            let changed = self.lease_kick.notified();
            tokio::pin!(changed);
            changed.as_mut().enable();
            let recalled = {
                let mut state = self.lock();
                state.leases.tick(Instant::now());
                if state.leases.exclusive().is_some() {
                    return Err(exclusive_refusal());
                }
                state.leases.recall(Instant::now())
            };
            let Some(until) = recalled else {
                return Ok(());
            };
            self.watchers.send_replace(());
            if Instant::now() >= give_up {
                return Err(Refusal::new(
                    libc::EAGAIN,
                    "the holder of the whole lease is still flushing, try again",
                ));
            }
            tokio::select! {
                _ = changed => {}
                _ = tokio::time::sleep_until(until.min(give_up).into()) => {}
            }
        }
    }

    /// Names the current tree `name`, with everything the mounts had written when it was
    /// called. It is one small record in the log: durable on local disk when this returns,
    /// and no file data or table is copied. The snapshot object reaches the store in the
    /// background, after the segments it points into.
    pub async fn snapshot(&self, name: &str) -> Result<u64, Refusal> {
        {
            let state = self.lock();
            if state.snapshots.contains_key(name) {
                return Err(Refusal::new(libc::EEXIST, "snapshot already exists"));
            }
            self.shared.admits_snapshot(state.snapshots.len())?;
        }
        self.flush_mounts().await?;
        let mut maintenance = self.maintenance.lock().await;
        let committed = block_in_place(|| {
            self.commit_with(true, None, |state| {
                if state.snapshots.contains_key(name) {
                    return Err(Refusal::new(libc::EEXIST, "snapshot already exists"));
                }
                self.shared.admits_snapshot(state.snapshots.len())?;

                Ok(Change::Snapshot(name.to_string()))
            })
        })?;
        maintenance.snapshot_segments.remove(name);

        Ok(committed.seq)
    }

    /// The tree a snapshot holds and the seq it was taken at.
    pub async fn snapshot_table(&self, name: &str) -> Result<(Table, u64), Refusal> {
        let known = self
            .lock()
            .snapshots
            .get(name)
            .cloned()
            .ok_or_else(|| Refusal::new(libc::ENOENT, "no such snapshot"))?;
        if let (Some(table), Some(seq)) = (known.table, known.seq) {
            return Ok((table, seq));
        }
        let found = self
            .store
            .get(&store::snap(&self.id, name))
            .await
            .map_err(storage)?;
        let bytes = found.bytes().await.map_err(storage)?;
        let dump = block_in_place(|| decode_dump(&bytes)).map_err(storage)?;

        Ok((dump.table, dump.seq))
    }

    pub fn snapshots(&self) -> Vec<SnapshotInfo> {
        let state = self.lock();
        let listed = state.snapshots.iter().map(|(name, snapshot)| SnapshotInfo {
            name: name.clone(),
            created: chrono::DateTime::from_timestamp_nanos(snapshot.created_ns).to_rfc3339(),
            in_store: snapshot.table.is_none(),
        });

        listed.collect()
    }

    /// Notes that a writer sent something, so a recall does not take it for dead. With
    /// `shipping` it is sending a commit, which a recalled holder gets more time for.
    pub fn touch(&self, client_id: &str, connection: u64, shipping: bool) {
        let mut state = self.lock();
        let now = Instant::now();
        state.leases.touch(client_id, connection, now);
        if shipping && state.leases.writes(client_id, connection) {
            state.leases.shipped(client_id, now);
        }
    }

    /// Notes that this server keeps a commit of a writer waiting, see `LeaseTable::stalled`.
    pub fn stalled(&self, client_id: &str, connection: u64) {
        let mut state = self.lock();
        let now = Instant::now();
        state.leases.touch(client_id, connection, now);
        if state.leases.writes(client_id, connection) {
            state.leases.stalled(client_id, now);
        }
    }

    /// The sum of all file sizes and the number of inodes in the head's tree, with the limits.
    pub fn usage(&self) -> crate::proto::Usage {
        self.room(&self.lock())
    }

    fn room(&self, state: &State) -> crate::proto::Usage {
        let limits = self.limits();

        crate::proto::Usage {
            bytes: state.usage.bytes,
            inodes: state.head.table.inodes.len() as u64,
            max_bytes: limits.bytes,
            max_inodes: limits.inodes,
        }
    }

    /// Notes that `client_id` loads its table lazily and asked for the entries of `dirs`.
    pub fn note_listed(&self, client_id: &str, dirs: impl Iterator<Item = Ino>) {
        let mut state = self.lock();
        let held = state.listed.entry(client_id.to_string()).or_default();
        held.extend(dirs);
    }

    /// The table and seq right now, and the latest restore, for a `Tree` answer.
    pub fn tree(&self) -> (Table, u64, Option<Restored>) {
        let state = self.lock();

        (
            state.head.table.clone(),
            state.head.seq,
            state.head.writers.restored,
        )
    }

    /// The disk's state. The bucket part of a plain disk is worked out after the lock is let go.
    pub fn status(&self) -> Status {
        let access = self.access.borrow().clone();
        let (mut status, table) = {
            let mut state = self.lock();
            state.leases.busy(Instant::now());
            let uploaded_seq = *self.uploaded.borrow();
            let status = Status {
                id: self.id.clone(),
                birth: Birth {
                    identity: self.birth.identity.clone(),
                    tokens_from: self.tokens_from(),
                },
                head_seq: state.head.seq,
                uploaded_seq: uploaded_seq,
                in_store: state.unpublished.is_none()
                    && state.lifecycle.is_empty()
                    && uploaded_seq == state.head.seq,
                store_behind_secs: self
                    .lines()
                    .map(Line::behind)
                    .max()
                    .unwrap_or_default()
                    .as_secs(),
                gc_horizon: state.gc_horizon,
                inodes: state.head.table.inodes.len(),
                bytes: state.usage.bytes,
                owned_bytes: state.usage.owned,
                shared_bytes: state.usage.shared,
                checkpoint_bytes: *self
                    .checkpoint_bytes
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner),
                next_ino: state.head.table.next_ino,
                lease_holder: state.leases.whole().map(str::to_string),
                writers: state.leases.writers(),
                delegations: state.leases.delegations(),
                fenced: state.fenced.is_some(),
                label: self.label(),
                limits: Some(self.limits()).filter(|limits| *limits != DiskLimits::default()),
                listed: self.listed(),
                listing_error: self
                    .listing_error()
                    .filter(|_| self.listed() == Some(false)),
                plain: None,
                import: self.import.as_ref().map(|import| import.status()),
                revoked: Some((**self.revoked.borrow()).clone()),
                ack: access.ack,
                immutable: access.immutable,
                allowed_ips: access.allowed_ips.clone(),
                consumed: access.consumed.clone(),
            };

            (status, state.head.table.clone())
        };
        status.plain = self.plain.as_ref().map(|plain| plain.status(&table));

        status
    }

    /// True once the disk was deleted. A disk of the same id made since is another one.
    pub fn deleted(&self) -> bool {
        self.lock().closed
    }

    /// True once the disk was deleted or another server took it over.
    pub fn stopped(&self) -> bool {
        let state = self.lock();

        state.closed || state.fenced.is_some() || self.retired.load(Ordering::SeqCst)
    }

    /// Changes whenever the mounts of the disk should hear from the server, for a notification
    /// connection.
    pub fn watch(&self) -> watch::Receiver<()> {
        self.watchers.subscribe()
    }

    /// Writes one record to the log and makes its result the new head. Returns the inode
    /// numbers it picked for `Create` ops that came with `ino` 0.
    fn append(
        &self,
        state: &mut State,
        mut change: Change<'_>,
        origin: Option<(&str, u64)>,
        quota: bool,
    ) -> Result<Numbered, Refusal> {
        let seq = state.head.seq + 1;
        let time_ns = now_ns().max(state.clock_ns + 1);
        let (created, reserved) = match &mut change {
            Change::Ops(ops, _) => number_creates(ops, state.head.table.next_ino),
            Change::Restore(..) | Change::Snapshot(_) | Change::DropSnapshot(_) => {
                (Vec::new(), None)
            }
        };
        let mut dump = Vec::new();
        let (body, parts, restored) = match change {
            Change::Ops(_, data)
                if data.iter().map(|part| part.len()).sum::<usize>() > MAX_COMMIT_BYTES =>
            {
                return Err(Refusal::new(
                    libc::E2BIG,
                    "commit carries more data than the limit",
                ));
            }
            Change::Ops(ops, data) => (Body::Ops(ops), data, None),
            Change::Restore(table, save_as) => {
                if super::fault("restore-append") {
                    return Err(storage("injected fault"));
                }
                bincode::serialize_into(&mut dump, &table).map_err(storage)?;
                let body = match save_as {
                    Some(name) => Body::RestoreAs { name: name },
                    None => Body::Restore,
                };
                (body, vec![dump.as_slice()], Some(table))
            }
            Change::Snapshot(name) => (Body::Snapshot { name: name }, Vec::new(), None),
            Change::DropSnapshot(name) => (Body::DropSnapshot { name: name }, Vec::new(), None),
        };
        let writer = origin.map(|(client_id, id)| Writer {
            client_id: client_id.to_string(),
            id: id,
        });
        let header = Header {
            run: state.head.writers.run().first_ino,
            seq: seq,
            time_ns: time_ns,
            writer: writer,
            body: body,
        };
        let head = segment::encode(&header, &parts).map_err(storage)?;
        let (obj, at) = state
            .active
            .as_ref()
            .map_or((seq, 0), |active| (active.obj, active.len));
        let place = Place {
            time_ns: time_ns,
            obj: obj,
            data_base: at + head.len() as u64,
        };
        let mut entry = Entry::new(seq, origin.map(|(client_id, _)| client_id.to_string()));
        let table = next_table(
            &state.head.table,
            &header.body,
            &place,
            restored,
            Some(&mut entry),
        )?;
        if table.next_ino > state.mark {
            self.flush_kick.notify_one();
            return Err(Refusal::new(
                libc::EAGAIN,
                "the disk is short of inode numbers until its store answers, try again",
            ));
        }
        let usage = match &header.body {
            Body::Ops(_) => usage_after(state.usage, &state.head.table, &table, entry.touched()),
            Body::Restore | Body::RestoreAs { .. } => block_in_place(|| table.usage()),
            Body::Snapshot { .. } | Body::DropSnapshot { .. } => state.usage,
        };
        if quota {
            let limits = self.limits();
            let grows_over = |max: Option<u64>, before: u64, after: u64| {
                max.is_some_and(|max| after > max && after > before)
            };
            let (inodes_before, inodes_after) = (
                state.head.table.inodes.len() as u64,
                table.inodes.len() as u64,
            );
            if grows_over(limits.bytes, state.usage.bytes, usage.bytes)
                || grows_over(limits.inodes, inodes_before, inodes_after)
            {
                return Err(Refusal::new(libc::EDQUOT, "the disk is over its limit"));
            }
        }
        let (file, zeroed) = match &state.active {
            Some(active) => (active.file.clone(), active.zeroed),
            None => (Arc::new(self.new_log(obj).map_err(storage)?), 0),
        };
        state.active = Some(Active {
            obj: obj,
            file: file.clone(),
            len: at,
            zeroed: at,
        });
        let written = write_record(&file, at, head, &parts)
            .and_then(|end| Ok((end, zero_ahead(&file, end, zeroed)?)));
        let (end, zeroed) = match written {
            Ok(written) => written,
            Err(error) => {
                let _ = file.set_len(at);
                return Err(storage(error));
            }
        };
        state.active = Some(Active {
            obj: obj,
            file: file,
            len: end,
            zeroed: zeroed,
        });
        state.clock_ns = time_ns;
        state.usage = usage;
        for ino in entry.touched() {
            if !table.inodes.contains_key(ino)
                && let Ok(view) = FileView::of(&state.head.table, *ino)
            {
                state.orphans.removed(*ino, view, seq, Instant::now());
            }
        }
        let mut writers = std::mem::take(&mut state.head.writers);
        writers.note(&header);
        let before = std::mem::replace(
            &mut state.head,
            Point {
                seq: seq,
                table: table,
                writers: writers,
            },
        );
        match &header.body {
            Body::Ops(_) => state.changes.push(entry),
            Body::Restore | Body::RestoreAs { .. } => state.changes.reset(seq),
            Body::Snapshot { .. } | Body::DropSnapshot { .. } => {}
        }
        state.waiting_since.get_or_insert_with(Instant::now);
        note_lifecycle(
            seq,
            &before.table,
            &header.body,
            time_ns,
            &mut state.snapshots,
            &mut state.lifecycle,
        );
        if end >= ROLL_BYTES {
            seal(state);
        }

        self.counters.commits.fetch_add(1, Ordering::Relaxed);
        Ok((created, reserved))
    }

    /// Applies a change that is not a resend. A change that reaches into a delegation of
    /// another mount recalls it and is refused with EAGAIN until it is given up. A shared
    /// writer that makes a directory gets a delegation on it, with inode numbers when it needs
    /// them.
    fn apply(
        &self,
        state: &mut State,
        mut change: Change<'_>,
        origin: Option<(&str, u64)>,
    ) -> Result<Committed, Refusal> {
        let client = origin.map(|(client_id, _)| client_id);
        let mount = client.filter(|client_id| *client_id != plain::BUCKET_WRITER);
        if let (Some(client_id), Change::Ops(ops, _)) = (mount, &change) {
            check_inos(state, client_id, ops)?;
        }
        let mut placed = None;
        if let (Some(plain), Change::Ops(ops, _)) = (&self.plain, &change) {
            let mut numbered = ops.clone();
            number_creates(&mut numbered, state.head.table.next_ino);
            placed = plain.check_namespace(state.placed.as_ref(), &state.head.table, &numbered)?;
        }
        let now = Instant::now();
        let waiting = match &change {
            Change::Ops(ops, _) => state.leases.conflicts(client, ops, &state.head.table, now),
            Change::Restore(..) => state.leases.conflicts_all(now),
            Change::Snapshot(_) | Change::DropSnapshot(_) => false,
        };
        if waiting {
            self.watchers.send_replace(());
            return Err(Refusal::new(
                libc::EAGAIN,
                "another mount is giving up a directory it changes alone, try again",
            ));
        }
        let grants = match (client, &mut change) {
            (Some(client_id), Change::Ops(ops, _)) => {
                let grants = state.leases.grants(client_id, ops, &state.head.table);
                if grants.as_ref().is_some_and(|grants| grants.reserve) {
                    ops.push(LogOp::Reserve {
                        first: 0,
                        count: INO_POOL,
                    });
                }
                grants
            }
            _ => None,
        };
        if let Change::Restore(_, Some(name)) = &change
            && state.snapshots.contains_key(name)
        {
            return Err(Refusal::new(libc::EEXIST, "snapshot already exists"));
        }
        if let Change::Restore(_, Some(_)) = &change {
            self.shared.admits_snapshot(state.snapshots.len())?;
        }
        let quota = matches!(change, Change::Ops(..)) && client != Some(plain::BUCKET_WRITER);
        let data_bytes: u64 = match &change {
            Change::Ops(_, data) => data.iter().map(|part| part.len() as u64).sum(),
            _ => 0,
        };
        if let (Some(plain), Change::Ops(ops, _)) = (self.plain.as_ref().filter(|_| quota), &change)
        {
            plain.admit(ops, data_bytes)?;
        }
        let (created, inos) = self.append(state, change, origin, quota)?;
        if let Some(plain) = &self.plain {
            plain.accepted(data_bytes);
        }
        if placed.is_some() {
            state.placed = placed;
        }
        if let Some(client_id) = client {
            state.leases.shipped(client_id, now);
        }
        let mut delegated: Vec<Ino> = Vec::new();
        if let (Some(client_id), Some(grants)) = (client, grants) {
            delegated.extend(grants.made.iter().filter_map(|index| created.get(*index)));
            state.leases.grant(client_id, &delegated);
            delegated.extend(grants.held);
            if inos.is_some() {
                state.leases.pooled(client_id);
            }
        }

        Ok(Committed {
            seq: state.head.seq,
            created: created,
            delegated: delegated,
            inos: inos,
            time_ns: state.clock_ns,
        })
    }

    /// Writes a checkpoint and drops all but the newest few. Returns the seq below which every
    /// kept checkpoint already covers the log, or None when the disk was taken over.
    async fn checkpoint(&self, point: Point) -> anyhow::Result<Option<u64>> {
        let store = self.store.as_ref();
        if !self.still_owner().await? {
            return Ok(None);
        }
        let bytes = encode_dump(point.seq, point.table, point.writers)
            .map_err(|refusal| anyhow::anyhow!(refusal.message))?;
        store
            .put(&store::ckpt(&self.id, point.seq), bytes.into())
            .await?;
        let mut all: Vec<u64> = store::list(store, &store::ckpts(&self.id))
            .await?
            .iter()
            .filter_map(|meta| store::tail_number(&meta.location))
            .collect();
        all.sort_unstable();
        let kept = all.split_off(all.len().saturating_sub(CHECKPOINTS_KEPT));
        for seq in all {
            store.delete(&store::ckpt(&self.id, seq)).await?;
        }

        Ok(Some(if kept.len() == CHECKPOINTS_KEPT {
            kept[0]
        } else {
            0
        }))
    }

    /// `commit` for callers inside this file, whose `build` may look at the whole state.
    /// Writes what `change` makes of the access record to the store and puts it in force, one
    /// change at a time. One-use sessions whose tokens expired are dropped on the way.
    async fn change_access(
        &self,
        change: impl FnOnce(&mut Access) -> Result<(), Refusal>,
    ) -> Result<(), Refusal> {
        let _changing = self.changing().await?;
        let current = self.access.borrow().clone();
        let mut next = (*current).clone();
        let now = unix_now();
        next.consumed
            .retain(|_, used| used.exp.saturating_add(TOKEN_GRACE.as_secs()) >= now);
        change(&mut next)?;
        if next == *current {
            return Ok(());
        }
        let record = serde_json::to_vec(&next).map_err(storage)?;
        self.store
            .put(&store::access(&self.id), record.into())
            .await
            .map_err(storage)?;
        self.access.send_replace(Arc::new(next));

        Ok(())
    }

    fn commit_with<'a>(
        &self,
        durable: bool,
        origin: Option<(&str, u64)>,
        build: impl FnOnce(&State) -> Result<Change<'a>, Refusal>,
    ) -> Result<Committed, Refusal> {
        let committed = {
            let mut state = self.lock();
            if state.closed {
                return Err(Refusal::new(libc::ENOENT, "disk was deleted"));
            }
            if self.retired.load(Ordering::SeqCst) {
                return Err(Refusal::new(libc::EAGAIN, "the disk is closing, try again"));
            }
            if let Some(refusal) = &state.fenced {
                return Err(refusal.clone());
            }
            state.leases.tick(Instant::now());
            if !self.shared.has_room() {
                return Err(Refusal::new(
                    libc::ENOSPC,
                    "the server's data dir is nearly full: no commit is taken until there is room",
                ));
            }
            let change = build(&state)?;
            let resent = origin
                .is_some_and(|(client_id, id)| id <= state.head.writers.last_commit(client_id));
            if !resent && self.immutable() && changes_files(&change) {
                return Err(Refusal::new(libc::EROFS, "the disk is immutable"));
            }
            if state.deleting && !is_of_the_mirror(origin, &change) {
                return Err(Refusal::new(
                    libc::EAGAIN,
                    "the disk is being deleted, try again",
                ));
            }
            match resent {
                true => Committed {
                    seq: state.head.seq,
                    created: Vec::new(),
                    delegated: Vec::new(),
                    inos: None,
                    time_ns: 0,
                },
                false => self.apply(&mut state, change, origin)?,
            }
        };
        self.commit_kick.notify_one();
        self.watchers.send_replace(());
        if let Some(plain) = &self.plain {
            plain.changed();
        }
        if durable && self.access.borrow().ack == Ack::Store {
            self.wait_stored(committed.seq)?;
        } else if durable {
            self.wait_durable(committed.seq).map_err(storage)?;
        }

        Ok(committed)
    }

    /// Stops the disk taking commits until the server restarts, for the reason `refusal` gives
    /// each later commit.
    fn fence(&self, refusal: Refusal) {
        eprintln!(
            "file-system: disk {}: {}, it takes no more commits",
            self.id, refusal.message
        );
        self.lock().fenced = Some(refusal);
        self.synced.notify_all();
    }

    /// Bytes of one extent that no local file had. Reads behind a running download of the
    /// segment when that is close, so a file read front to back costs one GET per segment;
    /// asks the store for just the range otherwise.
    async fn fetch(&self, disk: &str, extent: &Extent) -> Result<Vec<u8>, Refusal> {
        let cache = &self.shared.cache;
        let end = extent.off + extent.len;
        fill_cache(&self.shared, &self.store, disk, extent.obj);
        let mut out = vec![0u8; extent.len as usize];
        if let Some(mut progress) = cache
            .fill(disk, extent.obj)
            .filter(|progress| end <= progress.borrow().done + WAIT_AHEAD_BYTES)
        {
            let _ = progress
                .wait_for(|fill| fill.ended || fill.done >= end)
                .await;
            let paths = [
                cache.seg_path(disk, extent.obj),
                progress.borrow().part.clone(),
                cache.seg_path(disk, extent.obj),
            ];
            let read = |path: &PathBuf| {
                File::open(path).is_ok_and(|file| file.read_exact_at(&mut out, extent.off).is_ok())
            };
            if block_in_place(|| paths.iter().any(read)) {
                return Ok(out);
            }
        }
        let bytes = self
            .store
            .get_range(&store::seg(disk, extent.obj), extent.off..end)
            .await
            .map_err(storage)?;
        if bytes.len() as u64 != extent.len {
            return Err(storage(format!(
                "segment {} of disk {disk} is shorter than its extents",
                extent.obj
            )));
        }
        out.copy_from_slice(&bytes);

        Ok(out)
    }

    /// Makes every writable mount commit what it holds before a snapshot: asks each to flush
    /// through its pull and waits for its answer. A mount silent for the grace is passed over
    /// and loses its place, as one does that owes the flush for `lease::OWED_LIMIT`. After `JOIN_TIMEOUT` the caller is refused, so a snapshot never
    /// leaves out what a live mount kept back.
    async fn flush_mounts(&self) -> Result<(), Refusal> {
        let give_up = Instant::now() + JOIN_TIMEOUT;
        let flush = self.lock().leases.ask_flush(Instant::now());
        self.watchers.send_replace(());
        loop {
            let changed = self.lease_kick.notified();
            tokio::pin!(changed);
            changed.as_mut().enable();
            let Some(until) = self.lock().leases.unflushed(flush, Instant::now()) else {
                return Ok(());
            };
            if Instant::now() >= give_up {
                return Err(Refusal::new(
                    libc::EAGAIN,
                    "a mount did not flush in time, try again",
                ));
            }
            tokio::select! {
                _ = changed => {}
                _ = tokio::time::sleep_until(until.min(give_up).into()) => {}
            }
        }
    }

    /// How the uploads to the store and, for a plain disk, to its bucket are doing.
    fn lines(&self) -> impl Iterator<Item = &Line> {
        let bucket = self.plain.as_ref().map(|plain| plain.line.as_ref());

        [Some(self.line.as_ref()), bucket].into_iter().flatten()
    }

    fn lock(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Notes that the store holds every commit up to `seq`, which makes them durable too.
    fn mark_stored(&self, seq: u64) {
        let mut sync = self.sync.lock().unwrap_or_else(PoisonError::into_inner);
        sync.synced_seq = sync.synced_seq.max(seq);
        sync.stored_seq = sync.stored_seq.max(seq);
        self.synced.notify_all();
    }

    /// Creates the log file for commits from seq `obj` on and makes its name durable. On failure
    /// the file is removed again, so the next commit can create it.
    fn new_log(&self, obj: u64) -> std::io::Result<File> {
        let path = self.shared.cache.wal_path(&self.id, obj);
        let file = File::options()
            .create_new(true)
            .read(true)
            .write(true)
            .open(&path)?;
        let named = match (super::fault("new-log"), path.parent()) {
            (true, _) => Err(std::io::Error::other("injected fault")),
            (false, Some(dir)) => File::open(dir).and_then(|dir| dir.sync_all()),
            (false, None) => Ok(()),
        };
        if let Err(error) = named {
            let _ = std::fs::remove_file(&path);
            return Err(error);
        }

        Ok(file)
    }

    /// Asks the bucket mirror to look again once removed files are let go, so objects they held
    /// are deleted.
    fn orphans_released(&self) {
        if let Some(plain) = &self.plain {
            plain.changed();
        }
    }

    /// Segments of this disk that branches not yet in the store point into.
    fn pending_pins(&self) -> Option<HashSet<u64>> {
        let pins = self
            .shared
            .pending_pins
            .lock()
            .unwrap_or_else(PoisonError::into_inner);

        pins.get(&self.id)
            .map(|children| children.values().flatten().copied().collect())
    }

    /// How many bucket objects of a plain disk are behind its tree. 0 for other disks.
    fn plain_pending(&self) -> usize {
        self.plain
            .as_ref()
            .map_or(0, |plain| plain.status(&self.head().0).pending)
    }

    /// Puts a new disk or branch in the store: the markers that pin its parents' segments, the
    /// owner object, then its first checkpoint. Safe to repeat. `Some(false)` when the id
    /// belongs to another disk in the store; None when a parent has not uploaded what the
    /// branch points into yet.
    async fn publish(&self, seed: &Seed) -> anyhow::Result<Option<bool>> {
        let store = self.store.as_ref();
        let own = seed.table.own_disk() as usize;
        for (index, ancestor) in seed.table.disks.iter().enumerate().take(own) {
            let pins = block_in_place(|| seed.table.segments(index as u32));
            let stored: HashSet<u64> = store::list(store, &store::segs(ancestor))
                .await?
                .iter()
                .filter_map(|meta| store::tail_number(&meta.location))
                .collect();
            if !pins.is_subset(&stored) {
                return Ok(None);
            }
            let marker = bincode::serialize(&pins.into_iter().collect::<Vec<u64>>())?;
            store
                .put(&store::child(ancestor, &self.id), marker.into())
                .await?;
        }
        let first = store.get(&store::owner(&self.id)).await;
        let (mark, run) = {
            let state = self.lock();
            (state.mark, state.head.writers.run())
        };
        let claimed = claim(
            &self.shared,
            store,
            &self.id,
            Some(&seed.birth),
            (mark - INO_STEP, Some(run)),
            first,
        )
        .await?;
        let Some(owner) = claimed else {
            return Ok(Some(false));
        };
        let bytes = encode_dump(seed.seq, seed.table.clone(), Writers::default())
            .map_err(|refusal| anyhow::anyhow!(refusal.message))?;
        match store
            .put_opts(
                &store::ckpt(&self.id, seed.seq),
                bytes.into(),
                PutMode::Create.into(),
            )
            .await
        {
            Ok(_) | Err(object_store::Error::AlreadyExists { .. }) => {}
            Err(error) => return Err(error.into()),
        }
        let _ = self.owner.set(owner);
        block_in_place(|| remove_seed(&self.shared, &self.id))?;
        unpin(&self.shared, &self.id);

        Ok(Some(true))
    }

    /// Reads one extent from a local file into `out`: the log of the disk that owns the
    /// segment, which a branch may read before its parent has uploaded, or the read cache.
    /// False when no local file has it.
    /// Bytes of a plain file's bucket object, through the server's read cache: the aligned
    /// block of `BUCKET_RANGE_BYTES` that holds them, cut at `end`, is kept under the data dir
    /// by object, etag and place. Without an etag the object may change under its key, so the
    /// bytes come from the bucket every time.
    async fn read_bucket(
        &self,
        view: &FileView,
        source: &Source,
        extent: &Extent,
        end: u64,
    ) -> Result<Vec<u8>, Refusal> {
        let fetch = |block: Extent| async move {
            match &self.plain {
                Some(_) if plain::replaced(&self.head().0, source) => {
                    Err(Refusal::new(libc::EIO, "storage error"))
                }
                Some(plain) => plain.read(&self.id, source, &block).await,
                None => {
                    let origin = view.disks.front();
                    super::import::read(&self.shared, origin, source, &block).await
                }
            }
        };
        let Some(etag) = &source.etag else {
            return fetch(*extent).await;
        };
        let (block, id) = bucket_block(&source.key, etag, extent, end)?;
        let cache = &self.shared.cache;
        let path = cache.block_path(&self.id, id);
        let at = extent.off - block.off;
        let mut out = vec![0u8; extent.len as usize];
        let read = |file: File| file.read_exact_at(&mut out, at).is_ok();
        if block_in_place(|| File::open(&path).is_ok_and(read)) {
            cache.touch_block(&self.id, id);
            return Ok(out);
        }
        let bytes = fetch(block).await?;
        let kept = block_in_place(|| {
            let partial = path.with_extension("part");
            std::fs::create_dir_all(path.parent().context("block path has no parent")?)?;
            std::fs::write(&partial, &bytes)?;
            std::fs::rename(&partial, &path)?;

            anyhow::Ok(())
        });
        match kept {
            Ok(()) => cache.insert_block(&self.id, id, bytes.len() as u64),
            Err(error) => eprintln!(
                "file-system: disk {}: caching bucket bytes failed: {error:#}",
                self.id
            ),
        }
        out.copy_from_slice(&bytes[at as usize..][..extent.len as usize]);

        Ok(out)
    }

    fn read_local(&self, disk: &str, extent: &Extent, out: &mut [u8]) -> bool {
        let cache = &self.shared.cache;
        if File::open(cache.wal_path(disk, extent.obj))
            .is_ok_and(|file| file.read_exact_at(out, extent.off).is_ok())
        {
            return true;
        }
        let cached = File::open(cache.seg_path(disk, extent.obj))
            .is_ok_and(|file| file.read_exact_at(out, extent.off).is_ok());
        if cached {
            cache.touch(disk, extent.obj);
        }

        cached
    }

    /// Makes segment `obj` of disk `disk` local: downloads it into the read cache unless the
    /// log or the cache holds it, and waits for that. True once it is local.
    async fn warm_segment(&self, disk: &str, obj: u64) -> bool {
        let cache = &self.shared.cache;
        let local = || cache.wal_path(disk, obj).exists() || cache.seg_path(disk, obj).exists();
        if block_in_place(local) {
            cache.touch(disk, obj);
            return true;
        }
        fill_cache(&self.shared, &self.store, disk, obj);
        if let Some(mut progress) = cache.fill(disk, obj) {
            let _ = progress.wait_for(|fill| fill.ended).await;
        }

        block_in_place(local)
    }

    /// Brings the store up to date, round after round, until the disk closes: publishes a new
    /// disk, uploads sealed segments in order, puts and deletes snapshot objects, writes
    /// checkpoints and collects garbage after each. A round starts at most the upload delay
    /// after the oldest commit that no round has picked up, however many commits follow it,
    /// and takes everything committed until then as one segment.
    async fn run_uploader(self: Arc<Self>) {
        let mut backoff = MIN_BACKOFF;
        let mut last_checkpoint = Instant::now();
        let mut since_checkpoint = 0u32;
        let mut uploaded_point: Option<Point> = None;
        loop {
            let due = self
                .lock()
                .waiting_since
                .map(|since| since + self.shared.upload_delay);
            tokio::select! {
                _ = self.flush_kick.notified() => {}
                _ = self.commit_kick.notified(), if due.is_none() => continue,
                _ = tokio::time::sleep_until(due.unwrap_or_else(Instant::now).into()), if due.is_some() => {}
                _ = tokio::time::sleep(self.shared.checkpoint_every) => {}
            }
            let gate = self.upload_gate.lock().await;
            let seed = {
                let state = self.lock();
                if state.closed || state.fenced.is_some() || self.retired.load(Ordering::SeqCst) {
                    return;
                }

                state.unpublished.clone()
            };
            if let Err(error) = self.keep_mark_ahead().await {
                eprintln!(
                    "file-system: disk {}: could not set inode numbers aside, will retry: {error:#}",
                    self.id
                );
            }
            if let Some(seed) = seed {
                self.line.begins(0);
                match self.publish(&seed).await {
                    Ok(Some(true)) => {
                        self.line.took();
                        self.lock().unpublished = None;
                    }
                    Ok(Some(false)) => {
                        let _ = block_in_place(|| set_seed_aside(&self.shared, &self.id));
                        return self.fence(taken_over());
                    }
                    outcome => {
                        self.line.failed();
                        if let Err(error) = outcome {
                            eprintln!(
                                "file-system: disk {}: could not put the new disk in the store, will retry: {error:#}",
                                self.id
                            );
                        }
                        drop(gate);
                        tokio::time::sleep(backoff).await;
                        backoff = (backoff * 2).min(MAX_BACKOFF);
                        self.flush_kick.notify_one();
                        continue;
                    }
                }
            }
            {
                let mut state = self.lock();
                state.waiting_since = None;
                seal(&mut state);
            }
            loop {
                let next = {
                    let state = self.lock();
                    if state.closed || state.fenced.is_some() || self.retired.load(Ordering::SeqCst)
                    {
                        return;
                    }

                    state
                        .sealed
                        .front()
                        .map(|sealed| (sealed.obj, sealed.file.clone(), sealed.point.clone()))
                };
                let Some((obj, file, point)) = next else {
                    break;
                };
                self.line
                    .begins(file.metadata().map_or(0, |held| held.len()));
                match self.upload(obj, file).await {
                    Ok(true) => {
                        self.line.took();
                        self.lock().sealed.pop_front();
                        self.mark_stored(point.seq);
                        self.uploaded.send_replace(point.seq);
                        uploaded_point = Some(point);
                        since_checkpoint += 1;
                        backoff = MIN_BACKOFF;
                    }
                    Ok(false) => return self.fence(taken_over()),
                    Err(error) => {
                        self.line.failed();
                        if matches!(self.still_owner().await, Ok(false)) {
                            return self.fence(taken_over());
                        }
                        eprintln!(
                            "file-system: disk {}: upload of segment {obj} failed, will retry: {error:#}",
                            self.id
                        );
                        tokio::time::sleep(backoff).await;
                        backoff = (backoff * 2).min(MAX_BACKOFF);
                    }
                }
            }
            if let Err(error) = self.settle_lifecycle().await {
                self.line.failed();
                eprintln!(
                    "file-system: disk {}: snapshot objects are behind, will retry: {error:#}",
                    self.id
                );
                continue;
            }
            self.line.took();
            let due = since_checkpoint >= CHECKPOINT_SEGMENTS
                || last_checkpoint.elapsed() >= self.shared.checkpoint_every;
            let Some(point) = uploaded_point.take_if(|_| due) else {
                continue;
            };
            match self.checkpoint(point.clone()).await {
                Ok(Some(horizon)) => {
                    (last_checkpoint, since_checkpoint) = (Instant::now(), 0);
                    let mut state = self.lock();
                    state.gc_horizon = horizon;
                    state.evict_clients(point.seq, self.shared.evict_after);
                }
                Ok(None) => return self.fence(taken_over()),
                Err(error) => {
                    eprintln!(
                        "file-system: disk {}: checkpoint at seq {} failed, will retry: {error:#}",
                        self.id, point.seq
                    );
                    uploaded_point = Some(point);
                    continue;
                }
            }
            drop(gate);
            self.keep_usage().await;
            let Ok(maintenance) = self.maintenance.try_lock() else {
                continue;
            };
            if let Err(refusal) = self.sweep(maintenance).await {
                eprintln!(
                    "file-system: disk {}: garbage collection failed: {}",
                    self.id, refusal.message
                );
            }
        }
    }

    /// Puts and deletes snapshot objects for the records the store already has the log of, in
    /// log order. A checkpoint is only written after this, so recovery always replays a
    /// snapshot record whose object is not in the store yet.
    async fn settle_lifecycle(&self) -> anyhow::Result<()> {
        let store = self.store.as_ref();
        loop {
            let uploaded = *self.uploaded.borrow();
            let next = {
                let state = self.lock();
                let due = state
                    .lifecycle
                    .front()
                    .filter(|event| event.seq <= uploaded)
                    .cloned();

                due.map(|event| {
                    let pending = state
                        .snapshots
                        .get(&event.name)
                        .filter(|snapshot| snapshot.seq == Some(event.seq));
                    let table = pending
                        .and_then(|snapshot| snapshot.table.clone())
                        .filter(|_| event.put);
                    (event, table)
                })
            };
            let Some((event, table)) = next else {
                return Ok(());
            };
            let path = store::snap(&self.id, &event.name);
            match (event.put, table) {
                (true, Some(table)) => {
                    let bytes = encode_dump(event.seq, table, Writers::default())
                        .map_err(|refusal| anyhow::anyhow!(refusal.message))?;
                    store.put(&path, bytes.into()).await?;
                }
                (true, None) => {}
                (false, _) => match store.delete(&path).await {
                    Ok(()) | Err(object_store::Error::NotFound { .. }) => {}
                    Err(error) => return Err(error.into()),
                },
            }
            let mut state = self.lock();
            state.lifecycle.pop_front();
            if let Some(snapshot) = state
                .snapshots
                .get_mut(&event.name)
                .filter(|snapshot| snapshot.seq == Some(event.seq))
            {
                snapshot.table = None;
            }
        }
    }

    /// Raises the mark while there are still numbers below it. It is kept before any above it is given
    /// out.
    async fn keep_mark_ahead(&self) -> anyhow::Result<()> {
        let (mark, run) = {
            let state = self.lock();
            let next_ino = state.head.table.next_ino;
            if state.mark - next_ino > INO_STEP / 2 {
                return Ok(());
            }

            (mark_above(next_ino)?, state.head.writers.run())
        };
        block_in_place(|| write_mark(&self.shared, &self.id, mark))?;
        if let Some(owner) = self.owner.get() {
            raise_mark(self.store.as_ref(), &self.id, owner, (mark, run)).await?;
        }
        self.lock().mark = mark;

        Ok(())
    }

    /// Refuses with ESTALE when another server took the disk over. One the store has yet to hear of is
    /// this server's.
    pub async fn check_owner(&self) -> Result<(), Refusal> {
        if self.owner.get().is_some() && !self.still_owner().await.map_err(storage)? {
            return Err(Refusal::new(
                libc::ESTALE,
                "another server took over this disk",
            ));
        }

        Ok(())
    }

    /// True while the owner object in the store still names this server instance.
    async fn still_owner(&self) -> anyhow::Result<bool> {
        let bytes = self
            .store
            .get(&store::owner(&self.id))
            .await?
            .bytes()
            .await?;
        let current: OwnerRecord = serde_json::from_slice(&bytes)?;

        Ok(self.owner.get().is_some_and(|owner| owner.same(&current)))
    }

    /// One garbage collection round, under the maintenance lock.
    async fn sweep(
        &self,
        mut maintenance: tokio::sync::MutexGuard<'_, Maintenance>,
    ) -> Result<Collected, Refusal> {
        let store = self.store.as_ref();
        if self.owner.get().is_none() {
            return Ok(Collected::default());
        }
        self.check_owner().await?;
        let sizes: HashMap<u64, u64> = store::list(store, &store::segs(&self.id))
            .await
            .map_err(storage)?
            .iter()
            .filter_map(|meta| Some((store::tail_number(&meta.location)?, meta.size)))
            .collect();
        let stored: Vec<u64> = sizes.keys().copied().collect();
        let (table, horizon, snapshots, orphaned) = {
            let state = self.lock();

            (
                state.head.table.clone(),
                state.gc_horizon,
                state.snapshots.keys().cloned().collect::<Vec<String>>(),
                state.orphans.segments(&self.id),
            )
        };
        let mut live = block_in_place(|| table.segments(table.own_disk()));
        live.extend(orphaned);
        let mut in_snapshots: HashSet<u64> = HashSet::new();
        maintenance
            .snapshot_segments
            .retain(|name, _| snapshots.contains(name));
        for name in snapshots {
            if !maintenance.snapshot_segments.contains_key(&name) {
                let (table, _) = self.snapshot_table(&name).await?;
                let segments = block_in_place(|| table.segments(table.own_disk()));
                maintenance.snapshot_segments.insert(name.clone(), segments);
            }
            in_snapshots.extend(
                maintenance
                    .snapshot_segments
                    .get(&name)
                    .into_iter()
                    .flatten(),
            );
        }
        for marker in store::list(store, &store::children(&self.id))
            .await
            .map_err(storage)?
        {
            let bytes = store
                .get(&marker.location)
                .await
                .map_err(storage)?
                .bytes()
                .await
                .map_err(storage)?;
            live.extend(bincode::deserialize::<Vec<u64>>(&bytes).map_err(storage)?);
        }
        live.extend(self.pending_pins().into_iter().flatten());
        let checkpoint_bytes = in_snapshots
            .difference(&live)
            .filter_map(|obj| sizes.get(obj))
            .sum();
        *self
            .checkpoint_bytes
            .lock()
            .unwrap_or_else(PoisonError::into_inner) = Some(checkpoint_bytes);
        live.extend(in_snapshots);
        let dead: HashSet<u64> = stored
            .iter()
            .copied()
            .filter(|obj| *obj <= horizon && !live.contains(obj))
            .collect();
        let doomed: Vec<u64> = dead.intersection(&maintenance.condemned).copied().collect();
        for obj in &doomed {
            store
                .delete(&store::seg(&self.id, *obj))
                .await
                .map_err(storage)?;
            self.shared.cache.remove(&self.id, *obj);
        }
        maintenance.condemned = dead
            .into_iter()
            .filter(|obj| !doomed.contains(obj))
            .collect();

        Ok(Collected {
            deleted: doomed.len(),
            condemned: maintenance.condemned.len(),
            segments: stored.len() - doomed.len(),
        })
    }

    /// Puts one sealed log file in the store and moves it into the read cache. A `file://`
    /// store on the same filesystem gets a hard link instead of a copy. False when another
    /// server owns the disk now. The owner is checked after the put: a put that landed before the
    /// check is in the history the next owner recovers, so with `Ack::Store` its commits may be
    /// acknowledged, also when that took force meanwhile.
    async fn upload(&self, obj: u64, file: Arc<File>) -> anyhow::Result<bool> {
        if super::fault("pause-segment") {
            tokio::time::sleep(FAULT_PAUSE).await;
        }
        let store = &self.store;
        let path = self.shared.cache.wal_path(&self.id, obj);
        let target = store::seg(&self.id, obj);
        let linked = match &self.local_store {
            Some(root) => block_in_place(|| link_into(&file, &path, &root.join(target.as_ref())))?,
            None => false,
        };
        if !linked {
            let bytes = bytes::Bytes::from(tokio::fs::read(&path).await?);
            let sent = store.put_opts(&target, bytes.clone().into(), PutMode::Create.into());
            match LINE.scope(Arc::clone(&self.line), sent).await {
                Ok(_) => {}
                Err(object_store::Error::AlreadyExists { .. }) => {
                    let found = store.get(&target).await?;
                    let version = UpdateVersion {
                        e_tag: found.meta.e_tag.clone(),
                        version: found.meta.version.clone(),
                    };
                    let there = found.bytes().await?;
                    if there != bytes && !came_late(&there, &bytes) {
                        return Ok(false);
                    }
                    let mode = PutMode::Update(version);
                    if there != bytes && !put_as(store, &target, bytes, mode).await? {
                        return Ok(false);
                    }
                }
                Err(error) => return Err(error.into()),
            }
        }
        if !self.still_owner().await? {
            return Ok(false);
        }
        tokio::fs::rename(&path, self.shared.cache.seg_path(&self.id, obj)).await?;
        self.shared
            .cache
            .insert(&self.id, obj, file.metadata()?.len());

        Ok(true)
    }

    /// Blocks until commit `seq` is on stable storage. One waiter syncs for all that queue up
    /// behind it. After a failed sync the kernel may have dropped the pages it could not write
    /// and a later sync can succeed without them, so every waiter from then on fails and the
    /// disk is fenced: only a restart, which replays what the log really holds, lifts it.
    fn wait_durable(&self, seq: u64) -> std::io::Result<()> {
        let mut sync = self.sync.lock().unwrap_or_else(PoisonError::into_inner);
        loop {
            if sync.failed {
                return Err(std::io::Error::other("an earlier fsync of the log failed"));
            }
            if sync.synced_seq >= seq {
                return Ok(());
            }
            if sync.leader {
                sync = self
                    .synced
                    .wait(sync)
                    .unwrap_or_else(PoisonError::into_inner);
                continue;
            }
            sync.leader = true;
            drop(sync);
            let (head_seq, files): (u64, Vec<Arc<File>>) = {
                let state = self.lock();
                let sealed = state.sealed.iter().map(|sealed| sealed.file.clone());

                (
                    state.head.seq,
                    sealed
                        .chain(state.active.as_ref().map(|active| active.file.clone()))
                        .collect(),
                )
            };
            let started = Instant::now();
            let result = match super::fault("sync-data") {
                true => Err(std::io::Error::other("injected fault")),
                false => files.iter().try_for_each(|file| file.sync_data()),
            };
            self.counters.fsync(started.elapsed());
            sync = self.sync.lock().unwrap_or_else(PoisonError::into_inner);
            sync.leader = false;
            match &result {
                Ok(()) => sync.synced_seq = sync.synced_seq.max(head_seq),
                Err(_) => sync.failed = true,
            }
            self.synced.notify_all();
            if let Err(error) = result {
                drop(sync);
                self.fence(Refusal::new(
                    libc::EIO,
                    "an fsync of the log failed: the disk is read-only until the server restarts",
                ));
                return Err(error);
            }
        }
    }

    /// Blocks until commit `seq` is in a segment in the store, for a disk with `Ack::Store`.
    /// The uploader puts what the log holds at once, so one put answers every commit that
    /// queued behind it. Fails when the disk stops taking commits, or when no upload gets on for
    /// `line::stall`; the commit then still goes to the store later.
    fn wait_stored(&self, seq: u64) -> Result<(), Refusal> {
        self.flush_kick.notify_one();
        let began = Instant::now();
        loop {
            {
                let state = self.lock();
                if let Some(refusal) = &state.fenced {
                    return Err(refusal.clone());
                }
                if state.closed || self.retired.load(Ordering::SeqCst) {
                    return Err(Refusal::new(
                        libc::EIO,
                        "the disk closed before the store took the commit",
                    ));
                }
            }
            let sync = self.sync.lock().unwrap_or_else(PoisonError::into_inner);
            if sync.stored_seq >= seq {
                return Ok(());
            }
            let now = Instant::now();
            let deadline = self.line.patient_until(began);
            if now >= deadline {
                let message = format!(
                    "the store has taken nothing for {} s: the commit is in the data dir alone",
                    line::stall().as_secs()
                );
                return Err(Refusal::new(libc::EIO, &message));
            }
            let wait = (deadline - now).min(Duration::from_millis(100));
            drop(self.synced.wait_timeout(sync, wait));
        }
    }
}

impl Default for Writers {
    /// A disk nobody wrote yet.
    fn default() -> Self {
        Writers {
            changed_by: None,
            changed_seq: 0,
            last: HashMap::new(),
            other_seq: 0,
            pools: HashMap::new(),
            runs: VecDeque::new(),
            restored: None,
            latest_ns: 0,
        }
    }
}

impl OwnerRecord {
    /// True when `other` is the same ownership, whatever its mark is by now.
    fn same(&self, other: &OwnerRecord) -> bool {
        (&self.instance, self.epoch, &self.birth) == (&other.instance, other.epoch, &other.birth)
    }
}

impl Point {
    /// Begins the run that gives out inode numbers from `first_ino` on.
    fn begin(&mut self, first_ino: Ino) {
        self.table.next_ino = self.table.next_ino.max(first_ino);
        let runs = &mut self.writers.runs;
        runs.push_back(Run {
            first_ino: first_ino,
            seq: self.seq,
        });
        if runs.len() > RUNS_KEPT
            && let Some(oldest) = runs.pop_front()
        {
            // For a mount away since before the oldest one kept, everything after that may be lost.
            runs[0].seq = oldest.seq;
        }
    }
}

impl Run {
    /// True for a record that an earlier run wrote after this one had begun.
    fn ends(&self, header: &Header) -> bool {
        header.run < self.first_ino && header.seq > self.seq
    }

    /// True when the first record of `rest` is such a one.
    fn ends_at(&self, rest: &[u8]) -> bool {
        segment::first_header(rest).is_some_and(|header| self.ends(&header))
    }
}

impl Writers {
    /// The run that goes on now, and where the disk stood when the first one after `run` began.
    fn opened(&self, run: Ino) -> Opened {
        let after = self.runs.partition_point(|known| known.first_ino <= run);

        Opened {
            run: self.run().first_ino,
            seq: self.runs.get(after).map_or(u64::MAX, |run| run.seq),
        }
    }

    /// The latest run, the default on a disk that was never open.
    fn run(&self) -> Run {
        self.runs.back().copied().unwrap_or_default()
    }

    /// The highest commit id applied for `client_id`, 0 for none.
    fn last_commit(&self, client_id: &str) -> u64 {
        self.last.get(client_id).map_or(0, |(id, _)| *id)
    }

    /// Takes in one record. Every client that ever committed is remembered, so a resend after
    /// any number of other writers is still spotted.
    fn note(&mut self, header: &Header) {
        let (seq, body) = (header.seq, &header.body);
        self.latest_ns = self.latest_ns.max(header.time_ns);
        let changes_tree = match body {
            Body::Ops(ops) => !ops.iter().all(LogOp::is_bookkeeping),
            Body::Restore | Body::RestoreAs { .. } => true,
            Body::Snapshot { .. } | Body::DropSnapshot { .. } => false,
        };
        let by = header
            .writer
            .as_ref()
            .map(|writer| writer.client_id.clone());
        if changes_tree {
            if by != self.changed_by {
                self.other_seq = self.changed_seq;
            }
            self.changed_by = by;
            self.changed_seq = seq;
        }
        if matches!(body, Body::Restore | Body::RestoreAs { .. }) {
            self.restored = Some(Restored {
                seq: seq,
                time_ns: header.time_ns,
            });
        }
        let Some(writer) = &header.writer else {
            return;
        };
        if let Body::Ops(ops) = body {
            for op in ops {
                if let LogOp::Reserve { first, count } = op {
                    let end = first.saturating_add(*count);
                    let ranges = self.pools.entry(writer.client_id.clone()).or_default();
                    ranges.push_back((*first, end));
                    if ranges.len() > RANGES_KEPT {
                        ranges.pop_front();
                    }
                }
            }
        }
        self.last.insert(writer.client_id.clone(), (writer.id, seq));
    }

    /// True when `ino` lies in a range of inode numbers set aside for `client_id`.
    fn pooled(&self, client_id: &str, ino: Ino) -> bool {
        let ranges = self.pools.get(client_id);
        let holds = |(first, end): &(Ino, Ino)| (*first..*end).contains(&ino);

        ranges.is_some_and(|ranges| ranges.iter().any(holds))
    }

    /// Forgets the clients `keep` lets go whose last commit is at or below `covered`: what a
    /// checkpoint holds. The inode numbers of the latest `POOLS_KEPT` of them stay theirs.
    fn evict(&mut self, covered: u64, keep: impl Fn(&str) -> bool) {
        self.last
            .retain(|client_id, (_, seq)| *seq > covered || keep(client_id));
        let gone = self.pools.iter().filter(|(client_id, _)| !keep(client_id));
        let mut gone: Vec<(Ino, String)> = gone
            .filter_map(|(client_id, ranges)| Some((ranges.back()?.0, client_id.clone())))
            .collect();
        gone.sort_unstable();
        for (_, client_id) in gone.iter().rev().skip(POOLS_KEPT) {
            self.pools.remove(client_id);
        }
    }

    /// True when someone other than `client_id` changed the tree after `seq`.
    fn stale(&self, seq: u64, client_id: &str) -> bool {
        match self.changed_by.as_deref() == Some(client_id) {
            true => self.other_seq > seq,
            false => self.changed_seq > seq,
        }
    }
}

impl FileView {
    /// The bucket object this content still reads bytes from. None when it reads none, or reads
    /// them from a local copy.
    pub fn bucket_source(&self) -> Option<&Source> {
        let reads =
            self.kept.is_none() && self.extents.extents().any(|extent| extent.disk == BUCKET);

        self.source.as_deref().filter(|_| reads)
    }

    /// Reads bucket bytes from `kept`, a local copy of the source object, from now on. None means
    /// the object is gone and nothing stands in for it.
    pub fn keep(&mut self, kept: Option<Arc<File>>) {
        match kept {
            Some(kept) => self.kept = Some(kept),
            None => self.source = None,
        }
    }

    /// The content of file `ino` as `table` has it.
    pub fn of(table: &Table, ino: Ino) -> Result<FileView, Refusal> {
        match table.inodes.get(&ino).map(|inode| &inode.body) {
            Some(table::Body::File {
                extents,
                size,
                source,
            }) => Ok(FileView {
                size: *size,
                disks: table.disks.clone(),
                extents: extents.clone(),
                kept: None,
                source: source.clone(),
            }),
            Some(table::Body::Dir { .. }) => Err(Refusal::new(libc::EISDIR, "is a directory")),
            Some(table::Body::Symlink { .. }) => Err(Refusal::new(libc::EINVAL, "is a symlink")),
            Some(table::Body::Fifo | table::Body::Socket | table::Body::Whiteout) => {
                Err(Refusal::new(libc::EINVAL, "is not a file"))
            }
            None => Err(Refusal::new(libc::ENOENT, "no such inode")),
        }
    }

    /// Where the bytes this content reads from its bucket object end.
    pub fn bucket_end(&self) -> u64 {
        let bucket = self
            .extents
            .extents()
            .filter(|extent| extent.disk == BUCKET);

        bucket
            .map(|extent| extent.off + extent.len)
            .max()
            .unwrap_or(0)
    }

    /// The segment objects of disk `disk` that this content points into.
    pub fn segments(&self, disk: &str) -> impl Iterator<Item = u64> {
        let own = move |extent: &&Extent| {
            let named = self.disks.get(extent.disk as usize);

            named.is_some_and(|name| name == disk)
        };

        self.extents.extents().filter(own).map(|extent| extent.obj)
    }
}

/// Makes a new, empty disk: a seed file in the data dir, durable when this returns. The disk
/// reaches the store in the background. False when the disk already exists locally.
pub fn create(shared: &Shared, id: &str, root: Owner) -> Result<bool, Refusal> {
    let seed = Seed {
        birth: birth()?,
        seq: 0,
        table: Table::fresh(id, root, now_ns()),
    };

    block_in_place(|| write_seed(shared, id, &seed)).map_err(storage)
}

/// Has the disk `id`, which is about to be made, wait for the store with its first commit on. What an
/// earlier try left stays.
pub async fn ack_from_store(store: &dyn ObjectStore, id: &str) -> Result<(), Refusal> {
    let access = Access {
        ack: Ack::Store,
        ..Access::default()
    };
    let record = serde_json::to_vec(&access).map_err(storage)?;
    put_as(store, &store::access(id), record.into(), PutMode::Create)
        .await
        .map_err(storage)?;

    Ok(())
}

/// Finds what an earlier run left in the data dir. Returns the disks the server's store does
/// not list: those not in it yet, after pinning the segments they point into, and plain disks.
/// Also returns the disks that have local work, which are opened without waiting for a client:
/// those and the disks with log files to upload.
pub fn local_work(shared: &Shared) -> anyhow::Result<(Vec<String>, Vec<String>)> {
    let (mut local_only, mut unfinished) = (Vec::new(), Vec::new());
    for id in shared.cache.disks()? {
        let has_log = !local_logs(&shared.cache.disk_dir(&id).join("wal"))
            .unwrap_or_default()
            .is_empty();
        let seed = read_seed(shared, &id)?;
        if let Some(seed) = &seed {
            pin_seed(shared, &id, &seed.table);
        }
        if seed.is_some() || plain::is_plain(shared, &id) {
            local_only.push(id.clone());
            unfinished.push(id);
        } else if has_log {
            unfinished.push(id);
        }
    }

    Ok((local_only, unfinished))
}

/// The numbers of the log files in `folder`, lowest first, without the ones that were set aside.
fn local_logs(folder: &Path) -> std::io::Result<Vec<u64>> {
    let mut logs = Vec::new();
    for file in std::fs::read_dir(folder)? {
        logs.extend(file?.file_name().to_string_lossy().parse::<u64>().ok());
    }
    logs.sort_unstable();

    Ok(logs)
}

/// Logs a storage or internal failure and turns it into the errno a caller sees. The detail
/// stays in the server log.
pub fn storage(error: impl Display) -> Refusal {
    eprintln!("file-system: storage error: {error}");

    Refusal::new(libc::EIO, "storage error")
}

/// Takes ownership of a disk in the store: a conditional put that raises the epoch, so the
/// previous owner sees it moved and stops uploading. `first` is the owner object as it was
/// just read. With `birth`, the disk is one this server created: the owner object is made
/// when it is missing, and None is returned when it belongs to another disk of this id. The new
/// owner's inode numbers are the `INO_STEP` below its mark, above `mark` and all of the previous one.
/// Without a `run` the record keeps the one it had, until the new owner's begins.
async fn claim(
    shared: &Shared,
    store: &dyn ObjectStore,
    id: &str,
    birth: Option<&Birth>,
    (mark, run): (Ino, Option<Run>),
    first: object_store::Result<GetResult>,
) -> anyhow::Result<Option<OwnerRecord>> {
    let path = store::owner(id);
    let mut found = first;
    for _ in 0..5 {
        let (epoch, mode, kept_birth, before, latest) = match found {
            Ok(found) => {
                let version = UpdateVersion {
                    e_tag: found.meta.e_tag.clone(),
                    version: found.meta.version.clone(),
                };
                let previous: OwnerRecord = serde_json::from_slice(&found.bytes().await?)?;
                if birth.is_some_and(|birth| *birth != previous.birth) {
                    return Ok(None);
                }
                ensure!(previous.format == FORMAT, OtherVersion);
                let mode = PutMode::Update(version);
                let epoch = previous.epoch + 1;
                (epoch, mode, previous.birth, previous.mark, previous.run)
            }
            Err(object_store::Error::NotFound { .. }) => (
                1,
                PutMode::Create,
                // Without one it is what a purge that stopped short left, opened to be purged.
                match birth {
                    Some(birth) => birth.clone(),
                    None => self::birth().map_err(|refusal| anyhow::anyhow!(refusal.message))?,
                },
                0,
                Run::default(),
            ),
            Err(error) => return Err(error.into()),
        };
        let owner = OwnerRecord {
            format: FORMAT,
            instance: shared.instance.clone(),
            epoch: epoch,
            birth: kept_birth,
            mark: mark_above(before.max(mark))?,
            run: run.unwrap_or(latest),
        };
        let body = serde_json::to_vec(&owner)?;
        if put_as(store, &path, body.into(), mode).await? {
            return Ok(Some(owner));
        }
        found = store.get(&path).await;
    }

    bail!("could not take ownership of disk {id}: the owner object keeps changing")
}

/// Writes object `path`. False when the one there is not what `mode` expects; a `file://` store cannot tell.
async fn put_as(
    store: &dyn ObjectStore,
    path: &object_store::path::Path,
    body: bytes::Bytes,
    mode: PutMode,
) -> anyhow::Result<bool> {
    match store.put_opts(path, body.clone().into(), mode.into()).await {
        Ok(_) => Ok(true),
        Err(object_store::Error::NotImplemented { .. }) => {
            store.put(path, body.into()).await?;

            Ok(true)
        }
        Err(
            object_store::Error::AlreadyExists { .. } | object_store::Error::Precondition { .. },
        ) => Ok(false),
        Err(error) => Err(error.into()),
    }
}

/// Raises the mark in the owner object, which has to be still `owner`'s, and names its run.
async fn raise_mark(
    store: &dyn ObjectStore,
    id: &str,
    owner: &OwnerRecord,
    (mark, run): (Ino, Run),
) -> anyhow::Result<()> {
    let path = store::owner(id);
    let found = store.get(&path).await?;
    let version = UpdateVersion {
        e_tag: found.meta.e_tag.clone(),
        version: found.meta.version.clone(),
    };
    let current: OwnerRecord = serde_json::from_slice(&found.bytes().await?)?;
    let raised = OwnerRecord {
        mark: mark.max(current.mark),
        run: run,
        ..owner.clone()
    };
    let body = serde_json::to_vec(&raised)?;
    let raised =
        owner.same(&current) && put_as(store, &path, body.into(), PutMode::Update(version)).await?;
    ensure!(raised, "another server took over this disk");

    Ok(())
}

/// Reads a checkpoint or snapshot of `FORMAT`, the only one this server reads.
fn decode_dump(bytes: &[u8]) -> anyhow::Result<Dump> {
    let format: u32 = bincode::deserialize(bytes)?;
    if format != FORMAT {
        return Err(OtherVersion.into());
    }

    Ok(bincode::deserialize(bytes)?)
}

/// Serializes a checkpoint or snapshot in one pass over the table.
fn encode_dump(seq: u64, table: Table, writers: Writers) -> Result<Vec<u8>, Refusal> {
    let mut bytes = Vec::with_capacity(table.inodes.len() * DUMP_BYTES_PER_INODE);
    let dump = Dump {
        format: FORMAT,
        seq: seq,
        writers: writers,
        table: table,
    };
    block_in_place(|| bincode::serialize_into(&mut bytes, &dump)).map_err(storage)?;

    Ok(bytes)
}

/// Downloads a whole segment into the read cache in the background, once per segment, and
/// reports how far it is so reads can be served from the part that has arrived.
fn fill_cache(shared: &Arc<Shared>, store: &Arc<dyn ObjectStore>, disk: &str, obj: u64) {
    let Some(progress) = shared.cache.begin_fill(disk, obj) else {
        return;
    };
    let (shared, store, disk) = (shared.clone(), store.clone(), disk.to_string());
    tokio::spawn(async move {
        let fetched: anyhow::Result<u64> = async {
            let partial = progress.borrow().part.clone();
            std::fs::create_dir_all(partial.parent().context("segment path has no parent")?)?;
            let mut file = File::create(&partial)?;
            let mut chunks = store.get(&store::seg(&disk, obj)).await?.into_stream();
            let mut done = 0u64;
            while let Some(chunk) = chunks.try_next().await? {
                block_in_place(|| file.write_all(&chunk))?;
                done += chunk.len() as u64;
                progress.send_modify(|fill| fill.done = done);
            }

            Ok(done)
        }
        .await;
        let size = fetched.as_ref().ok().copied();
        let kept = shared.cache.end_fill(&disk, obj, &progress, size);
        if let Err(error) = fetched.and_then(|_| Ok(kept?)) {
            eprintln!("file-system: disk {disk}: caching segment {obj} failed: {error:#}");
        }
        progress.send_modify(|fill| fill.ended = true);
    });
}

/// True when segment `there` is of an earlier run than `ours` of the same name: a server put it after it
/// had lost the disk, and no recovery takes it.
fn came_late(there: &[u8], ours: &[u8]) -> bool {
    let runs = segment::first_header(there).zip(segment::first_header(ours));

    runs.is_some_and(|(there, ours)| there.run < ours.run)
}

/// The mark for a server that gives out inode numbers from `next_ino` on.
fn mark_above(next_ino: Ino) -> anyhow::Result<Ino> {
    next_ino
        .checked_add(INO_STEP)
        .context("no inode numbers are left")
}

/// True when the store has segment `obj` of disk `id` with these `bytes`.
async fn stored(store: &dyn ObjectStore, id: &str, obj: u64, bytes: &[u8]) -> anyhow::Result<bool> {
    match store.get(&store::seg(id, obj)).await {
        Ok(found) => Ok(found.bytes().await? == bytes),
        Err(object_store::Error::NotFound { .. }) => Ok(false),
        Err(error) => Err(error.into()),
    }
}

/// Makes a synced log file appear in a `file://` store as a hard link. False when the store is
/// on another filesystem and the caller has to copy. An existing target with other bytes is another
/// server's segment: replaced when it came late, an error otherwise.
fn link_into(file: &File, path: &Path, target: &Path) -> anyhow::Result<bool> {
    file.sync_all()?;
    let folder = target.parent().context("segment path has no parent")?;
    if !folder.exists() {
        std::fs::create_dir_all(folder)?;
        File::open(folder.parent().unwrap_or(folder))?.sync_all()?;
    }
    match std::fs::hard_link(path, target) {
        Ok(()) => {}
        Err(error) if error.kind() == std::io::ErrorKind::CrossesDevices => return Ok(false),
        Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {
            let (there, ours) = (std::fs::read(target)?, std::fs::read(path)?);
            ensure!(
                there == ours || came_late(&there, &ours),
                "segment {} already exists with other content",
                target.display()
            );
            if there != ours {
                let partial = target.with_extension("part");
                let _ = std::fs::remove_file(&partial);
                std::fs::hard_link(path, &partial)?;
                std::fs::rename(&partial, target)?;
            }
        }
        Err(error) => return Err(error.into()),
    }
    File::open(folder)?.sync_all()?;

    Ok(true)
}

/// The table after one record. `restored` is the table a `Restore` record carries. `entry`
/// collects what the ops touch, for the change history.
fn next_table(
    current: &Table,
    body: &Body,
    place: &Place,
    restored: Option<Table>,
    mut entry: Option<&mut Entry>,
) -> Result<Table, Refusal> {
    match (body, restored) {
        (Body::Ops(ops), _) => {
            let mut table = current.clone();
            for op in ops {
                if let Some(entry) = &mut entry {
                    entry.note(&table, op);
                }
                table.apply(op, place)?;
            }

            Ok(table)
        }
        (Body::Restore | Body::RestoreAs { .. }, Some(mut table)) => {
            table.next_ino = table.next_ino.max(current.next_ino);
            table.stamp_changed(current, place.time_ns);

            Ok(table)
        }
        (Body::Restore | Body::RestoreAs { .. }, None) => {
            Err(Refusal::new(libc::EINVAL, "restore record without a table"))
        }
        (Body::Snapshot { .. } | Body::DropSnapshot { .. }, _) => Ok(current.clone()),
    }
}

/// Keeps the snapshot list in step with a record that was just applied, and
/// queues what the store still has to be told. `before` is the tree as it was before record
/// `seq`: what a snapshot or the `save_as` of a restore names.
fn note_lifecycle(
    seq: u64,
    before: &Table,
    body: &Body,
    time_ns: i64,
    snapshots: &mut BTreeMap<String, Snapshot>,
    lifecycle: &mut VecDeque<Lifecycle>,
) {
    let (name, put) = match body {
        Body::Snapshot { name } | Body::RestoreAs { name } => (name, true),
        Body::DropSnapshot { name } => (name, false),
        Body::Ops(_) | Body::Restore => return,
    };
    if put {
        snapshots.insert(
            name.clone(),
            Snapshot {
                created_ns: time_ns,
                seq: Some(seq),
                table: Some(before.clone()),
            },
        );
    } else {
        snapshots.remove(name);
    }
    lifecycle.push_back(Lifecycle {
        seq: seq,
        name: name.clone(),
        put: put,
    });
}

/// What the files hold after a record that changed the inodes in `touched`.
fn usage_after(before: Usage, old: &Table, new: &Table, touched: &[Ino]) -> Usage {
    let unique: HashSet<&Ino> = touched.iter().collect();
    let (removed, added) = unique.into_iter().fold(
        (Usage::default(), Usage::default()),
        |(removed, added), ino| {
            (
                removed.plus(old.usage_of(*ino)),
                added.plus(new.usage_of(*ino)),
            )
        },
    );

    before.plus(added).minus(removed)
}

/// True for a change an immutable disk refuses: one to its files. A plain disk's mirror of
/// its bucket and snapshots go on.
fn changes_files(change: &Change) -> bool {
    match change {
        Change::Ops(ops, _) => ops.iter().any(|op| !matches!(op, LogOp::Plain(_))),
        Change::Restore(..) => true,
        Change::Snapshot(_) | Change::DropSnapshot(_) => false,
    }
}

/// True for what the server itself commits as it brings a plain disk and its bucket in line.
fn is_of_the_mirror(origin: Option<(&str, u64)>, change: &Change) -> bool {
    let bookkeeping =
        matches!(change, Change::Ops(ops, _) if ops.iter().all(LogOp::is_bookkeeping));

    bookkeeping || origin.is_some_and(|(client_id, _)| client_id == plain::BUCKET_WRITER)
}

/// Refuses inode numbers a mount picked outside the ranges set aside for it, or one kept for a removed
/// file, and more than one new range in a commit. 0 asks the server to pick, and a number in use is left
/// to the table, which answers EEXIST.
fn check_inos(state: &State, client_id: &str, ops: &[LogOp]) -> Result<(), Refusal> {
    let table = &state.head.table;
    let ranges = ops.iter().filter(|op| matches!(op, LogOp::Reserve { .. }));
    if ranges.count() > 1 {
        return Err(Refusal::new(
            libc::EINVAL,
            "a commit asks for one range of inode numbers at most",
        ));
    }
    for op in ops {
        let LogOp::Change(Op::Create { ino, .. }) = op else {
            continue;
        };
        let ino = *ino;
        if ino <= ROOT_INO || table.inodes.contains_key(&ino) {
            continue;
        }
        if state.orphans.view(ino).is_some() || !state.head.writers.pooled(client_id, ino) {
            return Err(Refusal::new(
                libc::EINVAL,
                "that inode number was not set aside for this mount",
            ));
        }
    }

    Ok(())
}

/// Gives every `Create` that came with `ino` 0 the next free inode number, counting up from
/// `next_ino`, and returns the numbers it gave. A `Reserve` with `first` 0 is placed the same
/// way, and its range `[first, end)` is returned too.
pub(super) fn number_creates(ops: &mut [LogOp], next_ino: Ino) -> Numbered {
    let mut next = next_ino;
    let mut created = Vec::new();
    let mut reserved = None;
    for op in ops {
        match op {
            LogOp::Change(Op::Create { ino, .. }) => {
                if *ino == 0 {
                    *ino = next;
                    created.push(next);
                }
                next = next.max(ino.saturating_add(1));
            }
            LogOp::Reserve { first, count } => {
                if *first == 0 {
                    *first = next;
                    reserved = Some((next, next.saturating_add(*count)));
                }
                next = next.max(first.saturating_add(*count));
            }
            _ => {}
        }
    }

    (created, reserved)
}

/// The wall clock. The `clock-behind` test hook makes its first reading 0, as after a clock
/// that stepped back.
fn now_ns() -> i64 {
    if super::fault("clock-behind") {
        return 0;
    }
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |elapsed| elapsed.as_nanos() as i64)
}

/// Records, until a branch is in the store, which segments of each parent it points into, so
/// their garbage collection keeps them.
fn pin_seed(shared: &Shared, id: &str, table: &Table) {
    let own = table.own_disk() as usize;
    let mut pins = shared
        .pending_pins
        .lock()
        .unwrap_or_else(PoisonError::into_inner);
    for (index, ancestor) in table.disks.iter().enumerate().take(own) {
        pins.entry(ancestor.clone())
            .or_default()
            .insert(id.to_string(), table.segments(index as u32));
    }
}

/// The revocation cut of disk `id` in its store, 0 when it has none.
/// The limits of disk `id` in `store`, none when it has none.
async fn read_limits(store: &dyn ObjectStore, id: &str) -> anyhow::Result<DiskLimits> {
    let bytes = match store.get(&store::limits(id)).await {
        Ok(found) => found.bytes().await?,
        Err(object_store::Error::NotFound { .. }) => return Ok(DiskLimits::default()),
        Err(error) => return Err(error.into()),
    };

    serde_json::from_slice(&bytes).context("bad limits")
}

/// What disk `id` held when it was last measured, None when it never was.
pub async fn read_usage(store: &dyn ObjectStore, id: &str) -> anyhow::Result<Option<Measured>> {
    match store.get(&store::usage(id)).await {
        Ok(found) => Ok(Some(serde_json::from_slice(&found.bytes().await?)?)),
        Err(object_store::Error::NotFound { .. }) => Ok(None),
        Err(error) => Err(error.into()),
    }
}

/// The label of disk `id` in `store`, None when it has none.
pub async fn read_label(store: &dyn ObjectStore, id: &str) -> anyhow::Result<Option<String>> {
    let bytes = match store.get(&store::label(id)).await {
        Ok(found) => found.bytes().await?,
        Err(object_store::Error::NotFound { .. }) => return Ok(None),
        Err(error) => return Err(error.into()),
    };
    let record: LabelRecord = serde_json::from_slice(&bytes).context("bad label")?;

    Ok(Some(record.label))
}

pub async fn delete_standing(store: &dyn ObjectStore, id: &str) -> anyhow::Result<()> {
    match store.delete(&store::standing(id)).await {
        Ok(()) | Err(object_store::Error::NotFound { .. }) => Ok(()),
        Err(error) => Err(error.into()),
    }
}

/// Whether disk `id` is in the trash and its fence, with the version of the record for
/// `write_standing`.
pub async fn read_standing(
    store: &dyn ObjectStore,
    id: &str,
) -> anyhow::Result<(Standing, PutMode)> {
    read_record(store, &store::standing(id)).await
}

/// Replaces the record that `read_standing` read. False when another one is there by now.
pub async fn write_standing(
    store: &dyn ObjectStore,
    id: &str,
    standing: Standing,
    mode: PutMode,
) -> anyhow::Result<bool> {
    let body = serde_json::to_vec(&standing)?;

    put_as(store, &store::standing(id), body.into(), mode).await
}

/// The access record of disk `id` in `store`, the default when it has none.
async fn read_access(store: &dyn ObjectStore, id: &str) -> anyhow::Result<Access> {
    let bytes = match store.get(&store::access(id)).await {
        Ok(found) => found.bytes().await?,
        Err(object_store::Error::NotFound { .. }) => return Ok(Access::default()),
        Err(error) => return Err(error.into()),
    };

    serde_json::from_slice(&bytes).context("bad access record")
}

/// The revocation of disk `id` in `store`, with how to replace it.
async fn read_revoked(store: &dyn ObjectStore, id: &str) -> anyhow::Result<(Revocation, PutMode)> {
    read_record(store, &store::revoked(id)).await
}

/// The JSON record at `path`, the default when there is none, with the mode for `put_as` that replaces
/// this very one.
async fn read_record<T: Default + DeserializeOwned>(
    store: &dyn ObjectStore,
    path: &object_store::path::Path,
) -> anyhow::Result<(T, PutMode)> {
    let found = match store.get(path).await {
        Ok(found) => found,
        Err(object_store::Error::NotFound { .. }) => return Ok((T::default(), PutMode::Create)),
        Err(error) => return Err(error.into()),
    };
    let version = UpdateVersion {
        e_tag: found.meta.e_tag.clone(),
        version: found.meta.version.clone(),
    };
    let record = serde_json::from_slice(&found.bytes().await?)
        .with_context(|| format!("bad record {path}"))?;

    Ok((record, PutMode::Update(version)))
}

/// What a request gets when other servers keep writing the record it wants to change.
pub fn contended() -> Refusal {
    Refusal::new(libc::EAGAIN, "another server changes this disk, try again")
}

/// The mark that this server last kept for disk `id` in its data dir, 0 for none. A disk that is not in
/// the store yet has no other.
fn read_mark(shared: &Shared, id: &str) -> anyhow::Result<Ino> {
    match std::fs::read_to_string(shared.cache.disk_dir(id).join("mark")) {
        Ok(mark) => mark.parse().context("bad mark file"),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(0),
        Err(error) => Err(error.into()),
    }
}

/// Keeps `mark` in the data dir: it is on the disk when this returns.
fn write_mark(shared: &Shared, id: &str, mark: Ino) -> anyhow::Result<()> {
    let dir = shared.cache.disk_dir(id);
    let partial = dir.join("mark.part");
    let mut file = File::create(&partial)?;
    file.write_all(mark.to_string().as_bytes())?;
    file.sync_all()?;
    std::fs::rename(&partial, dir.join("mark"))?;
    File::open(&dir)?.sync_all()?;

    Ok(())
}

fn read_seed(shared: &Shared, id: &str) -> anyhow::Result<Option<Seed>> {
    match std::fs::read(seed_path(shared, id)) {
        Ok(bytes) => {
            let seed = bincode::deserialize(&bytes).context("bad seed file")?;
            Ok(Some(seed))
        }
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(error) => Err(error.into()),
    }
}

/// Loads a disk from the store: takes its ownership, reads the newest checkpoint and replays
/// the segments after it. Those segments are fetched together and kept as read cache. Returns
/// the owner record, the garbage collection horizon and the state; None when the store has no
/// such disk.
async fn recover_from_store(
    shared: &Arc<Shared>,
    store: &Arc<dyn ObjectStore>,
    id: &str,
) -> anyhow::Result<Option<(OwnerRecord, u64, Recovered)>> {
    let store = store.as_ref();
    let (owner_path, checkpoint_prefix) = (store::owner(id), store::ckpts(id));
    let (listed, first) = tokio::join!(
        store::list(store, &checkpoint_prefix),
        store.get(&owner_path)
    );
    let mut checkpoints: Vec<u64> = listed?
        .iter()
        .filter_map(|meta| store::tail_number(&meta.location))
        .collect();
    checkpoints.sort_unstable();
    let Some(newest) = checkpoints.last().copied() else {
        return Ok(None);
    };
    let mark = block_in_place(|| read_mark(shared, id))?;
    let owner = claim(shared, store, id, None, (mark, None), first)
        .await?
        .context("owner claim without a birth cannot conflict")?;
    let (checkpoint_path, segment_prefix, snapshot_prefix) =
        (store::ckpt(id, newest), store::segs(id), store::snaps(id));
    let (checkpoint, segments, snapshots) = tokio::try_join!(
        async { store.get(&checkpoint_path).await?.bytes().await },
        store::list(store, &segment_prefix),
        store::list(store, &snapshot_prefix),
    )?;
    let dump = block_in_place(|| decode_dump(&checkpoint)).context("bad checkpoint")?;
    let listed_snapshots = snapshots.iter().filter_map(|meta| {
        let snapshot = Snapshot {
            created_ns: meta.last_modified.timestamp_nanos_opt().unwrap_or(0),
            seq: None,
            table: None,
        };
        Some((meta.location.filename()?.to_string(), snapshot))
    });
    let mut recovered = Recovered {
        head: Point {
            seq: dump.seq,
            table: dump.table,
            writers: dump.writers,
        },
        latest: owner.run,
        lifecycle: VecDeque::new(),
        snapshots: listed_snapshots.collect(),
    };

    let mut later: Vec<u64> = segments
        .iter()
        .filter_map(|meta| store::tail_number(&meta.location))
        .filter(|obj| *obj > dump.seq)
        .collect();
    later.sort_unstable();
    std::fs::create_dir_all(shared.cache.disk_dir(id).join("seg"))?;
    let mut fetched = futures_util::stream::iter(later)
        .map(|obj| async move {
            let found = store.get(&store::seg(id, obj)).await?;
            let version = UpdateVersion {
                e_tag: found.meta.e_tag.clone(),
                version: found.meta.version.clone(),
            };

            anyhow::Ok((obj, version, found.bytes().await?))
        })
        .buffered(FETCHES_AT_ONCE);
    while let Some((obj, version, mut bytes)) = fetched.try_next().await? {
        let good;
        (recovered, good) = block_in_place(|| replay(recovered, obj, &bytes))?;
        if recovered.latest.ends_at(&bytes[good..]) {
            eprintln!(
                "file-system: disk {id}: segment {obj} has {} bytes that came after a later run began, left out",
                bytes.len() - good
            );
            if good == 0 {
                continue;
            }
            // The next run would take them for its own past.
            bytes.truncate(good);
            let path = store::seg(id, obj);
            let cut = put_as(store, &path, bytes.clone(), PutMode::Update(version)).await?;
            ensure!(cut, "{}", taken_over().message);
        }
        ensure!(good == bytes.len(), "segment {obj} of disk {id} is damaged");
        block_in_place(|| std::fs::write(shared.cache.seg_path(id, obj), &bytes))?;
        shared.cache.insert(id, obj, bytes.len() as u64);
    }
    let horizon = checkpoints
        .iter()
        .rev()
        .nth(CHECKPOINTS_KEPT - 1)
        .copied()
        .unwrap_or(0);

    Ok(Some((owner, horizon, recovered)))
}

fn remove_seed(shared: &Shared, id: &str) -> std::io::Result<()> {
    std::fs::remove_file(seed_path(shared, id))?;

    File::open(shared.cache.disk_dir(id))?.sync_all()
}

/// Applies the records of segment `obj`, which must follow what was recovered so far, up to the first
/// that came after the latest run began. Returns the new state and how many bytes of the segment were good.
fn replay(mut recovered: Recovered, obj: u64, bytes: &[u8]) -> anyhow::Result<(Recovered, usize)> {
    segment::check_layout(bytes)?;
    let (records, mut good) = segment::parse(bytes);
    let mut at = 0;
    for record in records {
        let (header, head) = (record.header, &recovered.head);
        if recovered.latest.ends(&header) {
            good = at;
            break;
        }
        at = (record.data_base + record.data_len) as usize;
        ensure!(
            header.seq == head.seq + 1,
            "segment {obj} holds seq {} after seq {}",
            header.seq,
            head.seq
        );
        ensure!(
            header.run >= head.writers.run().first_ino,
            "segment {obj} is of a server that lost the disk to another one"
        );
        let place = Place {
            time_ns: header.time_ns,
            obj: obj,
            data_base: record.data_base,
        };
        let restored = match header.body {
            Body::Restore | Body::RestoreAs { .. } => Some(bincode::deserialize(
                &bytes[record.data_base as usize..][..record.data_len as usize],
            )?),
            Body::Ops(_) | Body::Snapshot { .. } | Body::DropSnapshot { .. } => None,
        };
        if header.run > head.writers.run().first_ino {
            recovered.head.begin(header.run);
        }
        let head = &recovered.head;
        let table = next_table(&head.table, &header.body, &place, restored, None)
            .map_err(|refusal| anyhow::anyhow!(refusal.message))?;
        let mut writers = std::mem::take(&mut recovered.head.writers);
        writers.note(&header);
        let before = std::mem::replace(
            &mut recovered.head,
            Point {
                seq: header.seq,
                table: table,
                writers: writers,
            },
        );
        note_lifecycle(
            header.seq,
            &before.table,
            &header.body,
            header.time_ns,
            &mut recovered.snapshots,
            &mut recovered.lifecycle,
        );
    }

    Ok((recovered, good))
}

/// Closes the active log file so the uploader can take it, without the zeros past its last
/// record. Zeros left by a failed cut only make the segment longer: a parse stops at them.
fn seal(state: &mut State) {
    let Some(active) = state.active.take_if(|active| active.len > 0) else {
        return;
    };
    if let Err(error) = active.file.set_len(active.len) {
        eprintln!(
            "file-system: could not cut the zeros off log {}: {error}",
            active.obj
        );
    }
    state.sealed.push_back(Sealed {
        obj: active.obj,
        file: active.file,
        point: state.head.clone(),
    });
}

fn seed_path(shared: &Shared, id: &str) -> PathBuf {
    shared.cache.disk_dir(id).join("seed")
}

/// Takes the seed of a disk whose id turned out to belong to another disk out of the way, so
/// the next open reads the one in the store.
fn set_seed_aside(shared: &Shared, id: &str) -> std::io::Result<()> {
    unpin(shared, id);

    std::fs::rename(
        seed_path(shared, id),
        seed_path(shared, id).with_extension("conflict"),
    )
}

/// Cuts a piece in a plain disk's bucket at every `BUCKET_RANGE_BYTES` of the file, so each
/// part lies in one block of the read cache and the parts can be fetched side by side. Other
/// pieces stay whole.
fn split_bucket_piece(piece: Piece) -> Vec<Piece> {
    if piece.extent.disk != BUCKET {
        return vec![piece];
    }
    let mut pieces = Vec::new();
    let end = piece.extent.off + piece.extent.len;
    let mut off = piece.extent.off;
    while off < end {
        let stop = end.min((off / BUCKET_RANGE_BYTES + 1) * BUCKET_RANGE_BYTES);
        pieces.push(Piece {
            at: piece.at + (off - piece.extent.off),
            extent: Extent {
                off: off,
                len: stop - off,
                ..piece.extent
            },
        });
        off = stop;
    }

    pieces
}

/// The aligned block of `BUCKET_RANGE_BYTES` that holds `extent` of the object `key` as it was at
/// `etag`, cut at `end`, and its number in the read cache.
fn bucket_block(
    key: &str,
    etag: &str,
    extent: &Extent,
    end: u64,
) -> Result<(Extent, u64), Refusal> {
    let start = extent.off / BUCKET_RANGE_BYTES * BUCKET_RANGE_BYTES;
    let block = Extent {
        off: start,
        len: (start + BUCKET_RANGE_BYTES).min(end.max(extent.off + extent.len)) - start,
        ..*extent
    };
    let named = (key, etag, block.off, block.len);
    let digest = Sha256::digest(bincode::serialize(&named).map_err(storage)?);

    Ok((
        block,
        u64::from_le_bytes(digest[..8].try_into().unwrap_or_default()),
    ))
}

/// Why a disk another server took over refuses commits.
fn exclusive_refusal() -> Refusal {
    Refusal::new(
        libc::EBUSY,
        "a mount holds this disk exclusively, or another mount writes to it: wait for it to \
         leave, or release it (POST /v1/disks/{id}/leases/release, file-system mount --force)",
    )
}

/// What a conditional edit gets while other mounts still commit what they held.
pub fn unsettled() -> Refusal {
    Refusal::new(
        libc::EAGAIN,
        "another mount is still sending what it wrote, try again",
    )
}

fn taken_over() -> Refusal {
    Refusal::new(libc::ESTALE, "another server took over this disk")
}

fn unpin(shared: &Shared, id: &str) {
    let mut pins = shared
        .pending_pins
        .lock()
        .unwrap_or_else(PoisonError::into_inner);
    pins.retain(|_, children| {
        children.remove(id);
        !children.is_empty()
    });
}

/// Writes a record at `at`: `head`, then the data parts. Small parts are joined into one write.
/// Returns the offset after the record.
/// Keeps at least `ZERO_AHEAD / 2` of zeros past a record that ends at `end` in a log zeroed up
/// to `zeroed`: writes `ZERO_AHEAD` more when less is left. Returns how far it is zeroed now.
fn zero_ahead(file: &File, end: u64, zeroed: u64) -> std::io::Result<u64> {
    if zeroed >= end + ZERO_AHEAD / 2 {
        return Ok(zeroed);
    }
    let from = zeroed.max(end);
    let to = end + ZERO_AHEAD;
    file.write_all_at(&vec![0; (to - from) as usize], from)?;

    Ok(to)
}

fn write_record(file: &File, mut at: u64, head: Vec<u8>, parts: &[&[u8]]) -> std::io::Result<u64> {
    let mut buffer = head;
    for part in parts {
        if part.len() < SMALL_WRITE {
            buffer.extend_from_slice(part);
            continue;
        }
        file.write_all_at(&buffer, at)?;
        at += buffer.len() as u64;
        buffer.clear();
        file.write_all_at(part, at)?;
        at += part.len() as u64;
    }
    file.write_all_at(&buffer, at)?;

    Ok(at + buffer.len() as u64)
}

/// Writes the seed of a new disk so that it survives a crash: the file, then its directory,
/// then the directory that lists the disk. False when the disk already has a local directory
/// with a seed.
fn write_seed(shared: &Shared, id: &str, seed: &Seed) -> anyhow::Result<bool> {
    let dir = shared.cache.disk_dir(id);
    let path = seed_path(shared, id);
    if path.exists() {
        return Ok(false);
    }
    std::fs::create_dir_all(&dir)?;
    let partial = path.with_extension("part");
    let mut file = File::create(&partial)?;
    let mut bytes = Vec::with_capacity(seed.table.inodes.len() * DUMP_BYTES_PER_INODE);
    bincode::serialize_into(&mut bytes, seed)?;
    file.write_all(&bytes)?;
    file.sync_all()?;
    std::fs::rename(&partial, &path)?;
    File::open(&dir)?.sync_all()?;
    File::open(dir.parent().context("disk directory has no parent")?)?.sync_all()?;

    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Sessions go once they are older than what is kept, S3 keys' never do.
    #[test]
    fn old_revocations_are_pruned() {
        let subs = ["old", "young", "s3-key"].map(str::to_string);
        let revoked = Revocation {
            before: 7,
            subs: subs.clone().into(),
            sub_before: subs
                .clone()
                .into_iter()
                .zip([100_000, 100_001, 100_000])
                .collect(),
            revoked_at: subs.into_iter().zip([100, 101, 100]).collect(),
        };
        let kept = revoked.pruned(166, 65);
        assert_eq!(kept.before, 7);
        assert_eq!(kept.subs, ["s3-key", "young"].map(str::to_string).into());
        assert_eq!(kept.revoked_at.len(), 2);
        assert!(kept.sub_before.keys().eq(&kept.subs));
    }

    /// The ranges of a mount that the server still knows stay, and those of the latest ones that it has
    /// forgotten, of each its latest few.
    #[test]
    fn h2_ranges_of_known_mounts_stay() {
        let mut writers = Writers::default();
        let mut next = 0;
        let mut ask = |writers: &mut Writers, client_id: &str| {
            next += 1;
            writers.note(&Header {
                body: Body::Ops(vec![LogOp::Reserve {
                    first: next * INO_POOL,
                    count: INO_POOL,
                }]),
                run: 2,
                seq: next,
                time_ns: 0,
                writer: Some(Writer {
                    client_id: client_id.to_string(),
                    id: next,
                }),
            });

            next * INO_POOL
        };
        let known = ask(&mut writers, "known");
        let gone = ask(&mut writers, "gone");
        let firsts: Vec<Ino> = (0..POOLS_KEPT)
            .map(|at| ask(&mut writers, &format!("m{at}")))
            .collect();
        writers.evict(u64::MAX, |client_id| client_id == "known");
        assert!(writers.pooled("known", known) && !writers.pooled("known", gone));
        assert!(!writers.pooled("gone", gone));
        assert!(writers.pooled("m0", firsts[0]));
        let more: Vec<Ino> = (0..RANGES_KEPT)
            .map(|_| ask(&mut writers, "known"))
            .collect();
        assert!(!writers.pooled("known", known));
        assert!(
            more.iter()
                .all(|first| writers.pooled("known", first + INO_POOL - 1))
        );
    }
}
