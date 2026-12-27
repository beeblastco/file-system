//! `file-system serve`: the file server. It owns the file tree of every disk, answers mount clients
//! over the wire protocol and operators over an HTTP admin API, and keeps the data in an
//! object store.

mod admin;
mod archive;
mod budget;
mod cache;
mod changes;
mod conn;
mod disk;
mod each;
pub(crate) mod exclude;
mod extent;
mod grep;
mod identity;
mod import;
mod lease;
mod line;
mod locks;
mod metrics;
mod orphans;
mod patch;
mod plain;
mod s3;
mod segment;
mod store;
pub(crate) mod table;

use crate::proto::{MIN_SECRET_BYTES, parse_version, unix_now_ms};
use anyhow::{Context, bail};
use budget::Budget;
use cache::SegCache;
use disk::{Disk, Shared, Standing};
use futures_util::StreamExt;
use segment::OtherVersion;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs::File;
use std::io::{BufReader, Read};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, AtomicUsize};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::Duration;
use table::Refusal;
use tokio::net::TcpListener;
use tokio::sync::OnceCell;
use tokio::task::block_in_place;
use tokio_rustls::TlsAcceptor;
use tokio_rustls::rustls::ServerConfig;
use tokio_rustls::rustls::crypto::ring;
use zeroize::Zeroizing;

const DEFAULT_CACHE_BYTES: &str = "10737418240";
const DEFAULT_CHECKPOINT_SECS: &str = "60";
/// 4 GiB: how far a plain disk's bucket may fall behind before its writers wait.
const DEFAULT_PLAIN_BACKLOG_BYTES: &str = "4294967296";
const DEFAULT_PLAIN_QUIET_SECS: &str = "15";
const DEFAULT_PLAIN_RELIST_SECS: &str = "300";
const DEFAULT_UPLOAD_DELAY_MS: &str = "200";
const DEFAULT_DISK_IDLE_SECS: &str = "600";
const DEFAULT_EVICT_AFTER_SECS: &str = "600";
const DEFAULT_IDLE_SECS: &str = "120";
/// 10 minutes: how long a request may take to list a customer's bucket.
const DEFAULT_LISTING_SECS: &str = "600";
const DEFAULT_MAX_LISTED_OBJECTS: &str = "1000000";
const DEFAULT_MAX_OPEN_DISKS: &str = "1024";
/// 1 GiB: below this much free space in the data dir no commit is taken.
const DEFAULT_MIN_FREE_BYTES: &str = "1073741824";
/// Room for one full disk and others besides.
const DEFAULT_MAX_CONNECTIONS: &str = "16384";
/// 5,000 mounts of two connections each, as Archil's clients per disk, and some to spare.
const DEFAULT_MAX_DISK_CONNECTIONS: &str = "10240";
/// File descriptors kept for the data dir, the store and the admin port on top of connections.
const SPARE_FILES: u64 = 1024;
const DEFAULT_MAX_HANDSHAKES: &str = "256";
const DEFAULT_MAX_HANDSHAKES_PER_IP: &str = "16";
const DEFAULT_TRASH_DAYS: &str = "7";
/// 24 hours, the life of a mount token Broods mints.
const DEFAULT_MAX_TOKEN_LIFE: &str = "86400";
const FLAGS: [&str; 34] = [
    "max-send-bytes",
    "max-receive-bytes",
    "max-snapshots",
    "listing-secs",
    "max-listed-objects",
    "min-client-version",
    "warn-client-version",
    "max-token-life",
    "s3-listen",
    "s3-domain",
    "sse-kms-key",
    "sts-endpoint",
    "trash-days",
    "evict-after-secs",
    "disk-idle-secs",
    "max-open-disks",
    "plain-backlog-bytes",
    "min-free-bytes",
    "idle-secs",
    "max-connections",
    "max-disk-connections",
    "max-handshakes",
    "max-handshakes-per-ip",
    "listen",
    "admin",
    "data-dir",
    "store",
    "tls-cert",
    "tls-key",
    "cache-bytes",
    "checkpoint-secs",
    "upload-delay-ms",
    "plain-quiet-secs",
    "plain-relist-secs",
];
/// How many disk labels are read from the store at once at startup.
const LABELS_AT_ONCE: usize = 16;
const MAX_ID_BYTES: usize = 64;
/// Flags without a value.
const SWITCHES: [&str; 3] = ["insecure", "allow-file-plain", "allow-private-endpoints"];
/// `statfs` type of ramfs, from linux/magic.h; libc does not name it.
#[cfg(target_os = "linux")]
const RAMFS_MAGIC: u64 = 0x8584_58f6;
const SHUTDOWN_FLUSH: Duration = Duration::from_secs(20);
const USAGE: &str = "usage: file-system serve --listen <addr> --admin <addr> --data-dir <dir> --store <s3://bucket/prefix | gs://bucket/prefix | file:///abs/path> \
[--tls-cert <pem> --tls-key <pem>] [--cache-bytes <n>] [--checkpoint-secs <n>] [--upload-delay-ms <n>] \
[--plain-quiet-secs <n>] [--plain-relist-secs <n>] [--listing-secs <n>] [--max-listed-objects <n>] [--max-connections <n>] [--max-disk-connections <n>] \
[--max-handshakes <n>] [--max-handshakes-per-ip <n>] [--max-receive-bytes <n>] [--max-send-bytes <n>] [--idle-secs <n>] [--min-free-bytes <n>] [--plain-backlog-bytes <n>] [--disk-idle-secs <n>] [--max-open-disks <n>] [--evict-after-secs <n>] [--trash-days <n>] [--max-token-life <secs>] [--max-snapshots <n>] [--min-client-version <x.y.z>] [--warn-client-version <x.y.z>] [--sse-kms-key <kms key id or arn>] [--sts-endpoint <url>] [--s3-listen <addr> [--s3-domain <name>]] [--insecure] [--allow-file-plain] [--allow-private-endpoints]
secrets come from the environment: FILE_SYSTEM_TOKEN_SECRET (and FILE_SYSTEM_TOKEN_SECRET_PREVIOUS while rotating) and FILE_SYSTEM_ADMIN_SECRET, at least 32 bytes each";

/// Everything one server process holds: its secrets and the disks it has opened. `known` is
/// the ids of all disks: those the store listed at startup and those made here since.
/// `labels` holds the label of every known disk that has one.
pub struct Server {
    admin_secret: Zeroizing<Vec<u8>>,
    /// Room for large requests while they arrive and large answers while they are sent.
    budget: Budget,
    /// Mount connections open now, Hello finished or not.
    connections: AtomicUsize,
    /// Connections that have not finished Hello, by peer address.
    handshakes: Mutex<conn::Handshakes>,
    limits: Limits,
    disks: Mutex<HashMap<String, Arc<OnceCell<Arc<Disk>>>>>,
    known: Mutex<BTreeSet<String>>,
    /// Known disks in the trash. They do not open.
    trash: Mutex<BTreeMap<String, Standing>>,
    /// How long a disk stays in the trash before it is purged.
    trash_after: Duration,
    labels: Mutex<BTreeMap<String, String>>,
    /// What the known disks that are not open held when they were last measured.
    usages: Mutex<BTreeMap<String, disk::Measured>>,
    /// Disks being closed for being idle: whoever opens one again waits for this to be true.
    closing: Mutex<HashMap<String, tokio::sync::watch::Receiver<bool>>>,
    /// The turn of each disk that a request makes, changes or deletes now, by id.
    turns: Mutex<HashMap<String, Turn>>,
    next_connection: AtomicU64,
    shared: Arc<Shared>,
    /// The current token secret, then the previous one when a rotation is under way.
    token_secrets: Vec<Zeroizing<Vec<u8>>>,
    client_versions: ClientVersions,
    /// Where signed AWS identity requests go.
    sts: identity::Sts,
}

/// Orders the requests that make, change or delete one disk: held shared by those that need it
/// to stay, alone by those that make or remove it. Store and bucket I/O under it holds up that
/// disk only.
type Turn = Arc<tokio::sync::RwLock<()>>;

/// The oldest mount client let in (`--min-client-version`) and the oldest not warned that it
/// is deprecated (`--warn-client-version`), as `[major, minor, patch]`.
#[derive(Clone, Copy, Default)]
pub struct ClientVersions {
    pub min: Option<[u64; 3]>,
    pub warn: Option<[u64; 3]>,
}

/// What one server lets clients have at once, and how long a connection may stay silent.
#[derive(Clone, Copy)]
pub struct Limits {
    pub disk_idle: Duration,
    pub idle: Duration,
    pub max_open_disks: usize,
    pub max_connections: usize,
    pub max_disk_connections: usize,
    pub max_handshakes: usize,
    pub max_handshakes_per_ip: usize,
}

struct Config {
    admin: String,
    client_versions: ClientVersions,
    limits: Limits,
    min_free: u64,
    plain_backlog: u64,
    evict_after: u64,
    trash_days: u64,
    max_token_life: u64,
    max_receive_bytes: usize,
    max_send_bytes: usize,
    listing: plain::ListingCaps,
    max_snapshots: u64,
    allow_file_plain: bool,
    allow_private_endpoints: bool,
    insecure: bool,
    cache_bytes: u64,
    checkpoint_secs: u64,
    data_dir: PathBuf,
    listen: String,
    plain_quiet_secs: u64,
    plain_relist_secs: u64,
    s3_domain: Option<String>,
    s3_listen: Option<String>,
    sse_kms_key: Option<String>,
    sts_endpoint: Option<String>,
    store: String,
    tls: Option<(PathBuf, PathBuf)>,
    upload_delay_ms: u64,
}

impl Server {
    /// The open disk `id`, opening it on first use. None when the store has no such disk or it
    /// is in the trash.
    async fn disk(&self, id: &str) -> Result<Option<Arc<Disk>>, Refusal> {
        if self.trashed(id) {
            return Ok(None);
        }
        let disk = self.open_disk(id).await?;

        // Another server may have put it in the trash: this one hears of it as it opens the disk.
        Ok(disk.filter(|_| !self.trashed(id)))
    }

    /// `disk` for a caller that has proved nothing yet: a disk this server does not know is none,
    /// and nothing is opened or asked of the store for it.
    async fn known_disk(&self, id: &str) -> Result<Option<Arc<Disk>>, Refusal> {
        match self.knows(id) {
            true => self.disk(id).await,
            false => Ok(None),
        }
    }

    /// The disk `id`, opened even when it is in the trash, for purging it. An open that finds
    /// none leaves nothing behind.
    async fn open_disk(&self, id: &str) -> Result<Option<Arc<Disk>>, Refusal> {
        let cell = self
            .disks
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .entry(id.to_string())
            .or_default()
            .clone();
        let opened = cell
            .get_or_try_init(|| async {
                let closing = self
                    .closing
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner)
                    .get(id)
                    .cloned();
                if let Some(mut closing) = closing {
                    let _ = closing.wait_for(|closed| *closed).await;
                }
                let disk = Disk::open(&self.shared, id)
                    .await
                    .map_err(Some)?
                    .ok_or(None)?;
                if disk.standing.deleted_at.is_some() {
                    lock(&self.trash).insert(id.to_string(), disk.standing);
                }

                Ok::<_, Option<anyhow::Error>>(disk)
            })
            .await;
        let opened = opened.cloned();
        if opened.is_err() {
            drop_unopened(&self.disks, id, cell);
        }
        match opened {
            Ok(disk) => {
                disk.used();
                self.learn(id);
                self.note_label(id, disk.label());
                Ok(Some(disk))
            }
            Err(None) => Ok(None),
            Err(Some(error)) => {
                let refusal = disk::storage(format!("opening disk {id}: {error:#}"));
                let other = error.downcast_ref::<OtherVersion>();

                Err(other.map_or(refusal, |other| Refusal::new(libc::EIO, &other.to_string())))
            }
        }
    }

    /// Closes open disks that are quiet: those idle for `disk_idle`, and the least recently used
    /// beyond `max_open_disks`. A disk is taken out of the map only while nothing but the map
    /// and its own tasks hold it, so no request can be using it; one that asks for it later
    /// waits for the old tasks to stop and opens it afresh.
    async fn close_idle(&self) {
        let now = std::time::Instant::now();
        let mut open: Vec<(String, Arc<Disk>)> = {
            let disks = self.disks.lock().unwrap_or_else(PoisonError::into_inner);
            disks
                .iter()
                .filter_map(|(id, cell)| Some((id.clone(), cell.get()?.clone())))
                .collect()
        };
        open.sort_by_key(|(_, disk)| disk.last_used());
        let mut over = open.len().saturating_sub(self.limits.max_open_disks);
        for (id, disk) in open {
            let idle = self.trashed(&id)
                || now.saturating_duration_since(disk.last_used()) >= self.limits.disk_idle;
            if !(idle || over > 0) || !block_in_place(|| disk.quiet()) {
                continue;
            }
            let tasks = 1 + usize::from(disk.plain.is_some());
            let (sender, closed) = tokio::sync::watch::channel(false);
            {
                let mut disks = self.disks.lock().unwrap_or_else(PoisonError::into_inner);
                let unused = disks.get(&id).is_some_and(|cell| {
                    Arc::strong_count(cell) == 1 && Arc::strong_count(&disk) == tasks + 2
                });
                if !unused {
                    continue;
                }
                // Before it goes, so that it is at no moment neither open nor measured.
                lock(&self.usages).insert(id.clone(), disk.measure());
                disks.remove(&id);
                self.closing
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner)
                    .insert(id.clone(), closed);
            }
            disk.retire().await;
            lock(&self.usages).insert(id.clone(), disk.measure());
            self.closing
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .remove(&id);
            sender.send_replace(true);
            over = over.saturating_sub(1);
            eprintln!("file-system: disk {id}: closed while idle or in the trash");
        }
    }

    /// What each known disk whose id starts with `prefix` holds: as it is now for an open one,
    /// as last measured for the others, which are not opened for it. A disk that was never
    /// measured is left out.
    fn usages(&self, prefix: &str) -> BTreeMap<String, disk::Measured> {
        let open = self.open_disks().into_iter();
        let mut found: BTreeMap<String, disk::Measured> = lock(&self.usages)
            .range(prefix.to_string()..)
            .take_while(|(id, _)| id.starts_with(prefix))
            .map(|(id, held)| (id.clone(), *held))
            .collect();
        found.extend(
            open.filter(|disk| disk.id.starts_with(prefix))
                .map(|disk| (disk.id.clone(), disk.measure())),
        );

        found
    }

    /// Pushes every open disk to the store before the process exits.
    async fn flush_all(&self) {
        let open = self.open_disks();
        let flushes = futures_util::future::join_all(open.iter().map(|disk| async move {
            let _ = disk.flush().await;
            disk.keep_usage().await;
        }));
        if tokio::time::timeout(SHUTDOWN_FLUSH, flushes).await.is_err() {
            eprintln!(
                "file-system: not every disk reached the store before shutdown; the rest stays in the data dir"
            );
        }
    }

    /// True when a disk of this id exists, in the store or only in the data dir so far.
    fn knows(&self, id: &str) -> bool {
        self.known
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .contains(id)
    }

    /// The labels of the known disks that have one, by id.
    fn labels(&self) -> BTreeMap<String, String> {
        self.labels
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .clone()
    }

    /// Notes the label of disk `id`, or that it has none.
    fn note_label(&self, id: &str, label: Option<String>) {
        let mut labels = self.labels.lock().unwrap_or_else(PoisonError::into_inner);
        match label {
            Some(label) => labels.insert(id.to_string(), label),
            None => labels.remove(id),
        };
    }

    /// The prometheus text for `/metrics`: this server and every disk open in it.
    fn metrics(&self) -> String {
        let open = self.open_disks();
        let statuses: Vec<disk::Status> = open.iter().map(|disk| disk.status()).collect();
        let samples: Vec<metrics::DiskSample> = open
            .iter()
            .zip(&statuses)
            .map(|(disk, status)| metrics::DiskSample {
                id: &disk.id,
                bytes: status.bytes,
                inodes: status.inodes as u64,
                writers: status.writers as u64,
                connections: disk.connection_count() as u64,
                counters: &disk.counters,
                upload_backlog_records: status.head_seq.saturating_sub(status.uploaded_seq),
                plain_backlog_bytes: disk.plain.as_ref().map(|plain| plain.backlog()),
                store_behind_secs: status.store_behind_secs,
            })
            .collect();
        let server = metrics::ServerSample {
            connections: self.connections.load(std::sync::atomic::Ordering::SeqCst) as u64,
            open_disks: open.len() as u64,
            receiving_bytes: (self.budget.http.taken() + self.budget.mounts.taken()) as u64,
            sending_bytes: self.budget.answers.taken() as u64,
            data_dir_free_bytes: disk::free_bytes(&self.shared.data_dir).unwrap_or(0),
        };

        metrics::render(&server, &samples)
    }

    /// Every disk open in this server now.
    fn open_disks(&self) -> Vec<Arc<Disk>> {
        lock(&self.disks)
            .values()
            .filter_map(|cell| cell.get().cloned())
            .collect()
    }

    /// Purges the disks that have been in the trash for `trash_after`. One that cannot go yet,
    /// such as one a branch reads, stays and is tried again at the next round.
    async fn purge_due(&self) {
        let after = self.trash_after.as_millis() as u64;
        let is_due = |standing: &Standing| {
            standing.deleted_at.is_some_and(|deleted_at| {
                standing.purging || unix_now_ms() >= deleted_at.saturating_add(after)
            })
        };
        let due: Vec<String> = lock(&self.trash)
            .iter()
            .filter(|(_, standing)| is_due(standing))
            .map(|(id, _)| id.clone())
            .collect();
        for id in due {
            let turn = self.turn(&id);
            let _alone = turn.write().await;
            // Asked of the store: another server may have had the disk meanwhile.
            if !self.standing(&id).await.is_ok_and(|kept| is_due(&kept)) {
                continue;
            }
            match admin::purge(self, &id, Default::default()).await {
                Ok(()) => eprintln!("file-system: disk {id}: purged from the trash"),
                Err(error) => {
                    eprintln!("file-system: disk {id}: not purged from the trash yet: {error}")
                }
            }
        }
    }

    /// Removes the last thing a purge that stopped short left of disk `id`.
    async fn drop_standing(&self, id: &str) -> Result<(), Refusal> {
        let failed = |error: anyhow::Error| disk::storage(format!("disk {id}: {error:#}"));
        let store = meta_store(&self.shared, id).map_err(failed)?;

        disk::delete_standing(store.as_ref(), id)
            .await
            .map_err(failed)
    }

    /// Whether disk `id` is in the trash, and its fence, as the store has it now.
    async fn standing(&self, id: &str) -> Result<Standing, Refusal> {
        self.stand(id, |_| None).await
    }

    /// Changes what `standing` answers, durably and in one step: `change` gets the record there is and
    /// says what takes its place, None to leave it. It is asked again when another server wrote in
    /// between. The caller holds the disk's turn alone. Returns the record in force.
    async fn stand(
        &self,
        id: &str,
        change: impl Fn(Standing) -> Option<Standing>,
    ) -> Result<Standing, Refusal> {
        let failed = |error: anyhow::Error| disk::storage(format!("disk {id}: {error:#}"));
        let store = meta_store(&self.shared, id).map_err(failed)?;
        for _ in 0..disk::RECORD_TRIES {
            let (kept, mode) = disk::read_standing(store.as_ref(), id)
                .await
                .map_err(failed)?;
            let next = change(kept).unwrap_or(kept);
            if next != kept && fault("standing-refused") {
                return Err(disk::storage("injected fault"));
            }
            if next != kept
                && !disk::write_standing(store.as_ref(), id, next, mode)
                    .await
                    .map_err(failed)?
            {
                continue;
            }
            if next != kept && fault("standing-unclear") {
                return Err(disk::storage("injected fault"));
            }
            let mut trash = lock(&self.trash);
            match next.deleted_at {
                Some(_) => trash.insert(id.to_string(), next),
                None => trash.remove(id),
            };
            return Ok(next);
        }

        Err(disk::contended())
    }

    /// The lock that orders the requests that make, change or delete disk `id`.
    fn turn(&self, id: &str) -> Turn {
        let mut turns = lock(&self.turns);
        turns.retain(|_, turn| Arc::strong_count(turn) > 1);

        turns.entry(id.to_string()).or_default().clone()
    }

    /// The disks in the trash.
    fn trash(&self) -> BTreeMap<String, Standing> {
        lock(&self.trash).clone()
    }

    /// The record of disk `id` when it is in the trash.
    fn trash_of(&self, id: &str) -> Option<Standing> {
        lock(&self.trash).get(id).copied()
    }

    fn trashed(&self, id: &str) -> bool {
        lock(&self.trash).contains_key(id)
    }

    /// Every disk id this server knows, sorted.
    fn known_ids(&self) -> Vec<String> {
        self.known
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .iter()
            .cloned()
            .collect()
    }

    /// Adds a disk this server just made to the known ids.
    fn learn(&self, id: &str) {
        self.known
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .insert(id.to_string());
    }

    /// Drops a deleted disk from the open set, the known ids, the trash and the labels.
    fn forget(&self, id: &str) {
        self.note_label(id, None);
        lock(&self.trash).remove(id);
        lock(&self.usages).remove(id);
        self.known
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .remove(id);
        self.disks
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .remove(id);
    }
}

/// Takes the entry of `id`, which `cell` is, out of `disks` when nothing was opened into it and
/// nobody else waits for it.
fn drop_unopened<T>(
    disks: &Mutex<HashMap<String, Arc<OnceCell<T>>>>,
    id: &str,
    cell: Arc<OnceCell<T>>,
) {
    let mut disks = lock(disks);
    let ours = disks.get(id).is_some_and(|entry| Arc::ptr_eq(entry, &cell));
    if ours && cell.get().is_none() && Arc::strong_count(&cell) == 2 {
        disks.remove(id);
    }
}

/// Test hook: true the first time the server reaches `point` while `FILE_SYSTEM_FAULT` names it, so
/// a test can fail or stop the server at that step. Only built with the `faults` feature.
#[cfg(feature = "faults")]
pub fn fault(point: &str) -> bool {
    use std::sync::atomic::{AtomicBool, Ordering};
    static FIRED: AtomicBool = AtomicBool::new(false);

    standing_fault(point) && !FIRED.swap(true, Ordering::SeqCst)
}

/// Without the `faults` feature no test hook fires, whatever the environment says.
#[cfg(not(feature = "faults"))]
pub fn fault(_point: &str) -> bool {
    false
}

/// `fault` for a step that fails every time.
#[cfg(feature = "faults")]
pub fn standing_fault(point: &str) -> bool {
    use std::sync::OnceLock;
    static NAMED: OnceLock<Option<String>> = OnceLock::new();
    let named = NAMED.get_or_init(|| std::env::var("FILE_SYSTEM_FAULT").ok());

    named.as_deref() == Some(point)
}

#[cfg(not(feature = "faults"))]
pub fn standing_fault(_point: &str) -> bool {
    false
}

/// Has glibc give every buffer of 1 MiB or more back when it is freed. By itself it keeps up to
/// 64 MiB of them for each of its arenas, which the memory budgets do not see.
fn return_large_buffers() {
    // SAFETY: mallopt only sets an option of the allocator.
    #[cfg(target_env = "gnu")]
    unsafe {
        libc::mallopt(libc::M_MMAP_THRESHOLD, 1 << 20)
    };
}

/// Runs the file server. `args` are the command line arguments after `serve`.
pub fn main(args: &[String]) -> anyhow::Result<()> {
    let config = parse_args(args)?;
    let mut token_secrets = vec![secret("FILE_SYSTEM_TOKEN_SECRET")?];
    if std::env::var_os("FILE_SYSTEM_TOKEN_SECRET_PREVIOUS").is_some() {
        token_secrets.push(secret("FILE_SYSTEM_TOKEN_SECRET_PREVIOUS")?);
    }
    let admin_secret = secret("FILE_SYSTEM_ADMIN_SECRET")?;
    return_large_buffers();
    raise_open_files(config.limits.max_connections as u64 + SPARE_FILES);

    tokio::runtime::Builder::new_multi_thread()
        .enable_all()
        .build()?
        .block_on(run(config, token_secrets, admin_secret))
}

/// Raises the soft limit of open files to `wanted`, or as far as the hard limit allows, and
/// warns when that is not enough for every connection the server takes.
fn raise_open_files(wanted: u64) {
    let mut limit = libc::rlimit {
        rlim_cur: 0,
        rlim_max: 0,
    };
    if unsafe { libc::getrlimit(libc::RLIMIT_NOFILE, &mut limit) } != 0 {
        return;
    }
    if limit.rlim_cur < wanted {
        limit.rlim_cur = wanted.min(limit.rlim_max);
        unsafe { libc::setrlimit(libc::RLIMIT_NOFILE, &limit) };
    }
    if limit.rlim_cur < wanted {
        eprintln!(
            "file-system: warning: at most {} open files: lower --max-connections or raise the hard limit (nofile)",
            limit.rlim_cur
        );
    }
}

/// True when `path` is on tmpfs or ramfs, whose contents a restart loses.
#[cfg(target_os = "linux")]
fn in_memory(path: &Path) -> bool {
    use std::os::unix::ffi::OsStrExt;
    let Ok(name) = std::ffi::CString::new(path.as_os_str().as_bytes()) else {
        return false;
    };
    let mut stat: libc::statfs = unsafe { std::mem::zeroed() };
    if unsafe { libc::statfs(name.as_ptr(), &mut stat) } != 0 {
        return false;
    }

    [libc::TMPFS_MAGIC as u64, RAMFS_MAGIC].contains(&(stat.f_type as u64))
}

#[cfg(not(target_os = "linux"))]
fn in_memory(_path: &Path) -> bool {
    false
}

/// Disk ids are `[a-z0-9-]{1,64}`, so they are safe in object keys and local paths.
fn is_disk_id(id: &str) -> bool {
    !id.is_empty()
        && id.len() <= MAX_ID_BYTES
        && id
            .bytes()
            .all(|byte| byte.is_ascii_lowercase() || byte.is_ascii_digit() || byte == b'-')
}

fn parse_args(args: &[String]) -> anyhow::Result<Config> {
    let mut values: HashMap<&str, &str> = HashMap::new();
    let mut switches: BTreeSet<&str> = BTreeSet::new();
    let mut rest = args.iter();
    while let Some(flag) = rest.next() {
        if let Some(name) = flag
            .strip_prefix("--")
            .filter(|name| SWITCHES.contains(name))
        {
            switches.insert(name);
            continue;
        }
        let name = flag
            .strip_prefix("--")
            .filter(|name| FLAGS.contains(name))
            .with_context(|| format!("unknown option {flag}\n{USAGE}"))?;
        let value = rest
            .next()
            .with_context(|| format!("{flag} needs a value\n{USAGE}"))?;
        values.insert(name, value);
    }
    let required = |name: &str| {
        values
            .get(name)
            .copied()
            .with_context(|| format!("--{name} is required\n{USAGE}"))
    };
    let tls = match (values.get("tls-cert"), values.get("tls-key")) {
        (Some(cert), Some(key)) => Some((PathBuf::from(cert), PathBuf::from(key))),
        (None, None) => None,
        _ => bail!("--tls-cert and --tls-key go together"),
    };

    let number = |name: &str, default: &'static str| {
        values
            .get(name)
            .copied()
            .unwrap_or(default)
            .parse::<u64>()
            .with_context(|| format!("--{name} is not a number"))
    };
    let limits = Limits {
        disk_idle: Duration::from_secs(number("disk-idle-secs", DEFAULT_DISK_IDLE_SECS)?.max(1)),
        idle: Duration::from_secs(number("idle-secs", DEFAULT_IDLE_SECS)?.max(1)),
        max_open_disks: number("max-open-disks", DEFAULT_MAX_OPEN_DISKS)? as usize,
        max_connections: number("max-connections", DEFAULT_MAX_CONNECTIONS)? as usize,
        max_disk_connections: number("max-disk-connections", DEFAULT_MAX_DISK_CONNECTIONS)?
            as usize,
        max_handshakes: number("max-handshakes", DEFAULT_MAX_HANDSHAKES)? as usize,
        max_handshakes_per_ip: number("max-handshakes-per-ip", DEFAULT_MAX_HANDSHAKES_PER_IP)?
            as usize,
    };

    let available = budget::available(Path::new("/")).unwrap_or(0);
    let memory = |name: &str, part: usize, least: usize| {
        let bytes = match values.get(name) {
            Some(_) => number(name, "0")? as usize,
            None => (available / part).max(least),
        };
        if bytes < least {
            bail!("--{name} is at least {least}");
        }

        Ok(bytes)
    };

    let version = |name: &str| match values.get(name) {
        Some(text) => parse_version(text)
            .map(Some)
            .with_context(|| format!("--{name} is not major.minor.patch")),
        None => Ok(None),
    };
    let client_versions = ClientVersions {
        min: version("min-client-version")?,
        warn: version("warn-client-version")?,
    };

    Ok(Config {
        admin: required("admin")?.to_string(),
        client_versions: client_versions,
        limits: limits,
        min_free: number("min-free-bytes", DEFAULT_MIN_FREE_BYTES)?,
        plain_backlog: number("plain-backlog-bytes", DEFAULT_PLAIN_BACKLOG_BYTES)?,
        evict_after: number("evict-after-secs", DEFAULT_EVICT_AFTER_SECS)?,
        trash_days: number("trash-days", DEFAULT_TRASH_DAYS)?,
        max_token_life: number("max-token-life", DEFAULT_MAX_TOKEN_LIFE)?,
        max_receive_bytes: memory("max-receive-bytes", 4, budget::LEAST_RECEIVE_BYTES)?,
        max_send_bytes: memory("max-send-bytes", 8, budget::LEAST_SEND_BYTES)?,
        max_snapshots: number("max-snapshots", "0")?,
        listing: plain::ListingCaps {
            objects: number("max-listed-objects", DEFAULT_MAX_LISTED_OBJECTS)? as usize,
            time: Duration::from_secs(number("listing-secs", DEFAULT_LISTING_SECS)?.max(1)),
        },
        allow_file_plain: switches.contains("allow-file-plain"),
        allow_private_endpoints: switches.contains("allow-private-endpoints"),
        insecure: switches.contains("insecure"),
        cache_bytes: values
            .get("cache-bytes")
            .unwrap_or(&DEFAULT_CACHE_BYTES)
            .parse()
            .context("--cache-bytes is not a number")?,
        checkpoint_secs: values
            .get("checkpoint-secs")
            .unwrap_or(&DEFAULT_CHECKPOINT_SECS)
            .parse()
            .context("--checkpoint-secs is not a number")?,
        data_dir: PathBuf::from(required("data-dir")?),
        listen: required("listen")?.to_string(),
        plain_quiet_secs: values
            .get("plain-quiet-secs")
            .unwrap_or(&DEFAULT_PLAIN_QUIET_SECS)
            .parse()
            .context("--plain-quiet-secs is not a number")?,
        plain_relist_secs: values
            .get("plain-relist-secs")
            .unwrap_or(&DEFAULT_PLAIN_RELIST_SECS)
            .parse()
            .context("--plain-relist-secs is not a number")?,
        s3_domain: values.get("s3-domain").map(|domain| domain.to_string()),
        s3_listen: values.get("s3-listen").map(|address| address.to_string()),
        sse_kms_key: values.get("sse-kms-key").map(|key| key.to_string()),
        sts_endpoint: values.get("sts-endpoint").map(|url| url.to_string()),
        store: required("store")?.to_string(),
        tls: tls,
        upload_delay_ms: values
            .get("upload-delay-ms")
            .unwrap_or(&DEFAULT_UPLOAD_DELAY_MS)
            .parse()
            .context("--upload-delay-ms is not a number")?,
    })
}

/// 128 random bits as hex: the id of this process, and the origin of each disk it creates.
fn random_id() -> anyhow::Result<String> {
    let mut bytes = [0u8; 16];
    File::open("/dev/urandom")?.read_exact(&mut bytes)?;

    Ok(bytes.iter().map(|byte| format!("{byte:02x}")).collect())
}

async fn run(
    config: Config,
    token_secrets: Vec<Zeroizing<Vec<u8>>>,
    admin_secret: Zeroizing<Vec<u8>>,
) -> anyhow::Result<()> {
    let tls = config
        .tls
        .as_ref()
        .map(|(cert, key)| tls_acceptor(cert, key))
        .transpose()?;
    std::fs::create_dir_all(&config.data_dir)?;
    for warning in storage_warnings(&config.store, &config.data_dir) {
        eprintln!("file-system: warning: {warning}");
    }
    let (store, local_store) = store::open(&config.store, config.sse_kms_key.as_deref())?;
    let shared = Arc::new(Shared {
        cache: SegCache::open(&config.data_dir, config.cache_bytes)?,
        checkpoint_every: Duration::from_secs(config.checkpoint_secs.max(1)),
        instance: random_id()?,
        local_store: local_store,
        pending_pins: Mutex::new(HashMap::new()),
        plain_quiet: Duration::from_secs(config.plain_quiet_secs),
        plain_relist: Duration::from_secs(config.plain_relist_secs.max(1)),
        plain_backlog_cap: config.plain_backlog,
        plain_reach: plain::Reach {
            file: config.allow_file_plain,
            private: config.allow_private_endpoints,
        },
        evict_after: Duration::from_secs(config.evict_after),
        max_token_life: config.max_token_life,
        listing: config.listing,
        max_snapshots: config.max_snapshots,
        store: store,
        upload_delay: Duration::from_millis(config.upload_delay_ms),
        data_dir: config.data_dir.clone(),
        min_free: config.min_free,
        free: Mutex::new(None),
        imports: Mutex::new(HashMap::new()),
    });
    let listed = shared
        .store
        .list_with_delimiter(Some(&store::disks()))
        .await
        .context("cannot list the disks in --store")?;
    let (local_only, unfinished) = disk::local_work(&shared)?;
    let stored = listed
        .common_prefixes
        .iter()
        .filter_map(|prefix| prefix.filename().map(str::to_string));
    let server = Arc::new(Server {
        admin_secret: admin_secret,
        budget: Budget::new(config.max_receive_bytes, config.max_send_bytes),
        connections: AtomicUsize::new(0),
        handshakes: Mutex::new(conn::Handshakes::default()),
        limits: config.limits,
        disks: Mutex::new(HashMap::new()),
        known: Mutex::new(stored.chain(local_only).collect()),
        trash: Mutex::new(BTreeMap::new()),
        trash_after: Duration::from_secs(config.trash_days.saturating_mul(86_400)),
        labels: Mutex::new(BTreeMap::new()),
        usages: Mutex::new(BTreeMap::new()),
        closing: Mutex::new(HashMap::new()),
        turns: Mutex::new(HashMap::new()),
        next_connection: AtomicU64::new(1),
        shared: shared,
        token_secrets: token_secrets,
        client_versions: config.client_versions,
        sts: identity::Sts {
            endpoint: config.sts_endpoint.clone(),
        },
    });
    let records = futures_util::stream::iter(server.known_ids())
        .map(|id| {
            let shared = server.shared.clone();
            async move {
                let store = meta_store(&shared, &id).ok()?;
                let label = disk::read_label(store.as_ref(), &id).await.ok()?;
                let (standing, _) = disk::read_standing(store.as_ref(), &id).await.ok()?;
                let usage = disk::read_usage(store.as_ref(), &id).await.ok().flatten();

                Some((id, label, standing, usage))
            }
        })
        .buffer_unordered(LABELS_AT_ONCE)
        .collect::<Vec<_>>()
        .await;
    for (id, label, standing, usage) in records.into_iter().flatten() {
        server.note_label(&id, label);
        if let Some(usage) = usage {
            lock(&server.usages).insert(id.clone(), usage);
        }
        if standing.deleted_at.is_some() {
            lock(&server.trash).insert(id, standing);
        }
    }
    let closer = server.clone();
    tokio::spawn(async move {
        let every = (closer.limits.disk_idle / 4)
            .clamp(Duration::from_millis(200), Duration::from_secs(30));
        loop {
            tokio::time::sleep(every).await;
            closer.close_idle().await;
        }
    });
    let purger = server.clone();
    tokio::spawn(async move {
        let every =
            (purger.trash_after / 4).clamp(Duration::from_secs(1), Duration::from_secs(3600));
        loop {
            tokio::time::sleep(every).await;
            purger.purge_due().await;
        }
    });
    for id in unfinished {
        let server = server.clone();
        tokio::spawn(async move { server.disk(&id).await });
    }
    let mounts = TcpListener::bind(&config.listen)
        .await
        .with_context(|| format!("cannot listen on {}", config.listen))?;
    let admin = TcpListener::bind(&config.admin)
        .await
        .with_context(|| format!("cannot listen on {}", config.admin))?;
    let plaintext = [mounts.local_addr()?, admin.local_addr()?]
        .into_iter()
        .filter(|address| tls.is_none() && !address.ip().is_loopback())
        .collect::<Vec<_>>();
    if let Some(address) = plaintext.first().filter(|_| !config.insecure) {
        bail!(
            "{address} is reachable from other hosts and would carry tokens, the admin secret and file data in the clear: give --tls-cert and --tls-key, or --insecure"
        );
    }
    let s3 = s3::bind(config.s3_listen.as_deref(), tls.is_some(), config.insecure).await?;
    println!(
        "file-system: serving mounts on {} and the admin API on {}, version {}",
        mounts.local_addr()?,
        admin.local_addr()?,
        crate::proto::build()
    );

    tokio::select! {
        result = conn::serve(server.clone(), mounts, tls.clone()) => result,
        result = s3::serve(server.clone(), s3, config.s3_domain.clone(), tls.clone()) => result,
        result = admin::serve(server.clone(), admin, tls) => result,
        _ = shutdown_signal() => {
            server.flush_all().await;
            Ok(())
        }
    }
}

/// Reads a secret from the environment and refuses weak ones.
fn secret(name: &str) -> anyhow::Result<Zeroizing<Vec<u8>>> {
    let value = Zeroizing::new(
        std::env::var(name)
            .ok()
            .with_context(|| format!("{name} is not set"))?
            .into_bytes(),
    );
    if value.len() < MIN_SECRET_BYTES {
        bail!("{name} is shorter than {MIN_SECRET_BYTES} bytes");
    }

    Ok(value)
}

async fn shutdown_signal() {
    let mut terminate =
        match tokio::signal::unix::signal(tokio::signal::unix::SignalKind::terminate()) {
            Ok(terminate) => terminate,
            Err(_) => return std::future::pending().await,
        };
    tokio::select! {
        _ = terminate.recv() => {}
        _ = tokio::signal::ctrl_c() => {}
    }
}

/// What makes this setup unsafe to run for real. A `file://` store has no conditional put, so
/// it cannot keep a second server off its disks; a data dir in memory loses acknowledged
/// commits that have not reached the store when the server restarts.
fn storage_warnings(store: &str, data_dir: &Path) -> Vec<&'static str> {
    let mut warnings = Vec::new();
    if store.starts_with("file://") {
        warnings.push(
            "--store is file://, which cannot fence a second server: run exactly one server on it",
        );
    }
    if in_memory(data_dir) {
        warnings.push(
            "--data-dir is in memory (tmpfs): commits are acknowledged from it before they reach the store, so a restart loses them; put it on a persistent volume",
        );
    }

    warnings
}

/// Uses the ring provider on purpose: it builds without a C toolchain.
#[allow(deprecated)]
fn tls_acceptor(cert: &Path, key: &Path) -> anyhow::Result<TlsAcceptor> {
    let certs = rustls_pemfile::certs(&mut BufReader::new(
        File::open(cert).context("cannot open --tls-cert")?,
    ))
    .collect::<Result<Vec<_>, _>>()?;
    let key = rustls_pemfile::private_key(&mut BufReader::new(
        File::open(key).context("cannot open --tls-key")?,
    ))?
    .context("--tls-key holds no private key")?;
    let config = ServerConfig::builder_with_provider(Arc::new(ring::default_provider()))
        .with_safe_default_protocol_versions()?
        .with_no_client_auth()
        .with_single_cert(certs, key)?;

    Ok(TlsAcceptor::from(Arc::new(config)))
}

fn lock<T>(mutex: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

/// The store that holds disk `id`'s label, limits and trash record: the server's, or a plain
/// disk's own.
fn meta_store(shared: &Shared, id: &str) -> anyhow::Result<Arc<dyn object_store::ObjectStore>> {
    match plain::is_plain(shared, id) {
        true => Ok(plain::local_store(shared, id)?.0),
        false => Ok(shared.store.clone()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// An id that names no disk leaves no entry once nobody waits for it; an open disk stays.
    #[test]
    fn an_open_that_finds_nothing_leaves_no_entry() {
        let disks: Mutex<HashMap<String, Arc<OnceCell<u8>>>> = Mutex::default();
        let enter = || lock(&disks).entry("d".to_string()).or_default().clone();
        let (first, second) = (enter(), enter());
        drop_unopened(&disks, "d", first);
        assert_eq!(lock(&disks).len(), 1, "another opener still waits");
        drop_unopened(&disks, "d", second);
        assert!(lock(&disks).is_empty());

        let open = enter();
        open.set(1).unwrap();
        drop_unopened(&disks, "d", open);
        assert_eq!(lock(&disks).len(), 1);
    }
}
