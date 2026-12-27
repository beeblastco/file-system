//! Plain disks: workspaces whose files live in the customer's own bucket as ordinary objects,
//! one per file at `prefix/path`, and that have no snapshots or branches.
//!
//! The server keeps the tree and the log of a plain disk on the data dir as for any disk, and
//! answers fsync from there. The mirror in `run` then brings the bucket up to date: a file goes
//! up as a whole object once it has been quiet for a while or a mount left, deletes become
//! object deletes and renames become copies plus deletes. A listing, at start and then every
//! relist interval, brings objects that other tools changed back in as commits of the writer
//! `bucket`. In the bucket an empty directory is an empty `dir/` object, a symlink is an object
//! holding its target with the metadata `file-system-symlink: 1`, hard links are copies, and mode
//! and owner are not kept.
//!
//! The bucket is `s3://` (AWS or any S3-compatible store, GCS by HMAC keys at its S3 endpoint),
//! `gs://` (GCS with a service account key) or `az://account/container` (Azure Blob). Only `s3://`
//! keeps empty directories as `dir/` objects. An anonymous bucket is read with no credentials and
//! never written: every change to its disk is refused with EROFS.
//!
//! An object that a removed file still reads, because a mount holds that file, is not deleted
//! until the mount lets go; before another file overwrites it, its bytes are copied to the data
//! dir. Each round records durably which keys it is about to upload and the content tag of each,
//! so after a crash between an upload and its bookkeeping the next listing does not take the
//! server's own upload for a newer edit than the ones made since.

use super::admin::leaves;
use super::disk::{self, Change, Disk, FileView, Shared};
use super::exclude::{Placed, Prefixes, is_pattern};
use super::extent::{BUCKET, Extent, ExtentMap};
use super::lease::LeaseTable;
use super::line::{self, LINE, Line, Steady};
use super::store;
use super::table::{self, Body, LogOp, Owner, Place, PlainOp, Refusal, Source, Stored, Table};
use crate::proto::{Ino, Kind, Op, ROOT_INO, unix_now};
use anyhow::{Context, bail};
use axum::http::{HeaderName, HeaderValue, Method, StatusCode, header};
use bytes::Bytes;
use futures_util::{StreamExt, TryStreamExt};
use object_store::aws::{AmazonS3Builder, AwsAuthorizer, AwsCredential};
use object_store::azure::{
    AzureAccessKey, AzureAuthorizer, AzureCredential, MicrosoftAzureBuilder,
};
use object_store::client::{
    ClientOptions, HttpClient, HttpConnector, HttpError, HttpErrorKind, HttpRequest,
    HttpRequestBody, HttpResponse, HttpService,
};
use object_store::gcp::{GcpCredential, GoogleCloudStorageBuilder};
use object_store::path::Path;
use object_store::prefix::PrefixStore;
use object_store::{
    Attribute, AttributeValue, Attributes, GetOptions, GetRange, ObjectMeta, ObjectStore,
    ObjectStoreExt, PutMode, PutMultipartOptions, PutOptions, StaticCredentialProvider,
    UpdateVersion, WriteMultipart,
};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::error::Error;
use std::fs::File;
use std::io::Write;
use std::net::{IpAddr, SocketAddr};
use std::os::unix::fs::FileExt;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};
use tokio::sync::Notify;
use tokio::task::block_in_place;
use zeroize::{Zeroize, Zeroizing};

/// The writer a listing commits as: what it brings in reflects the bucket, so no quota stops it.
pub const BUCKET_WRITER: &str = "bucket:";
const CONFIG_FILE: &str = "plain.json";
/// The region an `s3://` bucket is signed for when none is given and it names none itself.
const DEFAULT_REGION: &str = "us-east-1";
/// Where a `gs://` bucket is without an endpoint.
const GCS_BASE_URL: &str = "https://storage.googleapis.com";
/// How long the `crash-in-upload`, `pause-upload` and `pause-localize` test hooks hold an
/// upload before its PUT, or a local copy before its first commit, to let a test act.
const FAULT_PAUSE: Duration = Duration::from_secs(6);
/// Changes found by one listing are committed this many objects at a time.
const IMPORT_BATCH: usize = 2_000;
const MAX_BACKOFF: Duration = Duration::from_secs(30);
/// A file that keeps changing still goes to the bucket this long after it first changed.
const MAX_DIRTY: Duration = Duration::from_secs(600);
/// S3 copies one object in one request up to this size.
const MAX_COPY_BYTES: u64 = 5 << 30;
const MAX_KEY_BYTES: usize = 1024;
/// Entries of each not-mirrored list a status shows; the counts are whole.
const MAX_LISTED: usize = 1_000;
/// S3's cap on the parts of one upload, and on a part's size.
const MAX_PARTS: u64 = 10_000;
const MAX_PART_BYTES: u64 = 5 << 30;
const MIN_BACKOFF: Duration = Duration::from_millis(500);
const MIRRORS_AT_ONCE: usize = 16;
/// What S3 says of an object that was put without a content type.
const NO_TYPE: &str = "binary/octet-stream";
/// The smallest part of a multipart upload; larger files get larger parts, see `part_bytes`.
const PART_BYTES: usize = 16 << 20;
const PROBES_AT_ONCE: usize = 32;
const MAX_EXCLUDE_PATTERNS: usize = 16;
/// Why a disk whose bucket has no credentials takes no change.
pub const KEYLESS: &str = "the bucket was given without credentials: the disk is read-only";
/// After a change the mirror waits this long, so that a burst of commits makes one round.
const SETTLE: Duration = Duration::from_secs(1);
const SINGLE_PUT_BYTES: u64 = 64 << 20;
const SYMLINK_METADATA: &str = "file-system-symlink";
/// Bytes of parts one upload holds in memory at most, unless one part is larger.
const UPLOAD_BUFFER_BYTES: u64 = 64 << 20;

/// Where a plain disk's bucket is: `store` is `s3://bucket/prefix`, `gs://bucket/prefix`,
/// `az://account/container/prefix`, or `file:///abs/path` for tests. Kept in the disk's data
/// dir; credentials never are. `exclude` holds key prefixes below `store`, each ending in `/`,
/// that belong to someone else: the disk neither sees nor writes keys there. `exclude_patterns`
/// says the same by name, for prefixes that are not known yet (`exclude.rs`). `anonymous` reads
/// a public bucket with no credentials and refuses every change. `bucket_region` is the region
/// an `s3://` bucket answered at create when `region` was left out. `unlisted` until the first listing
/// is all in the tree; whatever a request says of it counts for nothing.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub struct Config {
    pub store: String,
    pub region: Option<String>,
    pub endpoint: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub exclude: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub exclude_patterns: Vec<String>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub anonymous: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub bucket_region: Option<String>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub unlisted: bool,
}

impl Config {
    /// What the disk keeps out of.
    fn prefixes(&self) -> Prefixes {
        Prefixes::new(&self.exclude, &self.exclude_patterns)
    }
}

/// Keys for a plain disk's bucket as Broods sends them. `s3://` takes an access key, as a rule
/// short-lived role credentials; `gs://` a service account key (JSON); `az://` an account key,
/// or an app's `tenant_id`, `client_id` and `client_secret`. `expires_at` is in Unix seconds.
/// They live in memory only, are never logged, and are wiped when dropped.
#[derive(Clone, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Credentials {
    #[serde(default)]
    pub access_key_id: String,
    #[serde(default)]
    pub secret_access_key: String,
    pub session_token: Option<String>,
    pub expires_at: Option<u64>,
    pub service_account_key: Option<String>,
    pub account_key: Option<String>,
    pub tenant_id: Option<String>,
    pub client_id: Option<String>,
    pub client_secret: Option<String>,
}

/// The bucket side of one plain disk. The mirror task in `run` does the bucket work; everyone
/// else reads through `read` and kicks the mirror.
pub struct Plain {
    caps: ListingCaps,
    reach: Reach,
    /// Bytes of files the tree holds that the bucket does not have yet: recounted by each
    /// round, raised by each commit in between. Writes stop at `backlog_cap`.
    backlog: AtomicU64,
    backlog_cap: u64,
    config: Mutex<Config>,
    /// `config.exclude` as a trie, replaced with it.
    prefixes: Mutex<Arc<Prefixes>>,
    /// Held while the exclude list is changed, so changes never interleave.
    exclude_lock: tokio::sync::Mutex<Option<Instant>>,
    config_path: PathBuf,
    bucket: Mutex<Option<Bucket>>,
    gate: tokio::sync::Mutex<()>,
    hurry: AtomicBool,
    kick: Notify,
    /// How the changes of the bucket are doing.
    pub(super) line: Arc<Line>,
    listed_at: Mutex<Option<Instant>>,
    quiet: Duration,
    relist: AtomicBool,
    relist_every: Duration,
    /// An anonymous bucket: the mirror only lists, and every change is refused.
    read_only: bool,
    skipped: Mutex<HashSet<String>>,
    /// Set while the files of the disk are purged: nothing passes the gate (`enter`).
    stopped: AtomicBool,
    /// Keys the latest listing found that the tree cannot take, with why.
    not_imported: Mutex<BTreeMap<String, String>>,
    /// The directories with keys that only a pattern hid from the latest listing.
    hidden: Mutex<Hidden>,
    /// The source of a managed disk's import (`import.rs`), not a plain disk's own bucket.
    import: bool,
    /// As in the config.
    unlisted: AtomicBool,
    /// Why the latest try of the first listing failed.
    first_error: Mutex<Option<String>>,
}

/// What one listing of a customer's bucket may take: `objects` the disk does not know yet, and
/// for a listing a request waits for, `time`.
#[derive(Clone, Copy, Debug)]
pub struct ListingCaps {
    pub objects: usize,
    pub time: Duration,
}

/// A bucket config that names no bucket there could be; nothing was sent.
#[derive(Debug)]
pub struct BadConfig(String);

impl std::fmt::Display for BadConfig {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl Error for BadConfig {}

/// Why nothing was written to a key: its object is not the one the latest listing or upload saw.
#[derive(Debug)]
struct Moved(String);

impl std::fmt::Display for Moved {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} changed in the bucket since it was listed", self.0)
    }
}

impl Error for Moved {}

tokio::task_local! {
    /// The condition for the request that this task is about to send, where object_store takes none.
    /// `Conditional` puts it on.
    static CONDITION: (HeaderName, HeaderValue);
}

/// How a bucket takes a PUT on a condition: `Etag` on the etag a listing gave (S3, R2), `Head` on
/// what a HEAD just before answers (GCS has generations, Azure quotes etags), `No` when that is not
/// known: the condition goes along, and that HEAD is the only check to count on.
#[derive(Clone, Copy, Debug)]
enum Conditions {
    Etag,
    Head,
    No,
}

/// Which writes the bucket's own store refuses when another tool changed the object meanwhile. For the
/// others the server looks just before, and what comes between that look and the write is lost.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Serialize)]
pub struct StoreChecks {
    pub put: bool,
    /// The last request of an upload in parts.
    pub large_put: bool,
    pub copy: bool,
    pub delete: bool,
}

/// Whose names the conditions of a write go by.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Dialect {
    /// S3, Azure and whatever else follows HTTP.
    Http,
    /// As `Http`, with headers of its own for the object that a copy replaces.
    R2,
    /// Generations in place of etags.
    Gcs,
    /// None is sent: to a `file://` bucket, and to GCS by its S3 names, which are not its conditions'.
    Bare,
}

/// A listing that was given up because it went over `ListingCaps`.
#[derive(Debug)]
pub enum OverCap {
    Objects(usize),
    Time(Duration),
}

impl std::fmt::Display for OverCap {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            OverCap::Objects(max) => write!(
                f,
                "the bucket prefix holds more than {max} new objects, the most this server takes in (--max-listed-objects)"
            ),
            OverCap::Time(time) => write!(
                f,
                "the bucket was not listed within {} s (--listing-secs)",
                time.as_secs()
            ),
        }
    }
}

impl std::error::Error for OverCap {}

/// What a bucket held when an import listed it: the arrivals to commit, and the keys left out
/// with why.
pub struct ImportListing {
    arrivals: Vec<Arrival>,
    not_imported: BTreeMap<String, String>,
}

/// Which buckets this server lets a plain disk use beyond public endpoints: `file` for
/// `file://` stores, `private` for endpoints on loopback, private or link-local addresses.
#[derive(Clone, Copy, Debug, Default)]
pub struct Reach {
    pub file: bool,
    pub private: bool,
}

/// Directories a pattern hides, each ending in `/`: the first `MAX_LISTED` and how many there are.
#[derive(Clone, Debug, Default, Deserialize, Serialize)]
pub struct Hidden {
    pub hidden: Vec<String>,
    pub hidden_count: usize,
}

/// What a disk's status says about its bucket. `credentials` is `valid`, `expired`, `missing` or,
/// when the bucket answered 401 or 403 to its latest request, `rejected`; `pending` counts the objects that are behind the tree. `not_mirrored` are names
/// on the disk that cannot be object keys, which stay on the disk only; `not_imported` are keys
/// of the bucket the tree cannot take, which stay in the bucket only. Each lists at most
/// `MAX_LISTED`, its count is whole.
#[derive(Serialize)]
pub struct Status {
    pub store: String,
    pub region: Option<String>,
    pub endpoint: Option<String>,
    pub exclude: Vec<String>,
    pub exclude_patterns: Vec<String>,
    pub anonymous: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub bucket_region: Option<String>,
    pub credentials: &'static str,
    pub store_checks: StoreChecks,
    pub pending: usize,
    pub not_mirrored: Vec<Skipped>,
    pub not_mirrored_count: usize,
    pub not_imported: Vec<Skipped>,
    pub not_imported_count: usize,
    #[serde(flatten)]
    pub hidden: Hidden,
}

/// A key that cannot go between the tree and the bucket, and why. A name that is not UTF-8
/// shows with U+FFFD in its place.
#[derive(Serialize)]
pub struct Skipped {
    pub key: String,
    pub reason: String,
}

/// What a listing brought: an object that is new or changed, or a known one that is gone.
enum Arrival {
    Arrived(String, Found),
    Gone(String),
}

/// A client for the bucket, built from one set of credentials. `signer` writes `dir/` objects
/// and is None but for a keyed `s3://` bucket. `metadata` is false for a `file://` bucket, which
/// keeps none. `secrets` are the credential values, to cut out of any error text that might
/// echo them.
#[derive(Clone)]
pub(super) struct Bucket {
    pub(super) store: Arc<dyn ObjectStore>,
    conditions: Conditions,
    dialect: Dialect,
    expires_at: Option<u64>,
    /// Set while the bucket answers 401 or 403 with these keys.
    rejected: Arc<AtomicBool>,
    secrets: Arc<Zeroizing<Vec<String>>>,
    signer: Option<Signer>,
    metadata: bool,
}

impl Credentials {
    /// Every value that must never show in a log line, a service account key's private key
    /// included.
    fn secrets(&self) -> Vec<String> {
        let key_parts = self
            .service_account_key
            .as_deref()
            .and_then(|key| serde_json::from_str::<serde_json::Value>(key).ok())
            .map(|key| {
                ["private_key", "private_key_id"]
                    .iter()
                    .filter_map(|field| key[*field].as_str().map(str::to_string))
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();
        let values = [
            Some(&self.access_key_id),
            Some(&self.secret_access_key),
            self.session_token.as_ref(),
            self.service_account_key.as_ref(),
            self.account_key.as_ref(),
            self.client_secret.as_ref(),
        ];

        values
            .into_iter()
            .flatten()
            .cloned()
            .chain(key_parts)
            .filter(|value| !value.is_empty())
            .collect()
    }
}

impl Drop for Credentials {
    fn drop(&mut self) {
        self.access_key_id.zeroize();
        self.secret_access_key.zeroize();
        self.session_token.zeroize();
        self.service_account_key.zeroize();
        self.account_key.zeroize();
        self.client_secret.zeroize();
    }
}

/// An object a listing found that the disk does not know as it is now.
enum Found {
    File {
        etag: Option<String>,
        modified_ns: i64,
        size: u64,
    },
    Marker,
    Symlink {
        etag: Option<String>,
        modified_ns: i64,
        target: Vec<u8>,
    },
}

/// What one round finds to do. `blocked` pairs a due write's inode with a file that still
/// reads its bucket bytes from the object that write would overwrite; `keep` are removed files
/// that do, with that object, to copy to the data dir first; `next_due` is when the next file
/// that is not due yet will be.
struct Plan {
    deletes: Vec<String>,
    writes: Vec<(String, Want)>,
    blocked: Vec<(Ino, Ino)>,
    keep: Vec<(Ino, Source)>,
    next_due: Option<i64>,
}

/// Signs the requests object_store cannot make: those for `dir/` keys, which its paths cannot
/// end in, and the delete of one object, which it sends as a batch that takes no condition. `base` is
/// the bucket's URL.
#[derive(Clone)]
struct Signer {
    client: HttpClient,
    credential: Arc<AwsCredential>,
    region: String,
    base: String,
    prefix: String,
}

/// What the bucket should hold at one key, and the inode it comes from. Of the names of a hard
/// linked file, the `primary` one is where the file reads its bucket bytes from.
#[derive(Clone)]
enum Want {
    File { ino: Ino, primary: bool },
    Marker { ino: Ino },
    Symlink { ino: Ino, target: Vec<u8> },
}

impl Plain {
    /// Notes that something was committed, so the mirror looks again.
    pub fn changed(&self) {
        self.kick.notify_one();
    }

    /// Refuses a change that creates, links or moves anything at or below an excluded prefix.
    /// An empty directory at a prefix itself may be made, as a mount point: it never reaches
    /// the bucket. `ops` come with their inode numbers given, and an op the trial table
    /// refuses refuses the change, as applying it would. `placed` is where the prefixes were
    /// in `table`, if known; the answer is where they are after the change, for the caller to
    /// keep once the change is in. None when nothing is excluded or no name changes.
    pub fn check_namespace(
        &self,
        placed: Option<&Placed>,
        table: &Table,
        ops: &[LogOp],
    ) -> Result<Option<Placed>, Refusal> {
        let names_change = ops.iter().any(|op| {
            matches!(
                op,
                LogOp::Change(
                    Op::Create { .. }
                        | Op::Link { .. }
                        | Op::Rename { .. }
                        | Op::Exchange { .. }
                        | Op::Unlink { .. }
                )
            )
        });
        if !names_change {
            return Ok(None);
        }
        let Some(mut placed) = self.placement(placed, table) else {
            return Ok(None);
        };
        let place = Place {
            time_ns: 0,
            obj: 0,
            data_base: 0,
        };
        let mut trial = table.clone();
        for op in ops {
            placed.check(&trial, op)?;
            let before = placed.moves(op).then(|| trial.clone());
            trial.apply(op, &place)?;
            if let Some(before) = before {
                placed.follow(op, &before, &trial)?;
            }
        }

        Ok(Some(placed))
    }

    /// Where the prefixes in force are in `table`: `known` while it was made for them. None when
    /// nothing is excluded.
    pub fn placement(&self, known: Option<&Placed>, table: &Table) -> Option<Placed> {
        let prefixes = self.prefixes();
        if prefixes.is_empty() {
            return None;
        }

        Some(match known.filter(|placed| placed.is_for(&prefixes)) {
            Some(placed) => placed.clone(),
            None => Placed::new(prefixes, table),
        })
    }

    /// Where the bucket is and which prefixes the disk keeps out of.
    pub fn config(&self) -> Config {
        lock(&self.config).clone()
    }

    /// True when the disk keeps out of anything.
    pub fn has_rules(&self) -> bool {
        let config = self.config();

        !config.exclude.is_empty() || !config.exclude_patterns.is_empty()
    }

    /// Asks the mirror to put everything in the bucket now, without waiting for files to be
    /// quiet: a mount left, the disk is being deleted or the server shuts down.
    pub fn hurry(&self) {
        self.hurry.store(true, Ordering::SeqCst);
        self.kick.notify_one();
    }

    /// The turn of whoever brings the tree and the bucket in line, one at a time.
    async fn enter(&self) -> Result<tokio::sync::MutexGuard<'_, ()>, Refusal> {
        let gate = self.gate.lock().await;
        if self.stopped.load(Ordering::SeqCst) {
            return Err(Refusal::new(libc::EAGAIN, "the disk is being deleted"));
        }

        Ok(gate)
    }

    /// Keeps the tree and the bucket as they are from now on, but for a round in flight.
    pub fn stop(&self) {
        self.stopped.store(true, Ordering::SeqCst);
    }

    /// `stop` for a purge that takes the files along, once the round in flight is over. Refused when it
    /// could not go through, as nobody can take back a purge that began: `go_on` undoes it.
    pub async fn stand_still(&self) -> Result<(), Refusal> {
        self.stop();
        drop(self.gate.lock().await);
        if self.read_only {
            return Err(Refusal::new(
                libc::EROFS,
                "the bucket is anonymous: nothing in it can be deleted",
            ));
        }
        self.bucket().map(drop).map_err(|why| {
            Refusal::new(
                libc::EAGAIN,
                &format!("the files cannot be deleted: credentials are {why}"),
            )
        })
    }

    pub fn go_on(&self) {
        self.stopped.store(false, Ordering::SeqCst);
        self.kick.notify_one();
    }

    /// Deletes from the bucket every object the disk knows of, each on the condition that it is still
    /// that one, after `stop`. What the disk hides stays, as does what someone changed since the disk
    /// last looked.
    pub async fn delete_files(&self, disk: &Disk) -> Result<(), Refusal> {
        let bucket = self.bucket().map_err(|why| {
            let why = format!("the files are not all deleted yet: credentials are {why}");
            Refusal::new(libc::EAGAIN, &why)
        })?;
        let (table, _) = disk.head();
        let prefixes = self.prefixes();
        let shown = table.objects.iter().filter(|(key, _)| !prefixes.hides(key));
        let deletes: Vec<_> = shown
            .map(|(key, known)| async {
                let deleted = delete(disk, &bucket, key, Some(known)).await;
                if super::fault("crash-mid-files") {
                    std::process::abort();
                }
                match deleted {
                    Err(error) if error.is::<Moved>() => {
                        eprintln!("file-system: disk {}: {error}: it stays there", disk.id);
                        Ok(())
                    }
                    deleted => deleted,
                }
            })
            .collect();
        futures_util::stream::iter(deletes)
            .buffer_unordered(MIRRORS_AT_ONCE)
            .try_collect::<()>()
            .await
            .map_err(|error| {
                let why = bucket.scrubbed(error);
                Refusal::new(
                    libc::EAGAIN,
                    &format!("the files are not all deleted yet: {why:#}"),
                )
            })
    }

    /// Lists the bucket now and brings the tree up to date with it.
    pub async fn list(&self, disk: &Disk) -> anyhow::Result<()> {
        let _gate = self.enter().await.map_err(refused)?;

        self.list_gated(disk).await
    }

    /// Lists the bucket of a new disk, which imports what the prefix already holds, or waits for the
    /// listing that is on its way.
    pub async fn list_first(&self, disk: &Disk) -> anyhow::Result<()> {
        let _gate = self.enter().await.map_err(refused)?;
        match self.unlisted.load(Ordering::SeqCst) {
            true => self.list_gated(disk).await,
            false => Ok(()),
        }
    }

    async fn list_gated(&self, disk: &Disk) -> anyhow::Result<()> {
        let bucket = self
            .bucket()
            .map_err(|why| anyhow::anyhow!("credentials are {why}"))?;
        let listed = within(self.caps.time, self.relist(disk, &bucket)).await;
        if self.unlisted() {
            // A listing that took too long could not say so itself.
            self.note_first(listed.as_ref().err());
        }

        listed.map_err(|error| bucket.scrubbed(error))
    }

    /// True until the first listing is all in the tree.
    pub fn unlisted(&self) -> bool {
        self.unlisted.load(Ordering::SeqCst)
    }

    /// Why the latest try of the first listing failed, or what it waits for. None while it runs.
    pub fn listing_error(&self) -> Option<String> {
        let failed = lock(&self.first_error).clone();

        failed.or_else(|| Some(format!("credentials are {}", self.bucket().err()?)))
    }

    /// Notes how the first listing goes: None as it starts, then why it failed.
    pub fn note_first(&self, error: Option<&anyhow::Error>) {
        let error = error.map(|error| match self.bucket() {
            Ok(bucket) => bucket.scrub(format!("{error:#}")),
            Err(_) => format!("{error:#}"),
        });
        *lock(&self.first_error) = error;
    }

    /// The plain config of disk `id`, with the mirror settings of this server. None when the
    /// disk is not a plain disk. A `file://` bucket needs no credentials and opens at once.
    pub fn load(shared: &Shared, id: &str) -> anyhow::Result<Option<Plain>> {
        let bytes = match std::fs::read(config_path(shared, id)) {
            Ok(bytes) => bytes,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(error) => return Err(error.into()),
        };
        let config: Config = serde_json::from_slice(&bytes).context("bad plain.json")?;
        check_exclude(&config.exclude, &config.exclude_patterns).map_err(refused)?;

        Plain::build(shared, config, config_path(shared, id), Some(id)).map(Some)
    }

    /// The bucket an import reads from: it is only listed once and read, never mirrored to.
    pub fn import_source(shared: &Shared, config: Config) -> anyhow::Result<Plain> {
        Plain::build(shared, config, PathBuf::new(), None)
    }

    /// Leaves what `asked` excludes out of an import that has not listed its bucket yet.
    pub fn exclude_from_import(&self, asked: &Config) {
        *lock(&self.prefixes) = Arc::new(asked.prefixes());
        let mut config = lock(&self.config);
        config.exclude = asked.exclude.clone();
        config.exclude_patterns = asked.exclude_patterns.clone();
    }

    /// Lists the bucket once for an import into `disk`, and changes nothing. A file without an
    /// etag is left out, so a read can never get bytes of another version.
    pub async fn import_listing(&self, disk: &Disk) -> anyhow::Result<ImportListing> {
        let bucket = self
            .bucket()
            .map_err(|why| anyhow::anyhow!("credentials are {why}"))?;
        let (table, _) = disk.head();
        let listing = self.arrivals(&bucket, &table);
        let listed = within(self.caps.time, listing)
            .await
            .map_err(|error| bucket.scrubbed(error))?;
        let mut not_imported = BTreeMap::new();
        let mut taken = Vec::new();
        for arrival in listed {
            match &arrival {
                Arrival::Arrived(key, Found::File { etag: None, .. }) => {
                    not_imported.insert(key.clone(), "the store gave no etag".to_string());
                }
                _ => taken.push(arrival),
            }
        }

        Ok(ImportListing {
            arrivals: taken,
            not_imported: not_imported,
        })
    }

    /// Empties `disk` of the part of a listing that got in before the server stopped. Refused when
    /// anyone but the import changed it, as versions could that served a disk before it was listed.
    pub async fn undo_import(&self, disk: &Disk) -> anyhow::Result<()> {
        let _gate = self.enter().await.map_err(refused)?;
        if disk.head().1 != disk.last_commit(BUCKET_WRITER) {
            bail!(
                "the disk holds changes that are not of its bucket: save them, delete it with ?purge=1 and create it again"
            );
        }
        while disk
            .head()
            .0
            .dir(ROOT_INO)
            .is_ok_and(|entries| !entries.is_empty())
        {
            let id = disk.last_commit(BUCKET_WRITER) + 1;
            disk.commit_shared(Some((BUCKET_WRITER, id)), |table| {
                let mut entries = Vec::new();
                for (name, ino) in table.dir(ROOT_INO)? {
                    leaves(table, (ROOT_INO, name, *ino), &mut entries);
                }
                let unlinks = entries.into_iter().map(|(parent, name)| {
                    LogOp::Change(Op::Unlink {
                        parent: parent,
                        name: name,
                    })
                });

                Ok(Change::Ops(unlinks.collect(), Vec::new()))
            })
            .await
            .map_err(refused)?;
        }

        Ok(())
    }

    /// Commits a listing into `disk`, a managed disk, as the writer `bucket`: each file reads
    /// its bytes from its object, if it still has the etag listed. Returns each file taken as
    /// `(key, etag, size)`.
    pub async fn import_commit(
        &self,
        disk: &Disk,
        listing: ImportListing,
    ) -> anyhow::Result<Vec<(String, String, u64)>> {
        let _gate = self.enter().await.map_err(refused)?;
        let ImportListing {
            arrivals: taken,
            mut not_imported,
        } = listing;
        let mut files = Vec::new();
        for batch in taken.chunks(IMPORT_BATCH) {
            let skipped = import_ops(&disk.head().0, batch, now_ns()).skipped;
            let left_out: HashSet<&String> = skipped.iter().map(|(key, _)| key).collect();
            for arrival in batch {
                if let Arrival::Arrived(
                    key,
                    Found::File {
                        etag: Some(etag),
                        size,
                        ..
                    },
                ) = arrival
                    && !left_out.contains(key)
                {
                    files.push((key.clone(), etag.clone(), *size));
                }
            }
            self.log_skipped(&disk.id, skipped.clone(), "was not imported");
            not_imported.extend(skipped);
            let id = disk.last_commit(BUCKET_WRITER) + 1;
            disk.commit_shared(Some((BUCKET_WRITER, id)), |table| {
                let mut ops = import_ops(table, batch, now_ns()).ops;
                ops.retain(|op| !op.is_bookkeeping());

                Ok(Change::Ops(ops, Vec::new()))
            })
            .await
            .map_err(refused)?;
            if super::fault("crash-in-listing") {
                std::process::abort();
            }
        }
        *lock(&self.not_imported) = not_imported;

        Ok(files)
    }

    /// Keys the latest listing found that the tree cannot take, with why: at most `MAX_LISTED`
    /// and the whole count.
    pub fn not_imported(&self) -> (Vec<Skipped>, usize) {
        let not_imported = lock(&self.not_imported);
        let listed = not_imported
            .iter()
            .take(MAX_LISTED)
            .map(|(key, why)| skipped_entry((key.clone(), why.clone())));

        (listed.collect(), not_imported.len())
    }

    /// The directories with keys that only a pattern hid from the latest listing.
    pub fn hidden(&self) -> Hidden {
        lock(&self.hidden).clone()
    }

    /// Bytes of a bucket extent, from the object `source` names. Refused with EIO when the
    /// credentials are gone or the object changed since the disk saw it; a change also asks
    /// for a listing, which brings the new object in.
    pub async fn read(
        &self,
        disk: &str,
        source: &Source,
        extent: &Extent,
    ) -> Result<Vec<u8>, Refusal> {
        let bucket = self.bucket().map_err(|why| {
            eprintln!(
                "file-system: disk {disk}: cannot read {} from the bucket: credentials are {why}",
                source.key
            );
            Refusal::new(libc::EIO, "storage error")
        })?;
        let options = GetOptions {
            if_match: source.etag.clone(),
            range: Some(GetRange::Bounded(extent.off..extent.off + extent.len)),
            ..GetOptions::default()
        };
        let path = object_path(&source.key).map_err(disk::storage)?;
        let storage = |error: object_store::Error| disk::storage(bucket.scrub(error));
        let found = bucket.store.get_opts(&path, options).await;
        let found = bucket.or_absent(&path, found).await;
        bucket.heard(found.as_ref().err().map(ToString::to_string));
        let found = match found {
            Ok(found) => found.bytes().await.map_err(storage)?,
            Err(
                object_store::Error::Precondition { .. } | object_store::Error::NotFound { .. },
            ) => {
                if self.import {
                    eprintln!(
                        "file-system: disk {disk}: {} changed in the bucket before it was imported",
                        source.key
                    );
                } else if !self.relist.swap(true, Ordering::SeqCst) {
                    eprintln!(
                        "file-system: disk {disk}: {} changed in the bucket since it was listed, reads of it fail until the listing that follows now",
                        source.key
                    );
                    self.kick.notify_one();
                }
                return Err(Refusal::new(libc::EIO, "storage error"));
            }
            Err(error) => return Err(storage(error)),
        };
        if found.len() as u64 != extent.len {
            return Err(disk::storage(format!(
                "disk {disk}: {} is shorter than the file",
                source.key
            )));
        }

        Ok(found.to_vec())
    }

    /// Replaces the bucket credentials. Paused uploads go on with the new ones.
    pub fn set_credentials(&self, credentials: &Credentials) -> anyhow::Result<()> {
        let bucket = connect(&self.config(), Some(credentials), self.reach)?;
        *lock(&self.bucket) = Some(bucket);
        self.kick.notify_one();

        Ok(())
    }

    /// Keeps `disk` out of what `config` excludes from now on, durably. What that hides goes from the
    /// tree in one commit and stays in the bucket; what it no longer hides comes with the next listing.
    /// The commit goes before the list, so a disk that has the list shows nothing of it: after a
    /// crash between the two a listing brings back what was hidden. EAGAIN while a change that would be
    /// hidden is not in the bucket yet, as it would be nowhere then, EBUSY for a file that can never be
    /// there. The caller holds every writer (`LeaseTable::hold_all`). It waits for a round in
    /// flight, which plans with the list it read at its start.
    pub async fn set_exclude(&self, disk: &Disk, mut config: Config) -> Result<(), Refusal> {
        let _gate = self.enter().await?;
        // It may have been listed since `config` was read.
        config.unlisted = self.unlisted();
        let (before, after) = (self.prefixes(), Arc::new(config.prefixes()));
        let table = disk.head().0;
        let keys = table.objects.keys().filter(|key| after.hides(key));
        // Only this side of the gate changes what the bucket is known to hold.
        let forgot: Vec<LogOp> = keys
            .map(|key| LogOp::Plain(PlainOp::Forgot { key: key.clone() }))
            .collect();
        let hiding = |table: &Table| self.hidden_entries(table, &before, &after);
        let hidden = hiding(&table).inspect_err(|_| self.hurry())?;
        let in_force = |prefixes: &Arc<Prefixes>| *lock(&self.prefixes) = Arc::clone(prefixes);
        let files: HashSet<Ino> = hidden.iter().map(|(_, _, ino)| *ino).collect();
        disk.note_hidden(&files, true);
        let nothing = hidden.is_empty() && forgot.is_empty();
        let ops = |leases: &LeaseTable, table: &Table| {
            if !leases.holds_all(Instant::now()) || hiding(table)? != hidden {
                return Err(disk::unsettled());
            }
            let unlinks = hidden.iter().rev().map(|(parent, name, _)| {
                LogOp::Change(Op::Unlink {
                    parent: *parent,
                    name: name.clone(),
                })
            });
            in_force(&after);

            Ok(forgot.into_iter().chain(unlinks).collect())
        };
        let id = disk.last_commit(BUCKET_WRITER) + 1;
        let origin = Some((BUCKET_WRITER, id));
        let back = |_: &Refusal| {
            in_force(&before);
            disk.note_hidden(&files, false);
        };
        block_in_place(|| match nothing {
            true => disk.look(ops).map(drop),
            false => {
                let build = |leases: &LeaseTable, table: &Table| {
                    Ok(Change::Ops(ops(leases, table)?, Vec::new()))
                };

                disk.commit(true, origin, None, build).map(drop)
            }
        })
        .inspect_err(back)?;
        if super::fault("crash-in-hide") {
            std::process::abort();
        }
        let stored = block_in_place(|| write_config(&self.config_path, &config));
        if let Err(error) = stored {
            let refusal = disk::storage(error);
            back(&refusal);
            // Brings back what is out of the tree already.
            self.relist.store(true, Ordering::SeqCst);
            self.kick.notify_one();
            return Err(refusal);
        }
        *lock(&self.config) = config;
        self.relist.store(true, Ordering::SeqCst);
        self.kick.notify_one();

        Ok(())
    }

    /// Every entry of `table` that `after` hides and `before` did not, a directory before what is in it.
    /// As after a listing, a directory left empty goes as well unless the bucket has it. An empty one
    /// that `before` let be made as a mount point stays.
    fn hidden_entries(
        &self,
        table: &Table,
        before: &Prefixes,
        after: &Prefixes,
    ) -> Result<Vec<(Ino, Vec<u8>, Ino)>, Refusal> {
        let mut above = vec![(ROOT_INO, vec![0], String::new())];
        // For each directory on the way its own entry, and how many of its entries stay.
        let mut dirs: HashMap<Ino, (Ino, Vec<u8>, String, usize)> = HashMap::new();
        let mut below = Vec::new();
        while let Some((dir, nodes, prefix)) = above.pop() {
            for (name, ino, nodes) in after.below(&nodes, table, dir) {
                let key = key_below(&prefix, name);
                let held = table.dir(ino).map(|entries| entries.len());
                match (after.ends(&nodes), held) {
                    (true, Ok(0)) if before.hides(&key) => {}
                    (true, _) => below.push((dir, name.to_vec(), ino, key, None)),
                    (false, Ok(held)) => {
                        dirs.insert(ino, (dir, name.to_vec(), key.clone(), held));
                        above.push((ino, nodes, key));
                    }
                    (false, Err(_)) => {}
                }
            }
        }
        let mut emptied = Vec::new();
        for (dir, ..) in &below {
            let mut dir = *dir;
            while let Some((parent, name, key, held)) = dirs.get_mut(&dir) {
                *held -= 1;
                if *held > 0 || table.objects.contains_key(&format!("{key}/")) {
                    break;
                }
                emptied.push((*parent, name.clone(), dir));
                dir = *parent;
            }
        }
        let mut hidden: Vec<(Ino, Vec<u8>, Ino)> = emptied.into_iter().rev().collect();
        while let Some((parent, name, ino, key, above)) = below.pop() {
            // Nothing below a name that no key can hold is in the bucket either.
            let unfit = above.or_else(|| unfit(&name, &key));
            if let Ok(entries) = table.dir(ino) {
                below.extend(entries.iter().map(|(name, child)| {
                    (ino, name.clone(), *child, key_below(&key, name), unfit)
                }));
            }
            let want = want_of(table, ino).filter(|want| match want {
                Want::Marker { .. } => self.markers(),
                _ => true,
            });
            if let Some(want) = want.filter(|_| !self.read_only) {
                let empty = matches!(want, Want::Marker { .. });
                if let Some(why) = unfit.filter(|_| !empty) {
                    return Err(Refusal::new(
                        libc::EBUSY,
                        &format!(
                            "{key:?} is only on this disk, as {why}: rename or remove it first"
                        ),
                    ));
                }
                if unfit.is_none() && behind(table, &key, &want) {
                    return Err(Refusal::new(
                        libc::EAGAIN,
                        "a change below that prefix is not in the bucket yet, try again",
                    ));
                }
            }
            hidden.push((parent, name, ino));
        }

        Ok(hidden)
    }

    /// Refuses `bytes` more data while the bucket is `backlog_cap` behind, so one disk's
    /// writers cannot fill the data dir faster than its bucket takes uploads. On an anonymous
    /// bucket refuses every op that changes the tree; a read's atime and bookkeeping pass.
    pub fn admit(&self, ops: &[LogOp], bytes: u64) -> Result<(), Refusal> {
        let changes = ops.iter().any(|op| {
            !matches!(
                op,
                LogOp::Plain(_) | LogOp::Change(Op::Accessed { .. }) | LogOp::Reserve { .. }
            )
        });
        if self.read_only && changes {
            return Err(Refusal::new(libc::EROFS, KEYLESS));
        }
        if bytes > 0 && self.backlog.load(Ordering::SeqCst).saturating_add(bytes) > self.backlog_cap
        {
            return Err(Refusal::new(
                libc::ENOSPC,
                "the bucket is too far behind this disk: writes wait until uploads catch up",
            ));
        }

        Ok(())
    }

    /// True when the bucket was given without credentials, so nothing can be written to it.
    pub fn keyless(&self) -> bool {
        self.read_only
    }

    /// Notes `bytes` more data waiting for the bucket.
    pub fn accepted(&self, bytes: u64) {
        self.backlog.fetch_add(bytes, Ordering::SeqCst);
    }

    /// Bytes waiting for the bucket, as the latest round counted them plus commits since.
    pub fn backlog(&self) -> u64 {
        self.backlog.load(Ordering::SeqCst)
    }

    /// Serializes changes of the exclude list: held from reading the list to writing the next.
    pub async fn exclude_lock(&self) -> tokio::sync::MutexGuard<'_, Option<Instant>> {
        self.exclude_lock.lock().await
    }

    /// The exclude list as a trie.
    pub fn prefixes(&self) -> Arc<Prefixes> {
        lock(&self.prefixes).clone()
    }

    pub fn status(&self, table: &Table) -> Status {
        let config = self.config();
        let prefixes = self.prefixes();
        let (wants, skipped) = desired(table, self.markers(), &prefixes);
        let behind = wants
            .iter()
            .filter(|(key, want)| behind(table, key, want))
            .count();
        let extra = table
            .objects
            .keys()
            .filter(|key| !wants.contains_key(*key) && !prefixes.hides(key))
            .count();
        let not_mirrored_count = skipped.len();
        let not_mirrored = skipped.into_iter().take(MAX_LISTED).map(skipped_entry);
        let (not_imported, not_imported_count) = self.not_imported();
        let store_checks = dialect(&config).1;

        Status {
            store: config.store,
            region: config.region,
            endpoint: config.endpoint,
            exclude: config.exclude,
            exclude_patterns: config.exclude_patterns,
            anonymous: config.anonymous,
            bucket_region: config.bucket_region,
            credentials: self.credentials(),
            store_checks: store_checks,
            pending: behind + extra,
            not_mirrored: not_mirrored.collect(),
            not_mirrored_count: not_mirrored_count,
            not_imported: not_imported,
            not_imported_count: not_imported_count,
            hidden: self.hidden(),
        }
    }

    /// The bucket side of plain disk `id` from its config, or without one an import's source. A
    /// `file://` or anonymous bucket needs no credentials and opens at once.
    fn build(
        shared: &Shared,
        config: Config,
        config_path: PathBuf,
        id: Option<&str>,
    ) -> anyhow::Result<Plain> {
        let prefixes = Arc::new(config.prefixes());
        let bucket = match config.store.starts_with("file://") || config.anonymous {
            true => Some(connect(&config, None, shared.plain_reach)?),
            false => None,
        };
        let (read_only, unlisted) = (config.anonymous, config.unlisted);

        Ok(Plain {
            caps: shared.listing,
            reach: shared.plain_reach,
            backlog: AtomicU64::new(0),
            backlog_cap: shared.plain_backlog_cap,
            config: Mutex::new(config),
            prefixes: Mutex::new(prefixes),
            exclude_lock: tokio::sync::Mutex::default(),
            config_path: config_path,
            bucket: Mutex::new(bucket),
            gate: tokio::sync::Mutex::new(()),
            hurry: AtomicBool::new(false),
            kick: Notify::new(),
            line: Arc::new(Line::new(id.unwrap_or_default())),
            listed_at: Mutex::new(None),
            quiet: shared.plain_quiet,
            relist: AtomicBool::new(false),
            relist_every: shared.plain_relist,
            read_only: read_only,
            skipped: Mutex::new(HashSet::new()),
            stopped: AtomicBool::new(false),
            not_imported: Mutex::new(BTreeMap::new()),
            hidden: Mutex::default(),
            unlisted: AtomicBool::new(unlisted),
            first_error: Mutex::default(),
            import: id.is_none(),
        })
    }

    /// The client for the bucket, or why there is none: credentials `missing` or `expired`.
    pub(super) fn bucket(&self) -> Result<Bucket, &'static str> {
        let bucket = lock(&self.bucket).clone().ok_or("missing")?;
        if bucket.expires_at.is_some_and(|at| at <= unix_now()) {
            return Err("expired");
        }

        Ok(bucket)
    }

    /// What the status says of the credentials.
    pub fn credentials(&self) -> &'static str {
        match self.bucket() {
            Err(why) => why,
            Ok(bucket) if bucket.rejected.load(Ordering::SeqCst) => "rejected",
            Ok(_) => "valid",
        }
    }

    /// Does one change of the bucket, noting on the line how it goes.
    async fn sent(&self, change: impl Future<Output = anyhow::Result<()>>) -> anyhow::Result<()> {
        let sent = LINE.scope(Arc::clone(&self.line), change).await;
        if sent.is_ok() {
            self.line.took();
        }

        sent
    }

    /// Logs each path once that cannot go between the tree and the bucket.
    fn log_skipped(&self, disk: &str, paths: Vec<(String, String)>, what: &str) {
        let mut skipped = lock(&self.skipped);
        for (path, why) in paths {
            if skipped.insert(path.clone()) {
                eprintln!("file-system: disk {disk}: {path} {what}: {why}");
            }
        }
    }

    /// True when the bucket keeps empty directories as `dir/` objects: an `s3://` one.
    fn markers(&self) -> bool {
        lock(&self.config).store.starts_with("s3://")
    }

    /// What the bucket's listing changed, compared with what the table knows, without the
    /// excluded prefixes. Objects are taken in as the listing brings them, and it is given up
    /// once it brought more than `caps.objects` the table does not know. Small objects that are
    /// new or changed are fetched to see whether they are symlinks, and empty ones probed to
    /// tell a file from a `dir/` object, which object_store lists under the same name: those
    /// wait for the end of the listing, which tells what lies below them.
    async fn arrivals(&self, bucket: &Bucket, table: &Table) -> anyhow::Result<Vec<Arrival>> {
        if super::fault("slow-listing") {
            tokio::time::sleep(Duration::from_secs(3)).await;
        }
        let (markers, prefixes) = (self.markers(), self.prefixes());
        let mut seen: HashSet<String> = HashSet::new();
        let mut arrived = Vec::new();
        let mut probes = Vec::new();
        let mut empty = Vec::new();
        let mut new = 0;
        let mut hidden = BTreeSet::new();
        let mut listing = bucket.store.list(None);
        while let Some(meta) = listing.try_next().await? {
            let key = meta.location.as_ref().to_string();
            // The object `prefix/` is the root itself.
            if key.is_empty() {
                continue;
            }
            if let Some((dir, by_pattern)) = prefixes.hidden(&key) {
                if by_pattern && hidden.len() < self.caps.objects {
                    hidden.insert(format!("{dir}/"));
                }
                continue;
            }
            let known = table.objects.get(&key);
            if known.is_none() && !table.objects.contains_key(&format!("{key}/")) {
                new += 1;
                if new > self.caps.objects {
                    return Err(OverCap::Objects(self.caps.objects).into());
                }
            }
            if meta.size == 0 {
                empty.push(meta);
                continue;
            }
            let same = known.is_some_and(|known| same_etag(&known.etag, &meta.e_tag));
            seen.insert(key.clone());
            match same {
                true => {}
                false if markers && meta.size <= table::MAX_TARGET_BYTES as u64 => {
                    probes.push(meta);
                }
                false => arrived.push(Arrival::Arrived(key, found_file(&meta))),
            }
        }
        *lock(&self.hidden) = Hidden {
            hidden_count: hidden.len(),
            hidden: hidden.into_iter().take(MAX_LISTED).collect(),
        };
        let holds_more = parents_among(&empty, &seen);
        for meta in empty {
            let key = meta.location.as_ref().to_string();
            let marker = format!("{key}/");
            let known_marker =
                table.objects.contains_key(&marker) && !table.objects.contains_key(&key);
            let is_dir = seen.contains(&key) || holds_more.contains(&key);
            if !markers && is_dir {
                continue;
            }
            if markers && (is_dir || known_marker) {
                if seen.insert(marker.clone()) && !table.objects.contains_key(&marker) {
                    arrived.push(Arrival::Arrived(marker, Found::Marker));
                }
                continue;
            }
            let known = table.objects.get(&key);
            let same = known.is_some_and(|known| same_etag(&known.etag, &meta.e_tag));
            seen.insert(key.clone());
            match same {
                true => {}
                false if markers => probes.push(meta),
                false => arrived.push(Arrival::Arrived(key, found_file(&meta))),
            }
        }
        let probed: Vec<Option<(String, Found)>> = futures_util::stream::iter(probes)
            .map(|meta| probe(bucket, meta))
            .buffer_unordered(PROBES_AT_ONCE)
            .try_collect()
            .await?;
        for (key, found) in probed.into_iter().flatten() {
            if matches!(found, Found::Marker) && table.objects.contains_key(&key) {
                seen.insert(key);
                continue;
            }
            seen.insert(key.clone());
            arrived.push(Arrival::Arrived(key, found));
        }
        arrived.sort_by(|a, b| arrival_key(a).cmp(arrival_key(b)));
        let gone = table
            .objects
            .keys()
            .filter(|key| !seen.contains(*key))
            .map(|key| Arrival::Gone(key.clone()));

        Ok(arrived.into_iter().chain(gone).collect())
    }

    /// Lists the whole bucket and commits what changed there, as the writer `bucket`. Called
    /// under the gate.
    async fn relist(&self, disk: &Disk, bucket: &Bucket) -> anyhow::Result<()> {
        if !self.unlisted() {
            return self.take_listing(disk, bucket).await;
        }
        self.note_first(None);
        let listed = self.take_listing(disk, bucket).await.and_then(|()| {
            let mut config = self.config();
            config.unlisted = false;
            block_in_place(|| write_config(&self.config_path, &config))?;
            *lock(&self.config) = config;

            Ok(())
        });
        self.note_first(listed.as_ref().err());
        listed?;
        self.unlisted.store(false, Ordering::SeqCst);

        Ok(())
    }

    /// Lists the bucket and commits what is new there.
    async fn take_listing(&self, disk: &Disk, bucket: &Bucket) -> anyhow::Result<()> {
        let (table, _) = disk.head();
        self.relist.store(false, Ordering::SeqCst);
        let arrivals = self.arrivals(bucket, &table).await.inspect_err(|error| {
            bucket.heard(Some(format!("{error:#}")));
            self.relist.store(true, Ordering::SeqCst);
        })?;
        bucket.heard(None);
        *lock(&self.listed_at) = Some(Instant::now());
        *lock(&self.not_imported) = self.take_in(disk, &arrivals).await?;
        let settled: Vec<LogOp> = disk
            .head()
            .0
            .uploads
            .keys()
            .map(|key| uploading(key, None))
            .collect();
        if !settled.is_empty() {
            bookkeep(disk, settled)?;
        }

        Ok(())
    }

    /// Commits `arrivals`, as the writer `bucket`. Returns the keys that were left out, with why.
    async fn take_in(
        &self,
        disk: &Disk,
        arrivals: &[Arrival],
    ) -> anyhow::Result<BTreeMap<String, String>> {
        let mut not_imported = BTreeMap::new();
        for batch in arrivals.chunks(IMPORT_BATCH) {
            let imported = import_ops(&disk.head().0, batch, now_ns());
            not_imported.extend(imported.skipped.iter().cloned());
            self.log_skipped(&disk.id, imported.skipped, "was not imported");
            if imported.ops.is_empty() {
                continue;
            }
            let id = disk.last_commit(BUCKET_WRITER) + 1;
            disk.commit_shared(Some((BUCKET_WRITER, id)), |table| {
                Ok(Change::Ops(
                    import_ops(table, batch, now_ns()).ops,
                    Vec::new(),
                ))
            })
            .await
            .map_err(refused)?;
            if super::fault("crash-in-listing") {
                std::process::abort();
            }
            for (key, aside) in imported.conflicts {
                eprintln!(
                    "file-system: disk {}: {key} changed on the disk and in the bucket: the older change is kept as {aside}",
                    disk.id
                );
            }
        }

        Ok(not_imported)
    }

    /// One pass of the mirror: a listing when one is due, then the deletes and the writes of
    /// one round, or first the local copies of objects those writes overwrite. A failed listing
    /// fails the pass, so nothing goes up on a stale view of the bucket. Returns how long the
    /// mirror may sleep, None when it should go again at once.
    async fn step(
        &self,
        disk: &Disk,
        bucket: &Bucket,
        dirty: &mut HashMap<String, i64>,
    ) -> anyhow::Result<Option<Duration>> {
        let _gate = self.enter().await.map_err(refused)?;
        let listed_at = *lock(&self.listed_at);
        if self.relist.load(Ordering::SeqCst)
            || listed_at.is_none_or(|at| at.elapsed() >= self.relist_every)
        {
            self.relist(disk, bucket).await?;
        }
        let listing = |listed_at: Option<Instant>| {
            listed_at.map_or(Duration::ZERO, |at| {
                self.relist_every.saturating_sub(at.elapsed())
            })
        };
        if self.read_only {
            return Ok(Some(listing(*lock(&self.listed_at))));
        }
        let hurry = self.hurry.swap(false, Ordering::SeqCst);
        // A round that leaves work behind hands its hurry on to the next.
        let go_on = || self.hurry.fetch_or(hurry, Ordering::SeqCst);
        let (head, _) = disk.head();
        let table = &head;
        let now = now_ns();
        let prefixes = self.prefixes();
        let (wants, skipped) = desired(table, self.markers(), &prefixes);
        self.log_skipped(&disk.id, skipped, "stays out of the bucket");
        self.backlog
            .store(behind_bytes(table, &wants), Ordering::SeqCst);
        let held = disk.orphan_sources();
        let mut plan = plan(table, &wants, &held, dirty, self.quiet, hurry, now);
        plan.deletes.retain(|key| !prefixes.hides(key));
        if !plan.keep.is_empty() {
            for (ino, source) in &plan.keep {
                keep(disk, bucket, *ino, source).await?;
            }
            go_on();
            return Ok(None);
        }
        let intents: Vec<LogOp> = plan
            .writes
            .iter()
            .filter_map(|(key, want)| Some(uploading(key, Some(want_tag(table, want)?))))
            .collect();
        if !intents.is_empty() {
            block_in_place(|| {
                disk.commit(true, None, None, |_, _| {
                    Ok(Change::Ops(intents, Vec::new()))
                })
            })
            .map_err(refused)?;
        }
        if !plan.deletes.is_empty() || !plan.writes.is_empty() {
            self.line.begins(0);
        }
        let deletes: Vec<_> = plan
            .deletes
            .iter()
            .map(|key| self.sent(delete(disk, bucket, key, table.objects.get(key))))
            .collect();
        let deleted: Vec<anyhow::Result<()>> = futures_util::stream::iter(deletes)
            .buffered(MIRRORS_AT_ONCE)
            .collect()
            .await;
        let writes: Vec<_> = plan
            .writes
            .iter()
            .map(|(key, want)| self.sent(write(disk, bucket, table, key, want)))
            .collect();
        let written: Vec<anyhow::Result<()>> = futures_util::stream::iter(writes)
            .buffered(MIRRORS_AT_ONCE)
            .collect()
            .await;
        let keys = plan
            .deletes
            .iter()
            .chain(plan.writes.iter().map(|(key, _)| key));
        let outcomes: Vec<(&String, anyhow::Result<()>)> =
            keys.zip(deleted.into_iter().chain(written)).collect();
        let mut failed = 0;
        for (key, outcome) in &outcomes {
            if let Err(error) = outcome {
                bucket.heard(Some(format!("{error:#}")));
                if error.is::<Moved>() {
                    // The object there is not from the upload noted for the key.
                    bookkeep(disk, vec![uploading(key, None)])?;
                    self.relist.store(true, Ordering::SeqCst);
                }
                let error = bucket.scrub(format!("{error:#}"));
                eprintln!(
                    "file-system: disk {}: bucket object {key}: {error}",
                    disk.id
                );
                failed += 1;
            }
        }
        if !outcomes.is_empty() {
            go_on();
        }
        if failed > 0 {
            self.line.failed();
            bail!("{failed} bucket changes failed, will retry");
        }
        if !outcomes.is_empty() {
            bucket.heard(None);
            return Ok(None);
        }
        let cycle = plan
            .blocked
            .iter()
            .find(|(_, blocker)| plan.blocked.iter().any(|(blocked, _)| blocked == blocker));
        if let Some((_, ino)) = cycle {
            eprintln!(
                "file-system: disk {}: files were renamed into each other's places, keeping inode {ino} on the data dir to break the cycle",
                disk.id
            );
            localize(disk, *ino).await?;
            go_on();
            return Ok(None);
        }
        let listing = listing(listed_at);
        let due = plan
            .next_due
            .map(|due| Duration::from_nanos(due.saturating_sub(now).max(0) as u64));

        Ok(Some(due.map_or(listing, |due| due.min(listing))))
    }
}

impl Bucket {
    /// An error with every credential value cut out of its text. An `OverCap` holds none and
    /// stays as it is, for the caller to tell it from a failure.
    fn scrubbed(&self, error: anyhow::Error) -> anyhow::Error {
        match error.is::<OverCap>() {
            true => error,
            false => anyhow::anyhow!(self.scrub(format!("{error:#}"))),
        }
    }

    /// Notes whether the bucket took the keys in a request that ended with `error`, or well. The
    /// status is read from the text: object_store gives a failed listing no kind of its own.
    fn heard(&self, error: Option<String>) {
        let refused = |text: String| {
            let status = |code: &str| text.contains(&format!("status code: {code}"));
            status("401") || status("403")
        };
        self.rejected
            .store(error.is_some_and(refused), Ordering::SeqCst);
    }

    /// True when the bucket has the `dir/` object `key`.
    async fn holds(&self, key: &str) -> bool {
        match &self.signer {
            Some(signer) => signer.send(Method::HEAD, key).await.is_ok(),
            None => false,
        }
    }

    /// `found`, what a request for `path` brought, with a 403 made `NotFound` when the listing does not
    /// have `path` either. S3 answers 403 for a missing key to keys that may not list by its name.
    pub(super) async fn or_absent<T>(
        &self,
        path: &Path,
        found: object_store::Result<T>,
    ) -> object_store::Result<T> {
        let denied = matches!(found, Err(object_store::Error::PermissionDenied { .. }));
        if !denied || self.signer.is_none() {
            return found;
        }
        // The listing goes on after a key: one just before `path`.
        let mut before = path.to_string();
        before.pop();
        let before = Path::parse(before).unwrap_or_default();
        let mut listing = self.store.list_with_offset(None, &before);
        loop {
            match listing.try_next().await {
                Ok(Some(meta)) if meta.location < *path => {}
                Ok(Some(meta)) if meta.location == *path => return found,
                Err(_) => return found,
                Ok(_) => {
                    return Err(object_store::Error::NotFound {
                        path: path.to_string(),
                        source: "the bucket's listing does not have it".into(),
                    });
                }
            }
        }
    }

    /// The condition that a write to a key is taken on while that holds `found` still, or nothing. None
    /// where there is no way to say so.
    fn condition(
        &self,
        found: Option<&ObjectMeta>,
        copy: bool,
    ) -> Option<(HeaderName, HeaderValue)> {
        let value = |of: &Option<String>| HeaderValue::from_str(of.as_deref()?).ok();
        let (same, none) = match (self.dialect, copy) {
            (Dialect::Bare, _) => return None,
            (Dialect::Gcs, _) => {
                let name = HeaderName::from_static("x-goog-if-generation-match");
                let generation = match found {
                    Some(found) => value(&found.version)?,
                    None => HeaderValue::from_static("0"),
                };
                return Some((name, generation));
            }
            (Dialect::R2, true) => (
                HeaderName::from_static("cf-copy-destination-if-match"),
                HeaderName::from_static("cf-copy-destination-if-none-match"),
            ),
            _ => (header::IF_MATCH, header::IF_NONE_MATCH),
        };

        Some(match found {
            Some(found) => (same, value(&found.e_tag)?),
            None => (none, HeaderValue::from_static("*")),
        })
    }

    /// Error text with every credential value cut out.
    pub(super) fn scrub(&self, text: impl std::fmt::Display) -> String {
        scrub(&self.secrets, text)
    }
}

impl Signer {
    /// Puts, deletes or looks for the empty object `key`, which ends in `/`, or deletes any object. A
    /// delete of a missing object succeeds.
    async fn send(&self, method: Method, key: &str) -> anyhow::Result<()> {
        let full = match self.prefix.is_empty() {
            true => key.to_string(),
            false => format!("{}/{key}", self.prefix),
        };
        let mut request = axum::http::Request::builder()
            .method(method.clone())
            .uri(format!("{}/{}", self.base, encode_key(&full)))
            .header(axum::http::header::CONTENT_LENGTH, 0)
            .body(HttpRequestBody::from(Vec::new()))?;
        AwsAuthorizer::new(&self.credential, "s3", &self.region)
            .try_authorize(&mut request, None)?;
        let status = self.client.execute(request).await?.status();
        // 409 is what S3 answers when another write to the key is under way.
        if [StatusCode::PRECONDITION_FAILED, StatusCode::CONFLICT].contains(&status) {
            return Err(Moved(key.to_string()).into());
        }
        let gone = method == Method::DELETE && status == StatusCode::NOT_FOUND;
        if !status.is_success() && !gone {
            bail!("{method} {key} was answered {status}");
        }

        Ok(())
    }
}

impl Want {
    fn ino(&self) -> Ino {
        match self {
            Want::File { ino, .. } | Want::Marker { ino } | Want::Symlink { ino, .. } => *ino,
        }
    }
}

/// Checks a plain config and writes it into the data dir of the new disk `id`, durably, before
/// the disk's seed. An `s3://` bucket without a region is asked for its own first. The bucket
/// is listed once, so a wrong store or wrong keys are refused before anything is made.
pub async fn create(
    shared: &Shared,
    id: &str,
    config: &Config,
    credentials: Option<&Credentials>,
) -> anyhow::Result<()> {
    let check = check_bucket(shared, config, credentials);
    let mut config = within(shared.listing.time, check).await?;
    config.unlisted = true;

    block_in_place(|| write_config(&config_path(shared, id), &config))
}

/// Checks that the bucket of `config` is one this server may reach and can be listed with
/// `credentials`, and answers the config with the region it found for an `s3://` bucket.
pub async fn check_bucket(
    shared: &Shared,
    config: &Config,
    credentials: Option<&Credentials>,
) -> anyhow::Result<Config> {
    let reach = shared.plain_reach;
    let bucket = connect(config, credentials, reach)?;
    if let Some(host) = config.endpoint.as_deref().and_then(|endpoint| {
        url::Url::parse(endpoint)
            .ok()?
            .host_str()
            .map(str::to_string)
    }) && !reach.private
    {
        PublicOnly::addresses(host.trim_matches(['[', ']']))
            .await
            .map_err(|error| anyhow::anyhow!("{error}"))?;
    }
    let mut config = config.clone();
    config.bucket_region = None;
    let bucket = match config.store.starts_with("s3://") && config.region.is_none() {
        true => {
            config.bucket_region = bucket_region(&config, credentials, reach)
                .await
                .map_err(|error| anyhow::anyhow!(bucket.scrub(format!("{error:#}"))))?;
            connect(&config, credentials, reach)?
        }
        false => bucket,
    };
    if let Err(error) = bucket.store.list_with_delimiter(None).await {
        let how = match config.anonymous {
            true => "without credentials",
            false => "with these credentials",
        };
        bail!("the bucket cannot be listed {how}: {}", bucket.scrub(error));
    }

    Ok(config)
}

/// Refuses `exclude` unless each entry is a key prefix below the store that ends in `/`, made of
/// names a path may hold, and `patterns` unless there are few and `exclude::is_pattern` takes each.
pub fn check_exclude(exclude: &[String], patterns: &[String]) -> Result<(), Refusal> {
    let many = patterns.len() > MAX_EXCLUDE_PATTERNS;
    if many
        || !patterns
            .iter()
            .all(|pattern| pattern.len() <= MAX_KEY_BYTES && is_pattern(pattern))
    {
        return Err(Refusal::new(
            libc::EINVAL,
            "exclude_patterns holds up to 16 prefixes such as */tmp-[0-9a-f]{8}/: in a name * stands for any characters, [a-f] for one of a set, {8} for eight of what is before it",
        ));
    }
    let bad = |prefix: &String| {
        let names = prefix.strip_suffix('/').map(key_names);
        prefix.len() > MAX_KEY_BYTES || !matches!(names, Some(Ok(_)))
    };
    match exclude.iter().any(bad) {
        true => Err(Refusal::new(
            libc::EINVAL,
            "exclude holds key prefixes such as dir/ or dir/sub/",
        )),
        false => Ok(()),
    }
}

/// True when disk `id` is a plain disk in this data dir.
pub fn is_plain(shared: &Shared, id: &str) -> bool {
    config_path(shared, id).exists()
}

/// The store a plain disk keeps its own log and checkpoints in: a directory of its data dir.
pub fn local_store(
    shared: &Shared,
    id: &str,
) -> anyhow::Result<(Arc<dyn ObjectStore>, Option<PathBuf>)> {
    let root = shared.cache.disk_dir(id).join("local");

    store::open(&format!("file://{}", root.display()), None)
}

/// The mirror of one plain disk, until the disk closes. While credentials are missing or
/// expired it waits for new ones; nothing leaves the data dir meanwhile.
pub async fn run(disk: Arc<Disk>) {
    let Some(plain) = &disk.plain else {
        return;
    };
    let mut dirty = HashMap::new();
    let mut backoff = MIN_BACKOFF;
    let mut paused: Option<&'static str> = None;
    let mut first = true;
    loop {
        if disk.stopped() {
            return;
        }
        let mut failed = false;
        let wait = match plain.bucket() {
            Err("missing") if first => MAX_BACKOFF,
            Err(why) => {
                if plain.backlog() > 0 {
                    plain.line.failed();
                }
                if paused != Some(why) {
                    eprintln!(
                        "file-system: disk {}: bucket uploads are paused: credentials are {why}",
                        disk.id
                    );
                    paused = Some(why);
                }
                MAX_BACKOFF
            }
            Ok(bucket) => {
                if paused.take().is_some() {
                    eprintln!("file-system: disk {}: bucket uploads go on", disk.id);
                }
                match plain.step(&disk, &bucket, &mut dirty).await {
                    Ok(None) => {
                        backoff = MIN_BACKOFF;
                        continue;
                    }
                    Ok(Some(wait)) => {
                        backoff = MIN_BACKOFF;
                        wait
                    }
                    Err(error) => {
                        let error = bucket.scrub(format!("{error:#}"));
                        eprintln!("file-system: disk {}: bucket mirror: {error}", disk.id);
                        failed = true;
                        let wait = backoff;
                        backoff = (backoff * 2).min(MAX_BACKOFF);
                        wait
                    }
                }
            }
        };
        first = false;
        let kicked = tokio::select! {
            _ = plain.kick.notified() => true,
            _ = tokio::time::sleep(wait) => false,
        };
        if kicked && (failed || !plain.hurry.load(Ordering::SeqCst)) {
            tokio::time::sleep(SETTLE).await;
        }
    }
}

fn arrival_key(arrival: &Arrival) -> &str {
    match arrival {
        Arrival::Arrived(key, _) | Arrival::Gone(key) => key,
    }
}

/// Adds to `ops` what brings the tree in line with one arrival, applying each op to `table` as
/// it goes. A conflict with the tree is an error, and the caller drops what was added.
///
/// When the entry at the key changed too since the bucket last had it, the newer of the two takes
/// the name and the other stays beside it (`conflict_name`), which this answers: neither goes
/// without a word. An entry that lost bytes with the object it still read from never takes it.
///
/// At a key this server was uploading to when it last stopped, an entry changed since that upload wins:
/// the object is recorded as that upload, which the next round replaces or deletes, and files
/// that read the object it replaced read the same bytes from it.
fn arrival_ops(
    table: &mut Table,
    arrival: &Arrival,
    now: i64,
    ops: &mut Vec<LogOp>,
) -> Result<Option<String>, Refusal> {
    let (key, found) = match arrival {
        Arrival::Gone(key) => return gone_ops(table, key, ops).map(|()| None),
        Arrival::Arrived(key, found) => (key, found),
    };
    let names = key_names(key.trim_end_matches('/'))?;
    if let Some(ours) = upload_outrun(table, key, &names, found) {
        ours.into_iter().try_for_each(|op| emit(table, ops, op))?;
        return Ok(None);
    }
    let (name, parents) = names
        .split_last()
        .ok_or_else(|| Refusal::new(libc::EINVAL, "the key names the prefix itself"))?;
    let parent = make_dirs(table, parents, now, ops)?;
    let local = table.dir(parent)?.get(name).copied();
    let root = root_owner(table)?;
    let local_kind = local.and_then(|ino| table.attr(ino)).map(|attr| attr.kind);
    let (etag, modified_ns, kind, target) = match found {
        Found::Marker => {
            match local_kind {
                None => {
                    let owner = Owner {
                        mode: 0o777 & root.mode,
                        ..root
                    };
                    let mkdir =
                        create_op(parent, name, table.next_ino, Kind::Dir, owner, None, now);
                    emit(table, ops, mkdir)?;
                }
                Some(Kind::Dir) => {}
                Some(_) => return Err(Refusal::new(libc::EEXIST, "a file has that name")),
            }
            let stored = PlainOp::Stored {
                key: key.clone(),
                object: Stored {
                    etag: None,
                    tag: None,
                },
            };
            return emit(table, ops, LogOp::Plain(stored)).map(|()| None);
        }
        Found::File {
            etag, modified_ns, ..
        } => (etag, *modified_ns, Kind::File, None),
        Found::Symlink {
            etag,
            modified_ns,
            target,
        } => (etag, *modified_ns, Kind::Symlink, Some(target.clone())),
    };
    let stored = Stored {
        etag: etag.clone(),
        tag: target.as_deref().map(symlink_tag),
    };
    if local_kind == Some(Kind::Dir) {
        return Err(Refusal::new(libc::EISDIR, "a directory has that name"));
    }
    let behind =
        local.filter(|ino| want_of(table, *ino).is_some_and(|want| !clean(table, key, &want)));
    let attr = behind.and_then(|ino| table.attr(ino));
    let changed_ns = attr.as_ref().map_or(0, |attr| attr.ctime_ns);
    let whole = |ino: Ino| {
        source_of(table, ino).is_none_or(|source| source.key != *key || source.etag == *etag)
    };
    let keep_local = behind.is_some_and(|ino| changed_ns > modified_ns && whole(ino));
    let both = behind.is_some_and(|ino| !is_upload(table, key, ino, found));
    let empty = match keep_local {
        true => matches!(found, Found::File { size: 0, .. }),
        false => attr.is_some_and(|attr| attr.size == 0),
    };
    let lost_ns = if keep_local { modified_ns } else { changed_ns };
    let beside = match both && !empty {
        true => Some(conflict_name(table, parent, name, lost_ns)?),
        false => None,
    };
    let (name, local) = match &beside {
        None => (name, local),
        Some(aside) if keep_local => (aside, None),
        Some(aside) => {
            let rename = Op::Rename {
                parent: parent,
                name: name.clone(),
                new_parent: parent,
                new_name: aside.clone(),
            };
            emit(table, ops, LogOp::Change(rename))?;
            (name, None)
        }
    };
    let ino = match (local, local_kind) {
        (Some(_), _) if keep_local => None,
        (Some(ino), Some(Kind::File)) if kind == Kind::File => {
            let mtime = Op::SetAttr {
                ino: ino,
                mode: None,
                uid: None,
                gid: None,
                size: None,
                atime_ns: None,
                mtime_ns: Some(modified_ns),
            };
            emit(table, ops, LogOp::Change(mtime))?;
            Some(ino)
        }
        (local, _) => {
            if local.is_some() {
                let unlink = Op::Unlink {
                    parent: parent,
                    name: name.clone(),
                };
                emit(table, ops, LogOp::Change(unlink))?;
            }
            let owner = Owner {
                mode: match kind {
                    Kind::Symlink => 0o777,
                    _ => 0o666 & root.mode,
                },
                ..root
            };
            let ino = table.next_ino;
            let made = create_op(parent, name, ino, kind, owner, target, modified_ns);
            emit(table, ops, made)?;
            Some(ino)
        }
    };
    if let (Some(ino), Found::File { size, .. }) = (ino, found) {
        let source = PlainOp::Source {
            ino: ino,
            source: Source {
                key: key.clone(),
                etag: etag.clone(),
            },
            size: *size,
            tag: None,
        };
        emit(table, ops, LogOp::Plain(source))?;
    }
    let stored = PlainOp::Stored {
        key: key.clone(),
        object: stored,
    };
    emit(table, ops, LogOp::Plain(stored))?;

    Ok(beside.map(|aside| join(parents, &aside)))
}

/// The signing key of `keys`, for object_store and for the requests it cannot make.
fn aws_credential(keys: &Credentials) -> AwsCredential {
    AwsCredential {
        key_id: keys.access_key_id.clone(),
        secret_key: keys.secret_access_key.clone(),
        token: keys.session_token.clone(),
    }
}

/// An `az://account/container/prefix` store, with the account key or an app's client secret,
/// or anonymous with neither. `endpoint` replaces `https://<account>.blob.core.windows.net`.
fn azure_store(
    config: &Config,
    url: &url::Url,
    keys: Option<&Credentials>,
    reach: Reach,
) -> anyhow::Result<Arc<dyn ObjectStore>> {
    let account = url
        .host_str()
        .context("the store names no storage account")?;
    let path = url.path().trim_matches('/');
    let (container, prefix) = path.split_once('/').unwrap_or((path, ""));
    if container.is_empty() {
        bail!("the store names no container: use az://account/container/prefix");
    }
    let mut connector = connector(config, reach)?;
    if let Some(key) = keys.and_then(|keys| keys.account_key.as_deref()) {
        connector.account = Some(Account {
            name: account.to_string(),
            key: AzureAccessKey::try_new(key)?,
        });
    }
    let mut builder = MicrosoftAzureBuilder::new()
        .with_client_options(ClientOptions::new().with_allow_http(takes_http(config)))
        .with_http_connector(connector)
        .with_account(account)
        .with_container_name(container);
    if let Some(endpoint) = &config.endpoint {
        builder = builder.with_endpoint(endpoint.clone());
    }
    builder = match keys {
        None => {
            let nobody = AzureCredential::BearerToken(String::new());
            builder
                .with_skip_signature(true)
                .with_credentials(Arc::new(StaticCredentialProvider::new(nobody)))
        }
        Some(Credentials {
            account_key: Some(key),
            ..
        }) => builder
            .with_access_key(key)
            .with_credential_type("access_key"),
        Some(Credentials {
            tenant_id: Some(tenant),
            client_id: Some(client),
            client_secret: Some(secret),
            ..
        }) => builder
            .with_client_secret_authorization(client, secret, tenant)
            .with_credential_type("client_secret"),
        Some(_) => bail!(
            "an az:// store needs an account_key, or a tenant_id, client_id and client_secret"
        ),
    };

    prefixed(Arc::new(builder.build()?), prefix)
}

/// True when `key` has to be written to hold `want`, and can be.
fn behind(table: &Table, key: &str, want: &Want) -> bool {
    !clean(table, key, want) && !stranded(table, want.ino())
}

/// Bytes of the files in `wants` that the bucket does not hold as the tree has them.
fn behind_bytes(table: &Table, wants: &BTreeMap<String, Want>) -> u64 {
    let behind = wants.iter().filter(|(key, want)| behind(table, key, want));
    let sizes = behind.filter_map(|(_, want)| match (want, table.inodes.get(&want.ino())) {
        (Want::File { .. }, Some(inode)) => match &inode.body {
            Body::File { size, .. } => Some(*size),
            _ => None,
        },
        _ => None,
    });

    sizes.sum()
}

/// Commits plain bookkeeping that leaves the tree as it is, so it needs no lease.
fn bookkeep(disk: &Disk, ops: Vec<LogOp>) -> anyhow::Result<()> {
    block_in_place(|| disk.commit(false, None, None, |_, _| Ok(Change::Ops(ops, Vec::new()))))
        .map_err(refused)?;

    Ok(())
}

/// Refuses the ids of an Azure app that are none: they become part of the token request.
fn check_app(credentials: Option<&Credentials>) -> anyhow::Result<()> {
    let tenant = credentials.and_then(|keys| keys.tenant_id.as_deref());
    let client = credentials.and_then(|keys| keys.client_id.as_deref());
    let is_tenant = |id: &str| {
        let plain = |byte: u8| byte.is_ascii_alphanumeric() || b".-".contains(&byte);
        (1..=128).contains(&id.len())
            && id.bytes().all(plain)
            && !id.starts_with('.')
            && !id.contains("..")
    };
    let is_uuid = |id: &str| {
        let parts = id.split('-').map(str::len);
        let hex = |byte: u8| byte.is_ascii_hexdigit() || byte == b'-';
        parts.eq([8, 4, 4, 4, 12]) && id.bytes().all(hex)
    };
    match () {
        _ if tenant.is_some_and(|id| !is_tenant(id)) => {
            Err(BadConfig("tenant_id is no tenant id or domain".to_string()).into())
        }
        _ if client.is_some_and(|id| !is_uuid(id)) => {
            Err(BadConfig("client_id is no UUID".to_string()).into())
        }
        _ => Ok(()),
    }
}

/// Refuses a region or a name in the store that is none: they become part of URLs and hosts.
fn check_names(config: &Config, url: &url::Url) -> anyhow::Result<()> {
    let bad = |what: &str| Err(BadConfig(what.to_string()).into());
    if config
        .region
        .as_deref()
        .is_some_and(|region| !is_region(region))
    {
        return bad("region is 1 to 32 of a-z, 0-9 and -");
    }
    let host = url.host_str().unwrap_or_default();
    let container = url.path().trim_matches('/').split('/').next();
    let container = container.unwrap_or_default();
    match url.scheme() {
        "s3" if !is_bucket(host, 63) => bad("the store names no valid bucket"),
        "gs" if !is_bucket(host, 222) => bad("the store names no valid bucket"),
        "az" if !is_bucket(host, 24) || !host.bytes().all(|byte| byte.is_ascii_alphanumeric()) => {
            bad("the store names no valid storage account")
        }
        "az" if !is_bucket(container.trim_start_matches('$'), 63) => {
            bad("the store names no valid container: use az://account/container/prefix")
        }
        _ => Ok(()),
    }
}

/// True for a bucket name: 3 to `most` of `a-z 0-9 . _ -`, a letter or digit at both ends and no
/// two dots in a row.
fn is_bucket(name: &str, most: usize) -> bool {
    let plain = |byte: u8| byte.is_ascii_lowercase() || byte.is_ascii_digit();
    let bytes = name.as_bytes();

    (3..=most).contains(&bytes.len())
        && bytes
            .iter()
            .all(|byte| plain(*byte) || b"._-".contains(byte))
        && [bytes[0], bytes[bytes.len() - 1]].into_iter().all(plain)
        && !name.contains("..")
}

/// True for a region: 1 to 32 of `a-z 0-9 -`.
fn is_region(region: &str) -> bool {
    (1..=32).contains(&region.len())
        && region
            .bytes()
            .all(|byte| byte.is_ascii_lowercase() || byte.is_ascii_digit() || byte == b'-')
}

/// The region an `s3://` bucket names in `x-amz-bucket-region` when asked with a HEAD, signed
/// for the default region when there are keys. None when it names none, as some S3-compatible
/// stores do.
async fn bucket_region(
    config: &Config,
    credentials: Option<&Credentials>,
    reach: Reach,
) -> anyhow::Result<Option<String>> {
    let url = url::Url::parse(&config.store).context("the store is not a URL")?;
    let name = url.host_str().context("the store names no bucket")?;
    let base = match &config.endpoint {
        Some(endpoint) => format!("{}/{name}", endpoint.trim_end_matches('/')),
        None => format!("https://s3.amazonaws.com/{name}"),
    };
    let mut request = axum::http::Request::builder()
        .method(Method::HEAD)
        .uri(base)
        .header(axum::http::header::CONTENT_LENGTH, 0)
        .body(HttpRequestBody::from(Vec::new()))?;
    if let Some(keys) = credentials.filter(|_| !config.anonymous) {
        AwsAuthorizer::new(&aws_credential(keys), "s3", DEFAULT_REGION)
            .try_authorize(&mut request, None)?;
    }
    let client = connector(config, reach)?.connect(&ClientOptions::new())?;
    let response = client.execute(request).await?;
    let region = response
        .headers()
        .get("x-amz-bucket-region")
        .and_then(|value| value.to_str().ok())
        .filter(|region| is_region(region));

    Ok(region.map(str::to_string))
}

/// True when the bucket holds `want` at `key` as the tree has it now. A file is in the bucket
/// when this server wrote its content there, or when it reads all of its bytes from that very
/// object.
fn clean(table: &Table, key: &str, want: &Want) -> bool {
    let Some(stored) = table.objects.get(key) else {
        return false;
    };
    match (want, table.inodes.get(&want.ino()).map(|inode| &inode.body)) {
        (
            Want::File { .. },
            Some(Body::File {
                extents,
                size,
                source,
            }),
        ) => {
            let tag = table::file_tag(extents, *size, source.as_deref());
            let reads_it = source
                .as_deref()
                .is_some_and(|source| source.key == key && source.etag == stored.etag);

            stored.tag == Some(tag) || (whole_object(extents, *size) && reads_it)
        }
        (Want::Symlink { target, .. }, _) => stored.tag == Some(symlink_tag(target)),
        (Want::Marker { .. }, _) => true,
        _ => false,
    }
}

/// A free name in `parent` for what lost `name` to another change: `<name>.conflict-<UTC time of
/// the change that lost>`, the name cut to fit.
fn conflict_name(
    table: &Table,
    parent: Ino,
    name: &[u8],
    changed_ns: i64,
) -> Result<Vec<u8>, Refusal> {
    let entries = table.dir(parent)?;
    let time = chrono::DateTime::from_timestamp_nanos(changed_ns).format("%Y%m%dT%H%M%SZ");
    let name = String::from_utf8_lossy(name);
    let named = |try_: usize| {
        let suffix = match try_ {
            0 => format!(".conflict-{time}"),
            _ => format!(".conflict-{time}-{try_}"),
        };
        let mut stem = name.to_string();
        while stem.len() + suffix.len() > table::MAX_NAME_BYTES {
            stem.pop();
        }

        (stem + &suffix).into_bytes()
    };
    let mut names = (0..).map(named);

    names
        .find(|name| !entries.contains_key(name))
        .ok_or_else(|| Refusal::new(libc::EEXIST, "every conflict name is taken"))
}

/// How a bucket client connects: plain HTTP only to an `http://` endpoint and, unless
/// `reach.private`, public addresses only.
fn connector(config: &Config, reach: Reach) -> anyhow::Result<NoRedirects> {
    if let Some(endpoint) = config.endpoint.as_deref().filter(|_| !reach.private) {
        refuse_private_literal(endpoint)?;
    }

    Ok(NoRedirects {
        account: None,
        bare_too: dialect(config).1 == StoreChecks::default(),
        http: takes_http(config),
        private: reach.private,
    })
}

/// What the store of `config` calls its conditions, and which writes its documentation says it checks
/// itself. Another S3-compatible store than AWS and R2 may check a condition, refuse it or, as MinIO does
/// for a copy and a delete, ignore it without a word, so nothing is promised for one.
fn dialect(config: &Config) -> (Dialect, StoreChecks) {
    let all = StoreChecks {
        put: true,
        large_put: true,
        copy: true,
        delete: true,
    };
    let endpoint = config.endpoint.as_deref().map(url::Url::parse);
    let host = endpoint.map(|url| url.ok()?.host_str().map(str::to_string));
    let is_at = |domain: &str| {
        host.as_ref()
            .is_some_and(|host| host.as_ref().is_some_and(|host| host.ends_with(domain)))
    };
    match config.store.split("://").next() {
        Some("s3") if host.is_none() || is_at(".amazonaws.com") => (Dialect::Http, all),
        Some("s3") if is_at(".r2.cloudflarestorage.com") => (
            Dialect::R2,
            StoreChecks {
                delete: false,
                ..all
            },
        ),
        Some("s3") if is_at("storage.googleapis.com") => (Dialect::Bare, StoreChecks::default()),
        Some("s3") => (Dialect::Http, StoreChecks::default()),
        // A multipart upload of its XML API takes no preconditions.
        Some("gs") => (
            Dialect::Gcs,
            StoreChecks {
                large_put: false,
                ..all
            },
        ),
        Some("az") => (Dialect::Http, all),
        _ => (Dialect::Bare, StoreChecks::default()),
    }
}

/// Commits `op` with `data` to file `ino` while it still has ctime `ctime_ns`, checked under the
/// commit lock. Returns the ctime it has after; None when someone else changed it first.
async fn commit_unchanged(
    disk: &Disk,
    ino: Ino,
    ctime_ns: i64,
    op: LogOp,
    data: &[&[u8]],
) -> anyhow::Result<Option<i64>> {
    let changed = AtomicBool::new(false);
    let id = disk.last_commit(BUCKET_WRITER) + 1;
    let committed = disk
        .commit_shared(Some((BUCKET_WRITER, id)), |table| {
            if table
                .inodes
                .get(&ino)
                .is_none_or(|inode| inode.ctime_ns != ctime_ns)
            {
                changed.store(true, Ordering::SeqCst);
                return Err(Refusal::new(libc::ESTALE, "the file changed"));
            }
            Ok(Change::Ops(vec![op.clone()], data.to_vec()))
        })
        .await;

    match committed {
        Ok(committed) => Ok(Some(committed.time_ns)),
        Err(_) if changed.load(Ordering::SeqCst) => Ok(None),
        Err(refusal) => Err(refused(refusal)),
    }
}

fn config_path(shared: &Shared, id: &str) -> PathBuf {
    shared.cache.disk_dir(id).join(CONFIG_FILE)
}

/// A client for the bucket of `config`. A bucket needs credentials unless it is anonymous or
/// `file://`, and gets only those: nothing comes from the server's environment. `reach` says
/// which buckets are allowed.
fn connect(
    config: &Config,
    credentials: Option<&Credentials>,
    reach: Reach,
) -> anyhow::Result<Bucket> {
    let url = url::Url::parse(&config.store).context("the store is not a URL")?;
    let expires_at = credentials.and_then(|credentials| credentials.expires_at);
    let secrets = credentials.map_or_else(Vec::new, Credentials::secrets);
    check_names(config, &url)?;
    check_app(credentials)?;
    if config.anonymous && credentials.is_some() {
        bail!("an anonymous bucket takes no credentials");
    }
    let keys = match (url.scheme(), credentials, config.anonymous) {
        ("file", ..) | (_, _, true) => None,
        (scheme, None, false) => bail!("a {scheme}:// store needs credentials"),
        (_, Some(keys), false) => Some(keys),
    };
    let built: anyhow::Result<(Arc<dyn ObjectStore>, Option<Signer>)> = match url.scheme() {
        "file" if !reach.file => {
            bail!(
                "this server takes no file:// bucket for a plain disk: start it with --allow-file-plain"
            )
        }
        "file" => {
            std::fs::create_dir_all(url.path())?;
            let root = std::fs::canonicalize(url.path())?;
            Ok((Arc::new(store::folder(&root)?), None))
        }
        "s3" => s3_store(config, &url, keys, reach),
        "gs" => gcs_store(config, &url, keys, reach).map(|store| (store, None)),
        "az" => azure_store(config, &url, keys, reach).map(|store| (store, None)),
        other => {
            bail!(
                "store scheme {other} is not supported for a plain disk: use s3://, gs://, az:// or file://"
            )
        }
    };
    let (store, signer) =
        built.map_err(|error| anyhow::anyhow!(scrub(&secrets, format!("{error:#}"))))?;

    let (dialect, checks) = dialect(config);
    let conditions = match url.scheme() {
        "s3" if checks.put => Conditions::Etag,
        "gs" | "az" => Conditions::Head,
        _ => Conditions::No,
    };

    Ok(Bucket {
        store: store,
        conditions: conditions,
        dialect: dialect,
        expires_at: expires_at,
        rejected: Arc::new(AtomicBool::new(false)),
        secrets: Arc::new(Zeroizing::new(secrets)),
        signer: signer,
        metadata: url.scheme() != "file",
    })
}

/// Puts `source`'s object at `to` with a copy inside the bucket, after checking it is still the
/// object the file reads. Returns the new object; None when it is too large for one copy.
/// `known` is what the bucket is to hold at `to` until then.
async fn copy(
    bucket: &Bucket,
    source: &Source,
    to: &Path,
    known: Option<&Stored>,
) -> anyhow::Result<Option<ObjectMeta>> {
    let from = object_path(&source.key)?;
    let current = bucket.store.head(&from).await?;
    if !same_etag(&current.e_tag, &source.etag) {
        return Err(Moved(source.key.clone()).into());
    }
    if current.size > MAX_COPY_BYTES {
        return Ok(None);
    }
    let there = unmoved(bucket, to, known).await?;
    let condition = bucket.condition(there.as_ref().map(|there| &there.meta), true);
    let refused = match on(condition, bucket.store.copy(&from, to)).await {
        Ok(()) => false,
        Err(error) if is_refused(&error) => true,
        Err(error) => return Err(error.into()),
    };
    match bucket.store.head(to).await {
        // A copy whose answer got lost is refused when it is sent again, and is the one there.
        Ok(made) if !refused || same_etag(&made.e_tag, &source.etag) => Ok(Some(made)),
        Err(error) if !refused => Err(error.into()),
        _ => Err(Moved(to.to_string()).into()),
    }
}

/// True when a store did not write because its condition does not hold.
fn is_refused(error: &object_store::Error) -> bool {
    matches!(
        error,
        object_store::Error::Precondition { .. }
            | object_store::Error::AlreadyExists { .. }
            | object_store::Error::NotModified { .. }
    )
}

/// Does `write`, which sends one request that matters, on `condition` when there is one.
async fn on<T>(condition: Option<(HeaderName, HeaderValue)>, write: impl Future<Output = T>) -> T {
    match condition {
        Some(condition) => CONDITION.scope(condition, write).await,
        None => write.await,
    }
}

/// The op that makes a file, directory or symlink for an object of the bucket.
fn create_op(
    parent: Ino,
    name: &[u8],
    ino: Ino,
    kind: Kind,
    owner: Owner,
    target: Option<Vec<u8>>,
    mtime_ns: i64,
) -> LogOp {
    LogOp::Change(Op::Create {
        parent: parent,
        name: name.to_vec(),
        ino: ino,
        kind: kind,
        mode: owner.mode,
        uid: owner.uid,
        gid: owner.gid,
        target: target,
        mtime_ns: mtime_ns,
    })
}

/// Deletes `key`, where the bucket is to hold `known`, from the bucket and forgets it.
async fn delete(
    disk: &Disk,
    bucket: &Bucket,
    key: &str,
    known: Option<&Stored>,
) -> anyhow::Result<()> {
    match (key.ends_with('/'), &bucket.signer) {
        (true, Some(signer)) => signer.send(Method::DELETE, key).await?,
        (true, None) => bail!("this bucket cannot hold directory objects"),
        (false, _) => {
            let path = object_path(key)?;
            let found = bucket.store.head(&path).await;
            let found = match bucket.or_absent(&path, found).await {
                Ok(found) if !is_known(&found, known) => return Err(Moved(key.to_string()).into()),
                Ok(found) => Some(found),
                Err(object_store::Error::NotFound { .. }) => None,
                Err(error) => return Err(error.into()),
            };
            if let Some(found) = found {
                let condition = bucket.condition(Some(&found), false);
                match &bucket.signer {
                    Some(signer) => on(condition, signer.send(Method::DELETE, key)).await?,
                    None => match on(condition, bucket.store.delete(&path)).await {
                        Ok(()) | Err(object_store::Error::NotFound { .. }) => {}
                        Err(error) if is_refused(&error) => {
                            return Err(Moved(key.to_string()).into());
                        }
                        Err(error) => return Err(error.into()),
                    },
                }
            }
        }
    }

    bookkeep(
        disk,
        vec![LogOp::Plain(PlainOp::Forgot {
            key: key.to_string(),
        })],
    )
}

/// What the bucket should hold for `table`, by key. Names that cannot be object keys are left
/// out and returned with the reason, for the log, as files are that lost a part (`stranded`).
fn desired(
    table: &Table,
    markers: bool,
    prefixes: &Prefixes,
) -> (BTreeMap<String, Want>, Vec<(String, String)>) {
    let mut wants = BTreeMap::new();
    let mut skipped = Vec::new();
    let mut primaries = HashSet::new();
    let mut stack = vec![(ROOT_INO, String::new())];
    while let Some((dir, prefix)) = stack.pop() {
        let Ok(entries) = table.dir(dir) else {
            continue;
        };
        if markers && dir != ROOT_INO && entries.is_empty() {
            wants.insert(format!("{prefix}/"), Want::Marker { ino: dir });
        }
        for (name, ino) in entries {
            let key = key_below(&prefix, name);
            if let Some(why) = unfit(name, &key) {
                skipped.push((key, why.to_string()));
                continue;
            }
            if prefixes.hides(&key) {
                continue;
            }
            match table.inodes.get(ino).map(|inode| &inode.body) {
                Some(Body::Dir { .. }) => stack.push((*ino, key)),
                Some(Body::File { .. }) => {
                    if stranded(table, *ino) {
                        let why = "another tool replaced the object part of it was in";
                        skipped.push((key.clone(), why.to_string()));
                    }
                    let primary = primaries.insert(*ino);
                    wants.insert(
                        key,
                        Want::File {
                            ino: *ino,
                            primary: primary,
                        },
                    );
                }
                Some(Body::Symlink { target }) => {
                    let link = Want::Symlink {
                        ino: *ino,
                        target: target.clone(),
                    };
                    wants.insert(key, link);
                }
                Some(Body::Fifo | Body::Socket | Body::Whiteout) | None => {}
            }
        }
    }

    (wants, skipped)
}

/// Applies `op` to `table` and adds it to `ops`.
fn emit(table: &mut Table, ops: &mut Vec<LogOp>, op: LogOp) -> Result<(), Refusal> {
    let place = Place {
        time_ns: now_ns(),
        obj: 0,
        data_base: 0,
    };
    table.apply(&op, &place)?;
    ops.push(op);

    Ok(())
}

/// Percent-encodes a key for a request URL the way S3 signs it: all but `A-Z a-z 0-9 - . _ ~ /`.
fn encode_key(key: &str) -> String {
    key.bytes()
        .map(|byte| match byte {
            b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'-' | b'.' | b'_' | b'~' | b'/' => {
                (byte as char).to_string()
            }
            _ => format!("%{byte:02X}"),
        })
        .collect()
}

fn found_file(meta: &ObjectMeta) -> Found {
    Found::File {
        etag: meta.e_tag.clone(),
        modified_ns: meta.last_modified.timestamp_nanos_opt().unwrap_or(0),
        size: meta.size,
    }
}

/// A `gs://bucket/prefix` store on GCS's own API, with a service account key, or anonymous
/// with none. `endpoint`, or else GCS itself, replaces any base URL the key names.
fn gcs_store(
    config: &Config,
    url: &url::Url,
    keys: Option<&Credentials>,
    reach: Reach,
) -> anyhow::Result<Arc<dyn ObjectStore>> {
    let name = url.host_str().context("the store names no bucket")?;
    let builder = GoogleCloudStorageBuilder::new()
        .with_client_options(ClientOptions::new().with_allow_http(takes_http(config)))
        .with_http_connector(connector(config, reach)?)
        .with_bucket_name(name)
        .with_base_url(config.endpoint.as_deref().unwrap_or(GCS_BASE_URL));
    let builder = match keys {
        None => {
            let nobody = GcpCredential {
                bearer: String::new(),
            };
            builder
                .with_skip_signature(true)
                .with_credentials(Arc::new(StaticCredentialProvider::new(nobody)))
        }
        Some(keys) => builder.with_service_account_key(
            keys.service_account_key
                .as_deref()
                .context("a gs:// store needs a service_account_key")?,
        ),
    };

    prefixed(Arc::new(builder.build()?), url.path().trim_matches('/'))
}

/// Adds to `ops` what follows from `key` leaving the bucket: the entry goes when the tree has
/// it as the bucket had it, and so do the directories above it that it leaves empty and that
/// have no `dir/` object. An entry with changes the bucket has not seen stays and goes up again.
fn gone_ops(table: &mut Table, key: &str, ops: &mut Vec<LogOp>) -> Result<(), Refusal> {
    let mut names = key_names(key.trim_end_matches('/')).unwrap_or_default();
    let found = table.resolve(&names).ok();
    let in_line = found.is_some_and(|ino| match (key.ends_with('/'), want_of(table, ino)) {
        (true, Some(Want::Marker { .. })) => true,
        (false, Some(want @ (Want::File { .. } | Want::Symlink { .. }))) => {
            clean(table, key, &want)
        }
        _ => false,
    });
    let forgot = PlainOp::Forgot {
        key: key.to_string(),
    };
    emit(table, ops, LogOp::Plain(forgot))?;
    if !in_line {
        return Ok(());
    }
    let mut entry = true;
    while let Some(name) = names.pop() {
        let parent = table.resolve(&names)?;
        if !entry {
            let ino = table.resolve(&[names.as_slice(), std::slice::from_ref(&name)].concat())?;
            let empty = table.dir(ino).is_ok_and(|entries| entries.is_empty());
            if !empty
                || table
                    .objects
                    .contains_key(&format!("{}/", join(&names, &name)))
            {
                break;
            }
        }
        let unlink = Op::Unlink {
            parent: parent,
            name: name,
        };
        emit(table, ops, LogOp::Change(unlink))?;
        entry = false;
    }

    Ok(())
}

/// What `import_ops` makes of a listing: the ops, the keys it leaves out with why, and the keys
/// changed on both sides with the path the change that lost is kept at.
struct Imported {
    ops: Vec<LogOp>,
    skipped: Vec<(String, String)>,
    conflicts: Vec<(String, String)>,
}

/// The ops that bring the tree in line with `arrivals`, built against `table`. A key that
/// conflicts with the tree is left out. Each arrival is all or nothing.
fn import_ops(table: &Table, arrivals: &[Arrival], now: i64) -> Imported {
    let mut current = table.clone();
    let mut ops = Vec::new();
    let mut skipped = Vec::new();
    let mut conflicts = Vec::new();
    for arrival in arrivals {
        let mut trial = current.clone();
        let mut added = Vec::new();
        match arrival_ops(&mut trial, arrival, now, &mut added) {
            Ok(aside) => {
                current = trial;
                ops.extend(added);
                conflicts.extend(aside.map(|aside| (arrival_key(arrival).to_string(), aside)));
            }
            Err(refusal) => skipped.push((arrival_key(arrival).to_string(), refusal.message)),
        }
    }

    Imported {
        ops: ops,
        skipped: skipped,
        conflicts: conflicts,
    }
}

/// True when `found` can be the unsettled upload of file `ino` as it is now.
fn is_upload(table: &Table, key: &str, ino: Ino, found: &Found) -> bool {
    let tag = want_of(table, ino).and_then(|want| want_tag(table, &want));
    let size = match found {
        Found::File { size, .. } => *size,
        Found::Symlink { target, .. } => target.len() as u64,
        Found::Marker => return false,
    };

    tag.is_some()
        && table.uploads.get(key).copied() == tag
        && table.attr(ino).is_some_and(|attr| attr.size == size)
}

/// True when `found` is the object `known` names, or `known` cannot tell.
fn is_known(found: &ObjectMeta, known: Option<&Stored>) -> bool {
    known.is_some_and(|known| known.etag.is_none() || same_etag(&found.e_tag, &known.etag))
}

fn join(names: &[Vec<u8>], last: &[u8]) -> String {
    let mut all: Vec<&[u8]> = names.iter().map(Vec::as_slice).collect();
    all.push(last);

    all.iter()
        .map(|name| String::from_utf8_lossy(name))
        .collect::<Vec<_>>()
        .join("/")
}

/// Has what goes up say the content type of the object it replaces, if that had one.
fn keep_type(attributes: &mut Attributes, there: Option<&There>) {
    let had = there.and_then(|there| there.content_type.clone());
    if let Some(had) = had.filter(|had| had.as_ref() != NO_TYPE)
        && attributes.get(&Attribute::ContentType).is_some()
    {
        attributes.insert(Attribute::ContentType, had);
    }
}

/// Copies the object that removed file `ino` still reads into an unlinked file of the data dir
/// and has the file read from that copy, so a write may replace the object.
async fn keep(disk: &Disk, bucket: &Bucket, ino: Ino, source: &Source) -> anyhow::Result<()> {
    let options = GetOptions {
        if_match: source.etag.clone(),
        ..GetOptions::default()
    };
    let path = object_path(&source.key)?;
    let got = bucket.store.get_opts(&path, options).await;
    let got = match bucket.or_absent(&path, got).await {
        Ok(got) => got,
        Err(object_store::Error::Precondition { .. } | object_store::Error::NotFound { .. }) => {
            disk.keep_orphan(ino, source, None);
            return Ok(());
        }
        Err(error) => return Err(error.into()),
    };
    let file = block_in_place(|| disk.scratch_file())?;
    let mut chunks = got.into_stream();
    let mut at = 0;
    while let Some(chunk) = chunks.try_next().await? {
        block_in_place(|| file.write_all_at(&chunk, at))?;
        at += chunk.len() as u64;
    }
    disk.keep_orphan(ino, source, Some(Arc::new(file)));

    Ok(())
}

/// The key of the entry `name` in the directory with key `prefix`, as it is shown.
fn key_below(prefix: &str, name: &[u8]) -> String {
    let name = String::from_utf8_lossy(name);
    match prefix.is_empty() {
        true => name.to_string(),
        false => format!("{prefix}/{name}"),
    }
}

/// Splits a key into names, refusing keys that are no path: empty parts, `.`, `..`.
fn key_names(key: &str) -> Result<Vec<Vec<u8>>, Refusal> {
    key.split('/')
        .map(|part| table::check_name(part.as_bytes()).map(|()| part.as_bytes().to_vec()))
        .collect()
}

/// Replaces bucket extents with local data: reads the file and commits its bytes. Breaks a
/// cycle of files renamed into each other's places, where each object to overwrite is still
/// read by another file of the cycle. Each commit needs the file as the previous one left it;
/// when someone else changed it meanwhile, this stops and the next round plans again.
async fn localize(disk: &Disk, ino: Ino) -> anyhow::Result<()> {
    let (table, _) = disk.head();
    let view = FileView::of(&table, ino).map_err(refused)?;
    let Some(inode) = table.inodes.get(&ino) else {
        return Ok(());
    };
    let (mtime_ns, mut ctime_ns) = (inode.mtime_ns, inode.ctime_ns);
    let mut at = 0;
    while at < view.size {
        let len = (view.size - at).min(PART_BYTES as u64);
        let data = read(disk, &view, at, len).await?;
        if super::fault("pause-localize") {
            tokio::time::sleep(FAULT_PAUSE).await;
        }
        let write = LogOp::Write {
            ino: ino,
            offset: at,
            data_offset: 0,
            len: len,
        };
        let Some(after) = commit_unchanged(disk, ino, ctime_ns, write, &[&data]).await? else {
            return Ok(());
        };
        ctime_ns = after;
        at += len;
    }
    let keep_mtime = LogOp::Change(Op::SetAttr {
        ino: ino,
        mode: None,
        uid: None,
        gid: None,
        size: None,
        atime_ns: None,
        mtime_ns: Some(mtime_ns),
    });
    commit_unchanged(disk, ino, ctime_ns, keep_mtime, &[]).await?;

    Ok(())
}

fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Makes every directory of `names` that is missing and returns the last one.
fn make_dirs(
    table: &mut Table,
    names: &[Vec<u8>],
    now: i64,
    ops: &mut Vec<LogOp>,
) -> Result<Ino, Refusal> {
    let root = root_owner(table)?;
    let owner = Owner {
        mode: 0o777 & root.mode,
        ..root
    };
    let mut dir = ROOT_INO;
    for name in names {
        dir = match table.dir(dir)?.get(name).copied() {
            Some(ino) => ino,
            None => {
                let ino = table.next_ino;
                emit(
                    table,
                    ops,
                    create_op(dir, name, ino, Kind::Dir, owner, None, now),
                )?;
                ino
            }
        };
    }

    Ok(dir)
}

fn now_ns() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |elapsed| elapsed.as_nanos() as i64)
}

/// The object_store path of a key, without the escaping `Path::from` would add, so the object
/// is at exactly `prefix/key`.
pub(super) fn object_path(key: &str) -> anyhow::Result<Path> {
    Ok(Path::parse(key)?)
}

/// The part size for an upload of `size` bytes: `PART_BYTES`, or more in whole MiB so the
/// upload fits in S3's 10,000 parts, up to S3's largest part.
pub(super) fn part_bytes(size: u64) -> u64 {
    let needed = size.div_ceil(MAX_PARTS).next_multiple_of(1 << 20);

    needed.clamp(PART_BYTES as u64, MAX_PART_BYTES)
}

/// Decides what a round does: deletes the objects the tree no longer has and nothing reads,
/// and writes what is behind and due. A write is due when its inode has been quiet for
/// `quiet`, or `MAX_DIRTY` after it first fell behind, or at once with `hurry`. `held` are the
/// removed files that still read a bucket object: such an object is not deleted, and is copied
/// to the data dir before a write replaces it.
fn plan(
    table: &Table,
    wants: &BTreeMap<String, Want>,
    held: &[(Ino, Source)],
    dirty: &mut HashMap<String, i64>,
    quiet: Duration,
    hurry: bool,
    now: i64,
) -> Plan {
    let read_from = sources(table);
    let mut held_at: HashMap<&str, Vec<(Ino, Source)>> = HashMap::new();
    for (ino, source) in held {
        let holders = held_at.entry(source.key.as_str()).or_default();
        holders.push((*ino, source.clone()));
    }
    dirty.retain(|key, _| wants.contains_key(key));
    let deletes = table
        .objects
        .keys()
        .filter(|key| !wants.contains_key(*key) && !read_from.contains_key(*key))
        .filter(|key| !held_at.contains_key(key.as_str()))
        .cloned()
        .collect();
    let mut plan = Plan {
        deletes: deletes,
        writes: Vec::new(),
        blocked: Vec::new(),
        keep: Vec::new(),
        next_due: None,
    };
    for (key, want) in wants {
        if !behind(table, key, want) {
            dirty.remove(key);
            continue;
        }
        let first = *dirty.entry(key.clone()).or_insert(now);
        let changed = table
            .inodes
            .get(&want.ino())
            .map_or(now, |inode| inode.ctime_ns);
        let due = (changed + quiet.as_nanos() as i64).min(first + MAX_DIRTY.as_nanos() as i64);
        if !hurry && due > now {
            plan.next_due = Some(plan.next_due.map_or(due, |next: i64| next.min(due)));
            continue;
        }
        let blockers: Vec<(Ino, Ino)> = read_from
            .get(key)
            .into_iter()
            .flatten()
            .filter(|ino| **ino != want.ino())
            .map(|ino| (want.ino(), *ino))
            .collect();
        match (blockers.is_empty(), held_at.get(key.as_str())) {
            (false, _) => plan.blocked.extend(blockers),
            (true, Some(holders)) => plan.keep.extend(holders.iter().cloned()),
            (true, None) => plan.writes.push((key.clone(), want.clone())),
        }
    }

    plan
}

/// `store` below `prefix`, or `store` itself for an empty prefix.
fn prefixed(store: Arc<dyn ObjectStore>, prefix: &str) -> anyhow::Result<Arc<dyn ObjectStore>> {
    Ok(match prefix.is_empty() {
        true => store,
        false => Arc::new(PrefixStore::new(store, Path::parse(prefix)?)),
    })
}

/// The keys of the empty objects in `empty` that other listed keys lie below.
fn parents_among(empty: &[ObjectMeta], seen: &HashSet<String>) -> HashSet<String> {
    let wanted: HashSet<&str> = empty.iter().map(|meta| meta.location.as_ref()).collect();
    if wanted.is_empty() {
        return HashSet::new();
    }
    let keys = seen
        .iter()
        .map(String::as_str)
        .chain(wanted.iter().copied());

    keys.flat_map(|key| key.match_indices('/').map(move |(at, _)| &key[..at]))
        .filter(|above| wanted.contains(above))
        .map(str::to_string)
        .collect()
}

/// Finds out what a small or empty object is: a symlink, a file, or a `dir/` object. None when
/// it went away meanwhile.
async fn probe(bucket: &Bucket, meta: ObjectMeta) -> anyhow::Result<Option<(String, Found)>> {
    let key = meta.location.as_ref().to_string();
    if meta.size == 0 {
        let marker = format!("{key}/");
        let is_marker = match bucket.store.head(&meta.location).await {
            Ok(_) => false,
            Err(object_store::Error::NotFound { .. }) => true,
            // Some keys hear 403 for what is not there, but not for the `dir/` object.
            Err(object_store::Error::PermissionDenied { .. }) if bucket.holds(&marker).await => {
                true
            }
            Err(error) => return Err(error.into()),
        };

        return Ok(Some(match is_marker {
            true => (marker, Found::Marker),
            false => (key, found_file(&meta)),
        }));
    }
    let got = bucket.store.get(&meta.location).await;
    let got = match bucket.or_absent(&meta.location, got).await {
        Ok(got) => got,
        Err(object_store::Error::NotFound { .. }) => return Ok(None),
        Err(error) => return Err(error.into()),
    };
    let symlink = got
        .attributes
        .get(&Attribute::Metadata(SYMLINK_METADATA.into()))
        .is_some_and(|value| value.as_ref() == "1");
    let etag = got.meta.e_tag.clone();
    let modified_ns = got.meta.last_modified.timestamp_nanos_opt().unwrap_or(0);
    let bytes = got.bytes().await?;
    let found = match symlink && !bytes.is_empty() {
        true => Found::Symlink {
            etag: etag,
            modified_ns: modified_ns,
            target: bytes.to_vec(),
        },
        false => Found::File {
            etag: etag,
            modified_ns: modified_ns,
            size: bytes.len() as u64,
        },
    };

    Ok(Some((key, found)))
}

async fn read(disk: &Disk, view: &FileView, at: u64, len: u64) -> anyhow::Result<Vec<u8>> {
    disk.read_view(view, at, len).await.map_err(refused)
}

fn refused(refusal: Refusal) -> anyhow::Error {
    anyhow::anyhow!(refusal.message)
}

/// Mode and owner of the disk root, which what a listing brings in takes after.
fn root_owner(table: &Table) -> Result<Owner, Refusal> {
    let root = table
        .inodes
        .get(&ROOT_INO)
        .ok_or_else(|| Refusal::new(libc::ENOENT, "the disk has no root"))?;

    Ok(Owner {
        mode: root.mode,
        uid: root.uid,
        gid: root.gid,
    })
}

/// An `s3://bucket/prefix` store and the signer for its `dir/` objects; with no keys an
/// anonymous one, which signs nothing and has no signer. The region is the one given, else the
/// one the bucket named at create, else `DEFAULT_REGION`.
fn s3_store(
    config: &Config,
    url: &url::Url,
    keys: Option<&Credentials>,
    reach: Reach,
) -> anyhow::Result<(Arc<dyn ObjectStore>, Option<Signer>)> {
    let name = url.host_str().context("the store names no bucket")?;
    let prefix = url.path().trim_matches('/').to_string();
    let region = config
        .region
        .as_deref()
        .or(config.bucket_region.as_deref())
        .unwrap_or(DEFAULT_REGION);
    let mut builder = AmazonS3Builder::new()
        .with_client_options(ClientOptions::new().with_allow_http(takes_http(config)))
        .with_http_connector(connector(config, reach)?)
        .with_bucket_name(name)
        .with_region(region);
    if let Some(endpoint) = &config.endpoint {
        builder = builder.with_endpoint(endpoint);
    }
    let Some(keys) = keys else {
        let nobody = AwsCredential {
            key_id: String::new(),
            secret_key: String::new(),
            token: None,
        };
        let builder = builder
            .with_skip_signature(true)
            .with_credentials(Arc::new(StaticCredentialProvider::new(nobody)));
        return Ok((prefixed(Arc::new(builder.build()?), &prefix)?, None));
    };
    if keys.access_key_id.is_empty() || keys.secret_access_key.is_empty() {
        bail!("an s3:// store needs an access_key_id and a secret_access_key");
    }
    builder = builder
        .with_access_key_id(&keys.access_key_id)
        .with_secret_access_key(&keys.secret_access_key);
    if let Some(token) = &keys.session_token {
        builder = builder.with_token(token);
    }
    let store = prefixed(Arc::new(builder.build()?), &prefix)?;
    let base = match &config.endpoint {
        Some(endpoint) => format!("{}/{name}", endpoint.trim_end_matches('/')),
        None => format!("https://s3.{region}.amazonaws.com/{name}"),
    };
    let signer = Signer {
        client: connector(config, reach)?.connect(&ClientOptions::new())?,
        credential: Arc::new(aws_credential(keys)),
        region: region.to_string(),
        base: base,
        prefix: prefix,
    };

    Ok((store, Some(signer)))
}

/// True for an `http://` endpoint, which a request may then go to in the clear.
fn takes_http(config: &Config) -> bool {
    config
        .endpoint
        .as_deref()
        .is_some_and(|endpoint| endpoint.starts_with("http://"))
}

/// True when two etags name the same object version. Azure quotes an etag in some answers
/// and not in others.
fn same_etag(a: &Option<String>, b: &Option<String>) -> bool {
    let bare = |etag: &Option<String>| {
        etag.as_deref()
            .map(|etag| etag.trim_matches('"').to_string())
    };

    bare(a) == bare(b)
}

/// `text` with every value of `secrets` cut out.
fn scrub(secrets: &[String], text: impl std::fmt::Display) -> String {
    let mut text = text.to_string();
    for secret in secrets.iter().filter(|secret| !secret.is_empty()) {
        text = text.replace(secret.as_str(), "[redacted]");
    }

    text
}

fn skipped_entry((key, reason): (String, String)) -> Skipped {
    Skipped {
        key: key,
        reason: reason,
    }
}

/// The files that read bucket bytes, by the key of the object they read them from.
pub(super) fn sources(table: &Table) -> HashMap<String, Vec<Ino>> {
    let mut found: HashMap<String, Vec<Ino>> = HashMap::new();
    for ino in table.inodes.keys() {
        if let Some(source) = source_of(table, *ino) {
            found.entry(source.key.clone()).or_default().push(*ino);
        }
    }

    found
}

/// The object file `ino` still reads bytes from.
fn source_of(table: &Table, ino: Ino) -> Option<&Source> {
    match &table.inodes.get(&ino)?.body {
        Body::File {
            extents,
            source: Some(source),
            ..
        } if extents.extents().any(|extent| extent.disk == BUCKET) => Some(source),
        _ => None,
    }
}

/// True for a file that reads bytes from an object the bucket no longer holds: it cannot go up.
fn stranded(table: &Table, ino: Ino) -> bool {
    source_of(table, ino).is_some_and(|source| replaced(table, source))
}

/// True when the bucket no longer holds the object `source` names, as the server last saw it.
pub fn replaced(table: &Table, source: &Source) -> bool {
    let stored = table.objects.get(&source.key);

    stored.is_none_or(|stored| !same_etag(&stored.etag, &source.etag))
}

/// The tag a symlink object of this server carries in the table, from its target.
fn symlink_tag(target: &[u8]) -> u64 {
    let digest = Sha256::new()
        .chain_update(b"symlink\0")
        .chain_update(target)
        .finalize();

    u64::from_le_bytes(digest[..8].try_into().unwrap_or_default())
}

/// Puts `body` at `path` while the bucket holds `known` there, as closely as its `conditions`
/// allow. An object there with that very content counts as this put, whose answer was lost.
/// Returns the new object's etag.
async fn put(
    bucket: &Bucket,
    path: &Path,
    known: Option<&Stored>,
    body: Bytes,
    mut attributes: Attributes,
) -> anyhow::Result<Option<String>> {
    let mut condition = None;
    let version = match (bucket.conditions, known) {
        (Conditions::Etag, None) => None,
        (Conditions::Etag, Some(known)) => Some(UpdateVersion {
            e_tag: known.etag.clone(),
            version: None,
        }),
        (conditions, _) => {
            let found = unmoved(bucket, path, known).await?;
            keep_type(&mut attributes, found.as_ref());
            let found = found.map(|there| there.meta);
            if matches!(conditions, Conditions::No) {
                condition = bucket.condition(found.as_ref(), false);
            }
            found.map(|found| UpdateVersion {
                e_tag: found.e_tag,
                version: found.version,
            })
        }
    };
    let mode = match (bucket.conditions, version) {
        (Conditions::No, _) => PutMode::Overwrite,
        (_, None) => PutMode::Create,
        (_, Some(version)) if version.e_tag.is_none() => PutMode::Overwrite,
        (_, Some(version)) => PutMode::Update(version),
    };
    let options = PutOptions {
        mode: mode,
        attributes: attributes,
        ..PutOptions::default()
    };
    let sent = bucket.store.put_opts(path, body.clone().into(), options);
    match on(condition, sent).await {
        Ok(put) => return Ok(put.e_tag),
        Err(
            object_store::Error::Precondition { .. }
            | object_store::Error::AlreadyExists { .. }
            | object_store::Error::NotFound { .. },
        ) => {}
        Err(error) => return Err(error.into()),
    }
    let found = bucket.store.get(path).await;
    match bucket.or_absent(path, found).await {
        Ok(found) if found.meta.size == body.len() as u64 => {
            let etag = found.meta.e_tag.clone();
            match found.bytes().await? == body {
                true => Ok(etag),
                false => Err(Moved(path.to_string()).into()),
            }
        }
        Ok(_) | Err(object_store::Error::NotFound { .. }) => Err(Moved(path.to_string()).into()),
        Err(error) => Err(error.into()),
    }
}

/// An object that a write is about to replace, with its content type.
struct There {
    meta: ObjectMeta,
    content_type: Option<AttributeValue>,
}

/// The object at `path`, None for none. `Moved` when it is not `known`.
async fn unmoved(
    bucket: &Bucket,
    path: &Path,
    known: Option<&Stored>,
) -> anyhow::Result<Option<There>> {
    let look = GetOptions {
        head: true,
        ..GetOptions::default()
    };
    let found = bucket.store.get_opts(path, look).await;
    match (bucket.or_absent(path, found).await, known) {
        (Ok(found), Some(_)) if is_known(&found.meta, known) => Ok(Some(There {
            content_type: found.attributes.get(&Attribute::ContentType).cloned(),
            meta: found.meta,
        })),
        (Err(object_store::Error::NotFound { .. }), None) => Ok(None),
        (Ok(_) | Err(object_store::Error::NotFound { .. }), _) => {
            Err(Moved(path.to_string()).into())
        }
        (Err(error), _) => Err(error.into()),
    }
}

/// Puts the whole content of a file, as `view` has it, at `path`, where the bucket is to hold
/// `known` until then. Large files go up in parts of `part_bytes`, read `PART_BYTES` at a time,
/// with at most `UPLOAD_BUFFER_BYTES` of parts in flight; the object appears only when the last
/// part is in, right after a last look at `known`. A failed upload is aborted, so its parts do
/// not linger. The object says what its name makes of it, or what the one it replaces said when the
/// server looked at that. Returns the new object's etag.
async fn upload(
    disk: &Disk,
    bucket: &Bucket,
    path: &Path,
    view: &FileView,
    known: Option<&Stored>,
) -> anyhow::Result<Option<String>> {
    let mut attributes = Attributes::new();
    if bucket.metadata {
        let content_type = super::s3::type_of(path.as_ref());
        attributes.insert(Attribute::ContentType, content_type.into());
    }
    if view.size <= SINGLE_PUT_BYTES {
        let data = read(disk, view, 0, view.size).await?;
        return put(bucket, path, known, data.into(), attributes).await;
    }
    let part = part_bytes(view.size);
    let in_flight = (UPLOAD_BUFFER_BYTES / part).max(1) as usize;
    let there = unmoved(bucket, path, known).await?;
    keep_type(&mut attributes, there.as_ref());
    let options = PutMultipartOptions {
        attributes: attributes,
        ..PutMultipartOptions::default()
    };
    let parts = bucket.store.put_multipart_opts(path, options).await?;
    let mut writer = WriteMultipart::new_with_chunk_size(parts, part as usize);
    let mut at = 0;
    while at < view.size {
        let len = (view.size - at).min(PART_BYTES as u64);
        let data = match read(disk, view, at, len).await {
            Ok(data) => writer
                .wait_for_capacity(in_flight)
                .await
                .map(|()| data)
                .map_err(anyhow::Error::from),
            Err(error) => Err(error),
        };
        let data = match data {
            Ok(data) => data,
            Err(error) => {
                let _ = writer.abort().await;
                return Err(error);
            }
        };
        writer.put(Bytes::from(data));
        at += len;
        if at >= part && super::fault("crash-mid-multipart") {
            writer.wait_for_capacity(0).await?;
            std::process::abort();
        }
    }

    if let Err(error) = writer.wait_for_capacity(0).await {
        let _ = writer.abort().await;
        return Err(error.into());
    }
    let there = match unmoved(bucket, path, known).await {
        Ok(there) => there,
        Err(error) => {
            let _ = writer.abort().await;
            return Err(error);
        }
    };
    // GCS answers a condition here with an error, not a check.
    let condition = match bucket.dialect {
        Dialect::Gcs => None,
        _ => bucket.condition(there.as_ref().map(|there| &there.meta), false),
    };
    match on(condition, writer.finish()).await {
        Ok(put) => Ok(put.e_tag),
        Err(error) if is_refused(&error) => Err(Moved(path.to_string()).into()),
        Err(error) => Err(error.into()),
    }
}

/// At a key this server was uploading to when it last stopped, the ops for `found` when the
/// entry at `names` changed since: the change wins over the upload. They record `found` as that
/// upload, and move the files that read their bucket bytes from the object it replaced onto
/// `found`, which holds those bytes at the same offsets: the upload read them from there. None
/// when nothing changed since the upload.
fn upload_outrun(table: &Table, key: &str, names: &[Vec<u8>], found: &Found) -> Option<Vec<LogOp>> {
    let tag = *table.uploads.get(key)?;
    let etag = match found {
        Found::File { etag, .. } | Found::Symlink { etag, .. } => etag.clone(),
        Found::Marker => return None,
    };
    let now = table
        .resolve(names)
        .ok()
        .and_then(|ino| want_of(table, ino))
        .and_then(|want| want_tag(table, &want));
    if now == Some(tag) {
        return None;
    }
    let replaced = table.objects.get(key).map(|stored| &stored.etag);
    let readers = table
        .inodes
        .iter()
        .filter_map(|(ino, inode)| match &inode.body {
            Body::File {
                size,
                source: Some(source),
                ..
            } if source.key == key && Some(&source.etag) == replaced && source.etag != etag => {
                Some((*ino, *size))
            }
            _ => None,
        });
    let moved = readers.map(|(ino, size)| {
        LogOp::Plain(PlainOp::Source {
            ino: ino,
            source: Source {
                key: key.to_string(),
                etag: etag.clone(),
            },
            size: size,
            tag: Some(tag),
        })
    });
    let ours = PlainOp::Stored {
        key: key.to_string(),
        object: Stored {
            etag: etag.clone(),
            tag: Some(tag),
        },
    };

    Some(moved.chain([LogOp::Plain(ours)]).collect())
}

/// Why the file `name` cannot be in a bucket under `key`.
fn unfit(name: &[u8], key: &str) -> Option<&'static str> {
    match () {
        _ if std::str::from_utf8(name).is_err() => Some("the name is not UTF-8"),
        _ if name.iter().any(u8::is_ascii_control) => Some("the name holds a control character"),
        _ if key.len() > MAX_KEY_BYTES => Some("the key is longer than 1,024 bytes"),
        _ => None,
    }
}

/// The op that records an upload to `key` of content with `tag`, or with None that it is settled.
fn uploading(key: &str, tag: Option<u64>) -> LogOp {
    LogOp::Plain(PlainOp::Uploading {
        key: key.to_string(),
        tag: tag,
    })
}

/// What the bucket should hold for inode `ino` when it sits at a key. None for a directory
/// that is not empty, and for a FIFO or a socket, which stay out of the bucket.
fn want_of(table: &Table, ino: Ino) -> Option<Want> {
    match &table.inodes.get(&ino)?.body {
        Body::File { .. } => Some(Want::File {
            ino: ino,
            primary: true,
        }),
        Body::Symlink { target } => Some(Want::Symlink {
            ino: ino,
            target: target.clone(),
        }),
        Body::Dir { entries, .. } if entries.is_empty() => Some(Want::Marker { ino: ino }),
        Body::Dir { .. } | Body::Fifo | Body::Socket | Body::Whiteout => None,
    }
}

/// The content tag of what a write of `want` puts in the bucket. None for a `dir/` object.
fn want_tag(table: &Table, want: &Want) -> Option<u64> {
    match (want, table.inodes.get(&want.ino()).map(|inode| &inode.body)) {
        (
            Want::File { .. },
            Some(Body::File {
                extents,
                size,
                source,
            }),
        ) => Some(table::file_tag(extents, *size, source.as_deref())),
        (Want::Symlink { target, .. }, _) => Some(symlink_tag(target)),
        _ => None,
    }
}

/// True when all of a file's bytes come from one bucket object, as they do after an import or
/// an upload.
fn whole_object(extents: &ExtentMap, size: u64) -> bool {
    let mut all = extents.extents();
    match (all.next(), all.next()) {
        (None, _) => size == 0,
        (Some(extent), None) => extent.disk == BUCKET && extent.off == 0 && extent.len == size,
        _ => false,
    }
}

/// Puts what the bucket should hold at `key` and records it, unless another tool changed the
/// object there (`Moved`). A file whose bytes all sit in
/// another object of the bucket, as after a rename, is copied there inside the bucket.
async fn write(
    disk: &Disk,
    bucket: &Bucket,
    table: &Table,
    key: &str,
    want: &Want,
) -> anyhow::Result<()> {
    let path = object_path(key)?;
    let known = table.objects.get(key);
    let crash = super::fault("crash-in-upload");
    if crash || super::fault("pause-upload") {
        tokio::time::sleep(FAULT_PAUSE).await;
    }
    let ops = match want {
        Want::File { ino, primary } => {
            let Some(Body::File {
                extents,
                size,
                source,
            }) = table.inodes.get(ino).map(|inode| &inode.body)
            else {
                return Ok(());
            };
            let tag = table::file_tag(extents, *size, source.as_deref());
            let moved = source
                .as_deref()
                .filter(|source| whole_object(extents, *size) && source.key != key);
            let copied = match moved {
                Some(source) => copy(bucket, source, &path, known).await?,
                None => None,
            };
            let etag = match copied {
                Some(meta) => meta.e_tag,
                None => {
                    upload(
                        disk,
                        bucket,
                        &path,
                        &FileView::of(table, *ino).map_err(refused)?,
                        known,
                    )
                    .await?
                }
            };
            let mut ops = vec![
                LogOp::Plain(PlainOp::Stored {
                    key: key.to_string(),
                    object: Stored {
                        etag: etag.clone(),
                        tag: Some(tag),
                    },
                }),
                uploading(key, None),
            ];
            if *primary {
                ops.push(LogOp::Plain(PlainOp::Source {
                    ino: *ino,
                    source: Source {
                        key: key.to_string(),
                        etag: etag,
                    },
                    size: *size,
                    tag: Some(tag),
                }));
            }
            ops
        }
        Want::Symlink { target, .. } => {
            let mut attributes = Attributes::new();
            if bucket.metadata {
                attributes.insert(Attribute::Metadata(SYMLINK_METADATA.into()), "1".into());
            }
            let etag = put(bucket, &path, known, target.clone().into(), attributes).await?;
            vec![
                LogOp::Plain(PlainOp::Stored {
                    key: key.to_string(),
                    object: Stored {
                        etag: etag,
                        tag: Some(symlink_tag(target)),
                    },
                }),
                uploading(key, None),
            ]
        }
        Want::Marker { .. } => {
            let signer = bucket
                .signer
                .as_ref()
                .context("this bucket cannot hold directory objects")?;
            signer.send(Method::PUT, key).await?;
            vec![LogOp::Plain(PlainOp::Stored {
                key: key.to_string(),
                object: Stored {
                    etag: None,
                    tag: None,
                },
            })]
        }
    };
    if crash {
        std::process::abort();
    }

    bookkeep(disk, ops)
}

/// Writes `config` as JSON so that it survives a crash: the file, then its directory.
pub(super) fn write_config(path: &std::path::Path, config: &impl Serialize) -> anyhow::Result<()> {
    let dir = path.parent().context("disk directory has no parent")?;
    std::fs::create_dir_all(dir)?;
    let partial = path.with_extension("part");
    let mut file = File::create(&partial)?;
    file.write_all(&serde_json::to_vec(config)?)?;
    file.sync_all()?;
    std::fs::rename(&partial, path)?;
    File::open(dir)?.sync_all()?;

    Ok(())
}

/// Runs `listing` for at most `time`, else gives it up as `OverCap::Time`.
pub(super) async fn within<T>(
    time: Duration,
    listing: impl Future<Output = anyhow::Result<T>>,
) -> anyhow::Result<T> {
    match tokio::time::timeout(time, listing).await {
        Ok(listed) => listed,
        Err(_) => Err(OverCap::Time(time).into()),
    }
}

/// Makes the HTTP client of a bucket: it follows no redirect, whose target could be a private
/// address given as an IP, which no resolver sees; reaches public addresses only unless
/// `private`; and takes plain HTTP only with `http`. object_store's own client cannot be told
/// not to follow redirects.
#[derive(Clone, Debug)]
struct NoRedirects {
    account: Option<Account>,
    bare_too: bool,
    http: bool,
    private: bool,
}

impl HttpConnector for NoRedirects {
    fn connect(&self, _options: &ClientOptions) -> object_store::Result<HttpClient> {
        let mut builder = line::client()
            .redirect(reqwest::redirect::Policy::none())
            .https_only(!self.http);
        if !self.private {
            builder = builder.dns_resolver(Arc::new(PublicOnly));
        }
        let client = builder
            .build()
            .map_err(|error| object_store::Error::Generic {
                store: "bucket",
                source: Box::new(error),
            })?;

        let client = match self.private {
            true => HttpClient::new(Steady(client)),
            false => HttpClient::new(PublicHosts(Steady(client))),
        };

        Ok(HttpClient::new(Conditional {
            account: self.account.clone(),
            bare_too: self.bare_too,
            client: client,
            refuses: AtomicBool::new(false),
        }))
    }
}

/// A client that puts the `CONDITION` of a task on its request. A header like that need not be signed for
/// S3 or with a bearer token; with an Azure account key it has to be. With `bare_too`, for a store that
/// nothing is promised for, a request it does not take goes again without, and `refuses` is set when that
/// helped.
#[derive(Debug)]
struct Conditional {
    account: Option<Account>,
    bare_too: bool,
    client: HttpClient,
    refuses: AtomicBool,
}

/// An Azure storage account and its key, which signs the condition of a request too.
#[derive(Clone)]
struct Account {
    name: String,
    key: AzureAccessKey,
}

impl std::fmt::Debug for Account {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.name)
    }
}

#[async_trait::async_trait]
impl HttpService for Conditional {
    async fn call(&self, request: HttpRequest) -> Result<HttpResponse, HttpError> {
        let condition = CONDITION.try_with(Clone::clone).ok();
        let Some((name, value)) = condition.filter(|_| !self.refuses.load(Ordering::SeqCst)) else {
            return self.client.execute(request).await;
        };
        let mut asked = request.clone();
        asked.headers_mut().insert(name, value);
        if let Some(account) = &self.account {
            asked.headers_mut().remove(header::AUTHORIZATION);
            let key = AzureCredential::AccessKey(account.key.clone());
            AzureAuthorizer::new(&key, &account.name)
                .try_authorize(&mut asked)
                .map_err(|error| HttpError::new(HttpErrorKind::Unknown, error))?;
        }
        let answer = self.client.execute(asked).await?;
        let refusals = [StatusCode::BAD_REQUEST, StatusCode::NOT_IMPLEMENTED];
        if !self.bare_too || !refusals.contains(&answer.status()) {
            return Ok(answer);
        }
        let bare = self.client.execute(request).await?;
        if !refusals.contains(&bare.status()) {
            self.refuses.store(true, Ordering::SeqCst);
        }

        Ok(bare)
    }
}

/// A client that sends nothing to a private address its URL gives as an IP: those skip the
/// resolver. It looks at the URL of each request, whatever that was put together from.
#[derive(Debug)]
struct PublicHosts(Steady);

#[async_trait::async_trait]
impl HttpService for PublicHosts {
    async fn call(&self, request: HttpRequest) -> Result<HttpResponse, HttpError> {
        refuse_private_literal(&request.uri().to_string())
            .map_err(|error| HttpError::new(HttpErrorKind::Unknown, Refused(error.to_string())))?;

        HttpService::call(&self.0, request).await
    }
}

/// Why `PublicHosts` sent nothing.
#[derive(Debug)]
struct Refused(String);

impl std::fmt::Display for Refused {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl Error for Refused {}

/// Resolves bucket hosts to public addresses only, at every connect, so a name that later
/// resolves to this host, its network or a metadata service is refused then.
#[derive(Debug)]
struct PublicOnly;

impl PublicOnly {
    /// The public addresses of `host`, an error when it has none.
    async fn addresses(host: &str) -> Result<Vec<SocketAddr>, Box<dyn Error + Send + Sync>> {
        let found = tokio::net::lookup_host((host, 0)).await?;
        let public: Vec<SocketAddr> = found.filter(|address| is_public(address.ip())).collect();
        if public.is_empty() {
            return Err(format!("{host} has no public address: start the server with --allow-private-endpoints to reach it").into());
        }

        Ok(public)
    }
}

impl reqwest::dns::Resolve for PublicOnly {
    fn resolve(&self, name: reqwest::dns::Name) -> reqwest::dns::Resolving {
        Box::pin(async move {
            let public = PublicOnly::addresses(name.as_str()).await?;

            Ok(Box::new(public.into_iter()) as reqwest::dns::Addrs)
        })
    }
}

/// False for loopback, private, carrier-grade NAT, link-local, protocol (192.0.0.0/24), benchmark,
/// multicast, reserved and unspecified addresses, and IPv6 unique-local, link-local, multicast and
/// local NAT64 (64:ff9b:1::/48) ones. An IPv6 address that stands for an IPv4 one is judged as
/// that: mapped, NAT64 (64:ff9b::/96) and 6to4 (2002::/16).
fn is_public(ip: IpAddr) -> bool {
    match ip {
        IpAddr::V4(v4) => {
            let octets = v4.octets();
            let shared = octets[0] == 100 && octets[1] & 0xc0 == 64;
            let benchmark = octets[0] == 198 && octets[1] & 0xfe == 18;
            !(v4.is_loopback()
                || v4.is_private()
                || v4.is_link_local()
                || v4.is_unspecified()
                || octets[..3] == [192, 0, 0]
                || benchmark
                || shared
                || octets[0] >= 224
                || octets[0] == 0)
        }
        IpAddr::V6(v6) => {
            let v4 = |high: u16, low: u16| {
                is_public(IpAddr::V4(
                    ((u32::from(high) << 16) | u32::from(low)).into(),
                ))
            };
            match v6.segments() {
                [0, 0, 0, 0, 0, 0xffff, high, low] | [0x64, 0xff9b, 0, 0, 0, 0, high, low] => {
                    v4(high, low)
                }
                [0x2002, high, low, ..] => v4(high, low),
                [0x64, 0xff9b, ..] | [0, 0, 0, 0, 0, 0, ..] => false,
                [first, ..] => {
                    !(first & 0xfe00 == 0xfc00 || first & 0xffc0 == 0xfe80 || first >> 8 == 0xff)
                }
            }
        }
    }
}

/// Refuses a URL whose host is a non-public IP address: those skip the resolver.
fn refuse_private_literal(url: &str) -> anyhow::Result<()> {
    let url = url::Url::parse(url).context("the endpoint is not a URL")?;
    let ip = match url.host() {
        Some(url::Host::Ipv4(v4)) => IpAddr::V4(v4),
        Some(url::Host::Ipv6(v6)) => IpAddr::V6(v6),
        _ => return Ok(()),
    };
    if !is_public(ip) {
        bail!(
            "{ip} is not a public address: start the server with --allow-private-endpoints to reach it"
        );
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Parts stay 16 MiB up to 156 GiB, then grow so S3's 10,000 parts reach its 5 TiB object.
    #[test]
    fn large_file_uses_bigger_parts() {
        let mib = 1u64 << 20;
        assert_eq!(part_bytes(100 * mib), 16 * mib);
        assert_eq!(part_bytes(MAX_PARTS * 16 * mib), 16 * mib);
        assert_eq!(part_bytes(MAX_PARTS * 16 * mib + 1), 17 * mib);
        let five_tib = 5u64 << 40;
        let part = part_bytes(five_tib);
        assert_eq!(part % mib, 0);
        assert!(five_tib.div_ceil(part) <= MAX_PARTS, "{part}");
        assert!(part <= MAX_PART_BYTES);
        assert_eq!(part_bytes(u64::MAX / 2), MAX_PART_BYTES);
        assert_eq!((UPLOAD_BUFFER_BYTES / part).max(1), 1);
    }

    /// The check is on the URL a request goes to, however the address in it is written.
    #[tokio::test]
    async fn no_request_goes_to_a_private_literal() {
        let connector = NoRedirects {
            account: None,
            bare_too: false,
            http: true,
            private: false,
        };
        let client = connector.connect(&ClientOptions::new()).unwrap();
        for url in [
            "http://127.0.0.1:9/b",
            "http://x@127.0.0.1:9/b",
            "http://2130706433:9/b",
            "http://0x7f.1:9/b",
            "http://[::ffff:127.0.0.1]:9/b",
        ] {
            let request = axum::http::Request::get(url);
            let request = request.body(HttpRequestBody::from(Vec::new())).unwrap();
            let error = client.execute(request).await.unwrap_err();
            let said = format!("{:?}", error.source());
            assert!(said.contains("not a public address"), "{url}: {said}");
        }
    }

    #[test]
    fn only_public_addresses_pass() {
        for private in [
            "127.0.0.1",
            "10.1.2.3",
            "172.16.0.1",
            "192.168.1.1",
            "169.254.169.254",
            "100.64.0.1",
            "0.0.0.0",
            "::1",
            "fd00::1",
            "fe80::1",
            "::ffff:127.0.0.1",
            "192.0.0.170",
            "198.18.0.1",
            "198.19.255.255",
            "224.0.0.1",
            "239.255.255.255",
            "240.0.0.1",
            "ff02::1",
            "64:ff9b::10.0.0.1",
            "64:ff9b::169.254.169.254",
            "64:ff9b:1::1",
            "64:ff9b:1::8.8.8.8",
            "2002:a00:1::1",
            "::10.0.0.1",
        ] {
            assert!(!is_public(private.parse().unwrap()), "{private}");
        }
        for public in [
            "52.95.110.1",
            "8.8.8.8",
            "192.0.1.1",
            "198.20.0.1",
            "223.255.255.1",
            "2600:1f18::1",
            "2001:db9::1",
            "2003::1",
            "64:ff9b::8.8.8.8",
            "2002:808:808::1",
            "::ffff:8.8.8.8",
        ] {
            assert!(is_public(public.parse().unwrap()), "{public}");
        }
    }

    fn found(etag: &str) -> Found {
        Found::File {
            etag: Some(etag.to_string()),
            modified_ns: i64::MAX,
            size: 5,
        }
    }

    /// A table with file `a/b.txt` (inode 3) that an upload of its content was started for.
    fn uploading_table() -> Table {
        let root = Owner {
            mode: 0o777,
            uid: 0,
            gid: 0,
        };
        let mut table = Table::fresh("d", root, 0);
        let mut ops = Vec::new();
        let dir = create_op(ROOT_INO, b"a", 2, Kind::Dir, root, None, 0);
        let file = create_op(2, b"b.txt", 3, Kind::File, root, None, 0);
        emit(&mut table, &mut ops, dir).unwrap();
        emit(&mut table, &mut ops, file).unwrap();
        let want = want_of(&table, 3).unwrap();
        let tag = want_tag(&table, &want);
        emit(&mut table, &mut ops, uploading("a/b.txt", tag)).unwrap();

        table
    }

    /// The Azure ids become part of the OAuth URL.
    #[test]
    fn azure_ids_are_checked_before_anything_is_sent() {
        let config: Config =
            serde_json::from_str(r#"{"store":"az://account/container","region":null}"#).unwrap();
        let connected = |tenant: &str, client: &str| {
            let keys: Credentials = serde_json::from_value(serde_json::json!({
                "tenant_id": tenant, "client_id": client, "client_secret": "s",
            }))
            .unwrap();
            connect(&config, Some(&keys), Reach::default())
        };
        let id = "0f8fad5b-d9cb-469f-a165-70867728950e";
        for tenant in [id, "contoso.onmicrosoft.com"] {
            assert!(connected(tenant, id).is_ok(), "{tenant}");
        }
        for (tenant, client) in [
            ("../other", id),
            ("..", id),
            ("a/b", id),
            ("a?b", id),
            ("x@127.0.0.1", id),
            ("", id),
            (id, ""),
            (id, "a&grant_type=x"),
            (id, "a b"),
        ] {
            let error = connected(tenant, client).err().expect("refused");
            assert!(error.is::<BadConfig>(), "{tenant} {client}: {error:#}");
        }
    }

    /// A bucket in memory that takes conditions as `conditions` says, holding `key` = `body`.
    async fn memory(conditions: Conditions, key: &str, body: &'static str) -> (Bucket, Stored) {
        let bucket = Bucket {
            store: Arc::new(object_store::memory::InMemory::new()),
            conditions: conditions,
            dialect: Dialect::Http,
            expires_at: None,
            rejected: Arc::new(AtomicBool::new(false)),
            secrets: Arc::new(Zeroizing::new(Vec::new())),
            signer: None,
            metadata: true,
        };
        let path = object_path(key).unwrap();
        let etag = bucket.store.put(&path, body.into()).await.unwrap().e_tag;

        (
            bucket,
            Stored {
                etag: etag,
                tag: None,
            },
        )
    }

    /// However a store takes conditions, a put replaces only the object the server knows, makes
    /// one only where there is none, and takes its own content for its own put.
    #[tokio::test]
    async fn a_put_replaces_only_the_object_it_knows() {
        for conditions in [Conditions::Etag, Conditions::Head, Conditions::No] {
            let (bucket, known) = memory(conditions, "a", "one").await;
            let path = object_path("a").unwrap();
            let put_at = async |key: &str, known: Option<&Stored>, body: &'static str| {
                let path = object_path(key).unwrap();
                put(&bucket, &path, known, body.into(), Attributes::new()).await
            };
            let moved = |outcome: anyhow::Result<Option<String>>| {
                assert!(outcome.unwrap_err().is::<Moved>(), "{conditions:?}");
            };
            moved(put_at("a", None, "two").await);
            let etag = put_at("a", Some(&known), "two").await.unwrap();
            assert!(!same_etag(&etag, &known.etag));
            moved(put_at("a", Some(&known), "six").await);
            moved(put_at("gone", Some(&known), "two").await);
            put_at("new", None, "two").await.unwrap();
            let held = bucket.store.get(&path).await.unwrap().bytes().await;
            assert_eq!(held.unwrap(), "two", "{conditions:?}");
        }
        let (bucket, known) = memory(Conditions::Etag, "a", "one").await;
        let path = object_path("a").unwrap();
        for body in ["two", "two"] {
            let done = put(&bucket, &path, Some(&known), body.into(), Attributes::new());
            done.await.unwrap();
        }
    }

    /// What each store checks itself: its documentation says so, and for MinIO a try did not.
    #[test]
    fn a_store_is_known_by_its_host() {
        let of = |store: &str, endpoint: Option<&str>| {
            let mut config = serde_json::json!({ "store": store });
            if let Some(endpoint) = endpoint {
                config["endpoint"] = serde_json::json!(endpoint);
            }
            let (dialect, checks) = dialect(&serde_json::from_value(config).unwrap());
            let StoreChecks {
                put,
                large_put,
                copy,
                delete,
            } = checks;

            (dialect, [put, large_put, copy, delete])
        };
        let all = [true; 4];
        assert_eq!(of("s3://b/p", None), (Dialect::Http, all));
        let aws = "https://s3.eu-west-1.amazonaws.com";
        assert_eq!(of("s3://b/p", Some(aws)), (Dialect::Http, all));
        let r2 = "https://account.r2.cloudflarestorage.com";
        let no_delete = [true, true, true, false];
        assert_eq!(of("s3://b/p", Some(r2)), (Dialect::R2, no_delete));
        for other in ["http://127.0.0.1:9000", "https://amazonaws.com.example"] {
            assert_eq!(of("s3://b/p", Some(other)), (Dialect::Http, [false; 4]));
        }
        let gcs = "https://storage.googleapis.com";
        assert_eq!(of("s3://b/p", Some(gcs)), (Dialect::Bare, [false; 4]));
        assert_eq!(
            of("gs://b/p", None),
            (Dialect::Gcs, [true, false, true, true])
        );
        assert_eq!(of("az://account/c/p", None), (Dialect::Http, all));
        assert_eq!(of("file:///b", None), (Dialect::Bare, [false; 4]));
    }

    #[test]
    fn a_change_after_an_unsettled_upload_wins_over_its_object() {
        let mut table = uploading_table();
        let tag = table.uploads.get("a/b.txt").copied();
        let mut ops = Vec::new();
        let unlink = |parent: Ino, name: &[u8]| {
            LogOp::Change(Op::Unlink {
                parent: parent,
                name: name.to_vec(),
            })
        };
        emit(&mut table, &mut ops, unlink(2, b"b.txt")).unwrap();
        emit(&mut table, &mut ops, unlink(ROOT_INO, b"a")).unwrap();
        let arrival = Arrival::Arrived("a/b.txt".to_string(), found("e1"));
        let imported = import_ops(&table, &[arrival], 0);
        let ours = LogOp::Plain(PlainOp::Stored {
            key: "a/b.txt".to_string(),
            object: Stored {
                etag: Some("e1".to_string()),
                tag: tag,
            },
        });
        assert_eq!((imported.ops, imported.skipped), (vec![ours], Vec::new()));

        let unchanged = uploading_table();
        let arrival = Arrival::Arrived("a/b.txt".to_string(), found("e1"));
        let ops = import_ops(&unchanged, &[arrival], 0).ops;
        assert!(
            ops.iter()
                .any(|op| matches!(op, LogOp::Plain(PlainOp::Source { ino: 3, .. }))),
            "an unchanged file takes the object in: {ops:?}"
        );
    }
}
