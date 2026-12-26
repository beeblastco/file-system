//! Import of an existing bucket prefix into a managed disk, the way Archil adds a disk on top of
//! a bucket. The create lists the prefix once and commits every object as a file that reads its
//! bytes from that object, on the condition that it still has the etag listed. A copier then
//! puts each object whole under `disks/<disk>/import/obj/` in the server's store, and its
//! SHA-256 under `import/sum/`; a copied file reads from there, and once every file is copied
//! the disk no longer reads the bucket. Branches and snapshots read imported bytes through the
//! disk they came from. Changes in the bucket after the listing are ignored: an object changed or
//! removed before its copy reads EIO and shows as an import error. The bucket is never written
//! but by `delete_source`, which refuses until every copy is verified.

use super::disk::{self, Disk, Shared};
use super::extent::Extent;
use super::plain::{self, Bucket, Config, Credentials, Hidden, Plain, Skipped};
use super::table::{Refusal, Source};
use crate::proto::unix_now;
use bytes::Bytes;
use futures_util::{StreamExt, TryStreamExt};
use object_store::path::Path;
use object_store::{GetOptions, GetRange, ObjectStore, ObjectStoreExt, WriteMultipart};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError, Weak};
use std::time::Duration;
use tokio::sync::Notify;

const CHANGED: &str = "changed or removed in the bucket before it was copied";
const LEFT_OUT: &str =
    "changed or removed in the bucket before it was copied, and no file of the disk reads it now";
const COPIES_AT_ONCE: usize = 8;
/// Bytes of parts one copy holds in memory at most, unless one part is larger.
const COPY_BUFFER_BYTES: u64 = 64 << 20;
const MAX_BACKOFF: Duration = Duration::from_secs(30);
const MAX_LISTED: usize = 1_000;
const MIN_BACKOFF: Duration = Duration::from_millis(500);
/// How often a copier with nothing it can do looks again: new credentials also wake it.
const RECHECK: Duration = Duration::from_secs(60);
const SINGLE_PUT_BYTES: u64 = 16 << 20;
const VERIFIES_AT_ONCE: usize = 16;

/// The imports of the disks open on this server, by disk, for branches to read through.
pub type Registry = Mutex<HashMap<String, Weak<Import>>>;

/// One disk's import. `source` reads the bucket with the credentials Broods sends, held in
/// memory only. `record` is kept in the store at `disks/<disk>/import/state`.
pub struct Import {
    disk: String,
    source: Plain,
    record: Mutex<Record>,
    progress: Mutex<Progress>,
    kick: Notify,
    /// Set before the disk is purged; the copier then stops, and `pass` is held while it runs.
    halted: AtomicBool,
    /// Held while the bucket is listed for the first time.
    listing: tokio::sync::Mutex<()>,
    pass: tokio::sync::Mutex<()>,
}

/// Each file of the listing: its key, the etag it was listed with and its size.
#[derive(Clone, Deserialize, Serialize)]
pub struct Listed {
    pub key: String,
    pub etag: String,
    pub size: u64,
}

/// What `verify` found: every file of the listing whose copy, checksum and bucket object agree
/// is `matched`. `mismatched` lists at most `MAX_LISTED`, its count is whole, as for `left_out`: the
/// files that were never copied, which nothing here speaks for.
#[derive(Serialize)]
pub struct Report {
    pub verified: bool,
    pub files: u64,
    pub bytes: u64,
    pub matched: u64,
    pub mismatched: Vec<Skipped>,
    pub mismatched_count: usize,
    pub left_out: Vec<Skipped>,
    pub left_out_count: usize,
}

/// What a disk's status says about its import. `state` is `listing` until the create listed
/// the bucket, `copying`, then `complete`; `errors` are files that cannot be copied.
#[derive(Serialize)]
pub struct Status {
    pub store: String,
    pub region: Option<String>,
    pub endpoint: Option<String>,
    /// The key prefixes the import left out.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub exclude: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub exclude_patterns: Vec<String>,
    pub credentials: &'static str,
    pub state: &'static str,
    pub files: u64,
    pub bytes: u64,
    pub files_done: u64,
    pub bytes_done: u64,
    pub errors: Vec<Skipped>,
    pub error_count: usize,
    /// Files that cannot be copied and that no file of the disk reads any more.
    pub left_out: Vec<Skipped>,
    pub left_out_count: usize,
    pub not_imported: Vec<Skipped>,
    pub not_imported_count: usize,
    #[serde(flatten)]
    pub hidden: Hidden,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub verified_at: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub source_deleted: Option<u64>,
}

/// What the copier knows: the listing once loaded, the copies with a checksum by copy name
/// (`summed` once those of earlier runs are in), and the files it cannot copy, by key, with those
/// among them that no file of the disk read in the latest pass.
#[derive(Default)]
struct Progress {
    listing: Option<Arc<Vec<Listed>>>,
    summed: bool,
    done: HashSet<String>,
    done_bytes: u64,
    failed: BTreeMap<String, String>,
    left_out: Vec<Listed>,
}

/// The import as kept in the store. `committing` is set before the first commit of the listing,
/// `listed` once the create committed all of it;
/// `deleting` once `delete_source` started, and `source_deleted` counts what it deleted. `left_out` are
/// the files it is complete without.
#[derive(Clone, Deserialize, Serialize)]
struct Record {
    source: Config,
    #[serde(default)]
    committing: bool,
    listed: bool,
    files: u64,
    bytes: u64,
    complete: bool,
    verified_at: Option<u64>,
    deleting: bool,
    source_deleted: Option<u64>,
    #[serde(default)]
    hidden: Hidden,
    #[serde(default)]
    left_out: Vec<Listed>,
}

/// The SHA-256 of a copy as it came from the bucket, at `import/sum/<copy name>`.
#[derive(Deserialize, Serialize)]
struct Sum {
    key: String,
    etag: String,
    size: u64,
    sha256: String,
}

/// Why one file was not copied: the bucket no longer has it as listed, something to retry, or
/// the disk closing.
enum Failed {
    Changed,
    Retry(String),
    Stopped,
}

impl Import {
    /// Wakes the copier, for new credentials or a disk that closes.
    pub fn changed(&self) {
        self.kick.notify_one();
    }

    /// Stops the copier for good and waits until no listing or copy is in flight, so a purge of the disk
    /// leaves nothing of the import behind.
    pub async fn halt(&self) {
        self.halted.store(true, Ordering::SeqCst);
        self.kick.notify_one();
        let _ = self.listing.lock().await;
        let _ = self.pass.lock().await;
    }

    /// True while the copier has work it can do or waits for credentials to do it, so the disk
    /// stays open and keeps the credentials it holds.
    pub fn busy(&self) -> bool {
        let record = lock(&self.record);
        if !record.listed || record.complete {
            return false;
        }
        let progress = lock(&self.progress);

        progress
            .listing
            .as_ref()
            .is_none_or(|listing| listing.len() > progress.done.len() + progress.failed.len())
    }

    /// Lists the bucket and commits what it holds into `disk`, for the create, without the key
    /// prefixes `asked` excludes, or waits for the listing that is on its way. Answers once it is kept
    /// in the store; the copier starts then. When it fails, or the server stops in the middle, it
    /// starts over with the next create, or by itself while there are credentials (`run`): until it is
    /// through nobody else sees or changes the disk (`Disk::ready`).
    pub async fn list(
        &self,
        disk: &Disk,
        store: &dyn ObjectStore,
        asked: &plain::Config,
    ) -> anyhow::Result<()> {
        let _alone = self.listing.lock().await;
        if self.listed() {
            return Ok(());
        }
        self.source.note_first(None);
        let listed = self.take_listing(disk, store, asked).await;
        self.source.note_first(listed.as_ref().err());

        listed
    }

    async fn take_listing(
        &self,
        disk: &Disk,
        store: &dyn ObjectStore,
        asked: &plain::Config,
    ) -> anyhow::Result<()> {
        self.source.exclude_from_import(asked);
        if lock(&self.record).committing {
            self.source.undo_import(disk).await?;
        }
        let listed = self.source.import_listing(disk).await?;
        let mut record = lock(&self.record).clone();
        record.source.exclude = asked.exclude.clone();
        record.source.exclude_patterns = asked.exclude_patterns.clone();
        record.hidden = self.source.hidden();
        record.committing = true;
        self.save(store, record).await?;
        let files = self.source.import_commit(disk, listed).await?;
        let listing: Vec<Listed> = files
            .into_iter()
            .map(|(key, etag, size)| Listed {
                key: key,
                etag: etag,
                size: size,
            })
            .collect();
        store
            .put(
                &path(&self.disk, "list"),
                serde_json::to_vec(&listing)?.into(),
            )
            .await?;
        let mut record = lock(&self.record).clone();
        record.listed = true;
        record.files = listing.len() as u64;
        record.bytes = listing.iter().map(|file| file.size).sum();
        self.save(store, record).await?;
        lock(&self.progress).listing = Some(Arc::new(listing));

        Ok(())
    }

    pub fn listed(&self) -> bool {
        lock(&self.record).listed
    }

    /// Why the latest try to list the bucket failed, or what it waits for.
    pub fn listing_error(&self) -> Option<String> {
        let error = self.source.listing_error()?;

        Some(match self.source.bucket() {
            Ok(_) => error,
            Err(_) => format!("{error}: send the create again with credentials"),
        })
    }

    pub fn same_source(&self, config: &Config) -> bool {
        let ours = &lock(&self.record).source;

        ours.store == config.store
            && ours.region == config.region
            && ours.endpoint == config.endpoint
    }

    pub fn set_credentials(&self, credentials: &Credentials) -> anyhow::Result<()> {
        self.source.set_credentials(credentials)?;
        self.kick.notify_one();

        Ok(())
    }

    pub fn source_config(&self) -> Config {
        lock(&self.record).source.clone()
    }

    pub fn status(&self) -> Status {
        let record = lock(&self.record).clone();
        let progress = lock(&self.progress);
        let left_out = match record.complete {
            true => &record.left_out,
            false => &progress.left_out,
        };
        let (files_done, bytes_done) = match record.complete {
            true => (
                record.files - left_out.len() as u64,
                record.bytes - left_out.iter().map(|file| file.size).sum::<u64>(),
            ),
            false => (progress.done.len() as u64, progress.done_bytes),
        };
        let unread: HashSet<&String> = left_out.iter().map(|file| &file.key).collect();
        let failed = progress.failed.iter();
        let errors: Vec<_> = failed.filter(|(key, _)| !unread.contains(key)).collect();
        let (not_imported, not_imported_count) = self.source.not_imported();
        let state = match (record.listed, record.complete) {
            (false, _) => "listing",
            (true, false) => "copying",
            (true, true) => "complete",
        };

        Status {
            store: record.source.store,
            region: record.source.region,
            endpoint: record.source.endpoint,
            exclude: record.source.exclude,
            exclude_patterns: record.source.exclude_patterns,
            credentials: self.source.credentials(),
            state: state,
            files: record.files,
            bytes: record.bytes,
            files_done: files_done,
            bytes_done: bytes_done,
            error_count: errors.len(),
            errors: errors
                .into_iter()
                .take(MAX_LISTED)
                .map(|(key, why)| skipped(key, why))
                .collect(),
            left_out: named(left_out),
            left_out_count: left_out.len(),
            not_imported: not_imported,
            not_imported_count: not_imported_count,
            hidden: record.hidden,
            verified_at: record.verified_at,
            source_deleted: record.source_deleted,
        }
    }

    /// Checks every file of a complete import: its checksum is recorded for the etag listed,
    /// its copy hashes to that checksum, and the bucket still holds the object with that etag
    /// and size (or, once a delete started, no longer holds it). All of that true is what
    /// makes the bucket's objects safe to delete; a pass is recorded as `verified_at`.
    pub async fn verify(&self, store: &Arc<dyn ObjectStore>) -> Result<Report, Refusal> {
        let record = lock(&self.record).clone();
        if !record.complete {
            return Err(Refusal::new(libc::EBUSY, "the import is not complete"));
        }
        let bucket = self.bucket()?;
        let listing = self.copies(store.as_ref()).await.map_err(disk::storage)?;
        let (bucket, deleting) = (&bucket, record.deleting);
        let checks =
            futures_util::stream::iter(listing.iter().cloned())
                .map(|file| async move {
                    check(&self.disk, store.as_ref(), bucket, &file, deleting).await
                })
                .buffer_unordered(VERIFIES_AT_ONCE);
        let results: Vec<Result<(), Skipped>> = checks.collect().await;
        let mismatched: Vec<Skipped> = results.into_iter().filter_map(Result::err).collect();
        let report = Report {
            verified: mismatched.is_empty(),
            files: listing.len() as u64,
            bytes: listing.iter().map(|file| file.size).sum(),
            matched: (listing.len() - mismatched.len()) as u64,
            mismatched_count: mismatched.len(),
            mismatched: mismatched.into_iter().take(MAX_LISTED).collect(),
            left_out: named(&record.left_out),
            left_out_count: record.left_out.len(),
        };
        if report.verified {
            let mut record = record;
            record.verified_at = Some(unix_now());
            self.save(store.as_ref(), record)
                .await
                .map_err(disk::storage)?;
        }

        Ok(report)
    }

    /// Deletes the imported files' objects from the bucket, after `verify` passes now. Only
    /// keys of the listing go, nothing else under the prefix. Err(report) when it does not
    /// pass. A delete that stopped half way may be asked again.
    pub async fn delete_source(
        &self,
        store: &Arc<dyn ObjectStore>,
    ) -> Result<Result<u64, Report>, Refusal> {
        let report = self.verify(store).await?;
        if !report.verified {
            return Ok(Err(report));
        }
        let bucket = self.bucket()?;
        let mut record = lock(&self.record).clone();
        record.deleting = true;
        self.save(store.as_ref(), record.clone())
            .await
            .map_err(disk::storage)?;
        let listing = self.copies(store.as_ref()).await.map_err(disk::storage)?;
        let paths: Vec<object_store::Result<Path>> = listing
            .iter()
            .filter_map(|file| plain::object_path(&file.key).ok())
            .map(Ok)
            .collect();
        let deleted: Vec<object_store::Result<Path>> = bucket
            .store
            .delete_stream(futures_util::stream::iter(paths).boxed())
            .collect()
            .await;
        let mut count = 0;
        for outcome in deleted {
            match outcome {
                Ok(_) | Err(object_store::Error::NotFound { .. }) => count += 1,
                Err(error) => return Err(disk::storage(bucket.scrub(error))),
            }
        }
        record.source_deleted = Some(count);
        self.save(store.as_ref(), record)
            .await
            .map_err(disk::storage)?;

        Ok(Ok(count))
    }

    /// The bucket client, or a refusal saying why there is none.
    fn bucket(&self) -> Result<Bucket, Refusal> {
        self.source.bucket().map_err(|why| {
            Refusal::new(libc::EBUSY, &format!("the import's credentials are {why}"))
        })
    }

    /// True when reads of this object go to its copy: the import is complete, or the copy and
    /// its checksum are in the store.
    fn copied(&self, name: &str) -> bool {
        lock(&self.record).complete || lock(&self.progress).done.contains(name)
    }

    /// The files a complete import copied: the listing without those left out.
    async fn copies(&self, store: &dyn ObjectStore) -> anyhow::Result<Vec<Listed>> {
        let left_out = lock(&self.record).left_out.clone();
        let left_out: HashSet<String> = left_out.into_iter().map(|file| file.key).collect();
        let listing = self.listing(store).await?;
        let copied = listing.iter().filter(|file| !left_out.contains(&file.key));

        Ok(copied.cloned().collect())
    }

    /// The listing, from the store the first time.
    async fn listing(&self, store: &dyn ObjectStore) -> anyhow::Result<Arc<Vec<Listed>>> {
        if let Some(listing) = lock(&self.progress).listing.clone() {
            return Ok(listing);
        }
        let bytes = store.get(&path(&self.disk, "list")).await?.bytes().await?;
        let listing: Arc<Vec<Listed>> = Arc::new(serde_json::from_slice(&bytes)?);
        lock(&self.progress).listing = Some(listing.clone());

        Ok(listing)
    }

    /// One round of the copier: every file not copied yet, a few at a time. True once the
    /// import is complete; false when there is nothing more it can do now. The `hold-import`
    /// test hook keeps the first round that could copy from copying.
    async fn pass(&self, disk: &Disk, store: &Arc<dyn ObjectStore>) -> anyhow::Result<bool> {
        let _running = self.pass.lock().await;
        let stopped = || disk.stopped() || self.halted.load(Ordering::SeqCst);
        let record = lock(&self.record).clone();
        if record.complete || stopped() {
            return Ok(record.complete);
        }
        let Ok(bucket) = self.source.bucket() else {
            return Ok(false);
        };
        if !record.listed || super::fault("hold-import") {
            return Ok(false);
        }
        let listing = self.listing(store.as_ref()).await?;
        if !lock(&self.progress).summed {
            self.load_sums(store.as_ref(), &listing).await?;
        }
        let todo: Vec<Listed> = {
            let progress = lock(&self.progress);
            listing
                .iter()
                .filter(|file| {
                    !progress.done.contains(&copy_name(&file.key, &file.etag))
                        && !progress.failed.contains_key(&file.key)
                })
                .cloned()
                .collect()
        };
        let mut retry = None;
        let bucket = &bucket;
        let copies = futures_util::stream::iter(todo)
            .map(|file| async move {
                let copied = match stopped() {
                    true => Err(Failed::Stopped),
                    false => copy(&self.disk, store.as_ref(), bucket, &file).await,
                };
                (file, copied)
            })
            .buffer_unordered(COPIES_AT_ONCE);
        tokio::pin!(copies);
        while let Some((file, copied)) = copies.next().await {
            let mut progress = lock(&self.progress);
            match copied {
                Ok(()) => {
                    progress.done.insert(copy_name(&file.key, &file.etag));
                    progress.done_bytes += file.size;
                }
                Err(Failed::Changed) => {
                    eprintln!(
                        "file-system: disk {}: import of {} failed: {CHANGED}",
                        self.disk, file.key
                    );
                    progress
                        .failed
                        .insert(file.key.clone(), CHANGED.to_string());
                }
                Err(Failed::Retry(why)) => retry = Some(why),
                Err(Failed::Stopped) => {}
            }
        }
        if let Some(why) = retry {
            anyhow::bail!("copying from the bucket: {}", bucket.scrub(why));
        }
        let read = plain::sources(&disk.head().0);
        let left_out: Vec<Listed> = {
            let progress = lock(&self.progress);
            let failed = |file: &&Listed| progress.failed.contains_key(&file.key);
            let failed = listing.iter().filter(failed);

            failed
                .filter(|file| !read.contains_key(&file.key))
                .cloned()
                .collect()
        };
        let finished = {
            let mut progress = lock(&self.progress);
            progress.left_out = left_out.clone();
            progress.done.len() + left_out.len() == listing.len()
        };
        if finished && !stopped() {
            let mut record = record;
            record.complete = true;
            record.left_out = left_out;
            self.save(store.as_ref(), record).await?;
            eprintln!(
                "file-system: disk {}: import complete, the bucket is no longer read",
                self.disk
            );
        }

        Ok(finished)
    }

    /// Takes the copies a previous run made: those with a checksum in the store.
    async fn load_sums(&self, store: &dyn ObjectStore, listing: &[Listed]) -> anyhow::Result<()> {
        let names: HashSet<String> = store
            .list(Some(&path(&self.disk, "sum")))
            .map_ok(|meta| meta.location.filename().unwrap_or_default().to_string())
            .try_collect()
            .await?;
        let mut progress = lock(&self.progress);
        for file in listing {
            let name = copy_name(&file.key, &file.etag);
            if names.contains(&name) && progress.done.insert(name) {
                progress.done_bytes += file.size;
            }
        }
        progress.summed = true;

        Ok(())
    }

    async fn save(&self, store: &dyn ObjectStore, record: Record) -> anyhow::Result<()> {
        put_record(store, &self.disk, &record).await?;
        *lock(&self.record) = record;

        Ok(())
    }
}

/// The import of disk `id`, or None for a disk without one.
pub async fn load(shared: &Shared, id: &str) -> anyhow::Result<Option<Import>> {
    let bytes = match shared.store.get(&path(id, "state")).await {
        Ok(got) => got.bytes().await?,
        Err(object_store::Error::NotFound { .. }) => return Ok(None),
        Err(error) => return Err(error.into()),
    };
    let record: Record = serde_json::from_slice(&bytes)?;

    Ok(Some(Import {
        disk: id.to_string(),
        source: Plain::import_source(shared, record.source.clone())?,
        record: Mutex::new(record),
        progress: Mutex::new(Progress::default()),
        kick: Notify::new(),
        halted: AtomicBool::new(false),
        listing: tokio::sync::Mutex::default(),
        pass: tokio::sync::Mutex::new(()),
    }))
}

/// Checks the bucket as a plain disk's create does and records an import of it for disk `id`,
/// not listed yet. The disk is made after this.
pub async fn prepare(
    shared: &Shared,
    id: &str,
    config: &Config,
    credentials: Option<&Credentials>,
) -> anyhow::Result<()> {
    let record = Record {
        source: plain::within(
            shared.listing.time,
            plain::check_bucket(shared, config, credentials),
        )
        .await?,
        committing: false,
        listed: false,
        files: 0,
        bytes: 0,
        complete: false,
        verified_at: None,
        deleting: false,
        source_deleted: None,
        hidden: Hidden::default(),
        left_out: Vec::new(),
    };

    put_record(shared.store.as_ref(), id, &record).await
}

/// Bytes of a bucket extent of a managed disk: from the copy once the import of `origin`, the
/// disk the extent came from, made one, from the bucket before. A bucket read that fails falls
/// back on the copy, which may have been made meanwhile.
pub async fn read(
    shared: &Shared,
    origin: Option<&String>,
    source: &Source,
    extent: &Extent,
) -> Result<Vec<u8>, Refusal> {
    let (Some(origin), Some(etag)) = (origin, &source.etag) else {
        return Err(disk::storage(
            "a file points into a bucket it does not have",
        ));
    };
    let name = copy_name(&source.key, etag);
    let live = lock(&shared.imports).get(origin).and_then(Weak::upgrade);
    let mut failed = None;
    if let Some(import) = live.filter(|import| !import.copied(&name)) {
        match import.source.read(origin, source, extent).await {
            Ok(bytes) => return Ok(bytes),
            Err(refusal) => failed = Some(refusal),
        }
    }
    let options = GetOptions {
        range: Some(GetRange::Bounded(extent.off..extent.off + extent.len)),
        ..GetOptions::default()
    };
    let copy = path(origin, &format!("obj/{name}"));
    let bytes = match shared.store.get_opts(&copy, options).await {
        Ok(got) => got.bytes().await.map_err(disk::storage)?,
        Err(object_store::Error::NotFound { .. }) => {
            return Err(failed.unwrap_or_else(|| {
                eprintln!(
                    "file-system: disk {origin}: {} is neither copied nor readable from the bucket",
                    source.key
                );
                Refusal::new(libc::EIO, "storage error")
            }));
        }
        Err(error) => return Err(disk::storage(error)),
    };
    if bytes.len() as u64 != extent.len {
        return Err(disk::storage(format!(
            "disk {origin}: the copy of {} is shorter than the file",
            source.key
        )));
    }

    Ok(bytes.to_vec())
}

/// The copier of one disk's import: runs until every file is copied or the disk closes. It lists the
/// bucket itself when the create that should have was cut off.
pub async fn run(disk: Arc<Disk>, store: Arc<dyn ObjectStore>) {
    let Some(import) = disk.import.clone() else {
        return;
    };
    let mut backoff = MIN_BACKOFF;
    while !disk.stopped() && !import.halted.load(Ordering::SeqCst) {
        let asked = import.source_config();
        let listed = match import.source.bucket() {
            Ok(_) => tokio::select! {
                listed = import.list(&disk, store.as_ref(), &asked) => listed,
                // The disk closes, or a create came with new credentials and lists it.
                _ = import.kick.notified() => continue,
            },
            Err(_) => Ok(()),
        };
        let passed = match listed {
            Ok(()) => import.pass(&disk, &store).await,
            Err(error) => Err(error),
        };
        let wait = match passed {
            Ok(true) => return,
            Ok(false) => {
                backoff = MIN_BACKOFF;
                RECHECK
            }
            Err(error) => {
                eprintln!("file-system: disk {}: import: {error:#}", disk.id);
                backoff = (backoff * 2).min(MAX_BACKOFF);
                backoff
            }
        };
        tokio::select! {
            _ = import.kick.notified() => {}
            _ = tokio::time::sleep(wait) => {}
        }
    }
}

fn named(left_out: &[Listed]) -> Vec<Skipped> {
    let listed = left_out.iter().take(MAX_LISTED);

    listed.map(|file| skipped(&file.key, LEFT_OUT)).collect()
}

/// Checks one file for `verify`; Err says what does not match.
async fn check(
    disk: &str,
    store: &dyn ObjectStore,
    bucket: &Bucket,
    file: &Listed,
    deleting: bool,
) -> Result<(), Skipped> {
    let mismatch = |why: &str| skipped(&file.key, why);
    let name = copy_name(&file.key, &file.etag);
    let sum: Sum = match store.get(&path(disk, &format!("sum/{name}"))).await {
        Ok(got) => {
            let bytes = got
                .bytes()
                .await
                .map_err(|_| mismatch("cannot read its checksum"))?;
            serde_json::from_slice(&bytes).map_err(|_| mismatch("its checksum is damaged"))?
        }
        Err(_) => return Err(mismatch("no checksum recorded")),
    };
    if sum.key != file.key || sum.etag != file.etag || sum.size != file.size {
        return Err(mismatch("its checksum is for another object"));
    }
    let mut hasher = Sha256::new();
    let mut size = 0;
    let got = store
        .get(&path(disk, &format!("obj/{name}")))
        .await
        .map_err(|_| mismatch("no copy in the store"))?;
    let mut chunks = got.into_stream();
    while let Some(chunk) = chunks.next().await {
        let chunk = chunk.map_err(|_| mismatch("cannot read its copy"))?;
        hasher.update(&chunk);
        size += chunk.len() as u64;
    }
    if size != file.size || hex(&hasher.finalize()) != sum.sha256 {
        return Err(mismatch("the copy does not match its checksum"));
    }
    let key = plain::object_path(&file.key).map_err(|_| mismatch("not a valid key"))?;
    let found = bucket.store.head(&key).await;
    match bucket.or_absent(&key, found).await {
        Ok(meta) if same_etag(meta.e_tag.as_deref(), &file.etag) && meta.size == file.size => {
            Ok(())
        }
        Ok(_) => Err(mismatch(
            "changed in the bucket after the import began: deleting it would lose that change",
        )),
        Err(object_store::Error::NotFound { .. }) if deleting => Ok(()),
        Err(object_store::Error::NotFound { .. }) => Err(mismatch("gone from the bucket")),
        Err(error) => Err(mismatch(&bucket.scrub(error))),
    }
}

/// Copies one object of the listing into the store, then records its checksum. The object is
/// read on the condition that it has the etag listed, so the copy is that object or nothing.
async fn copy(
    disk: &str,
    store: &dyn ObjectStore,
    bucket: &Bucket,
    file: &Listed,
) -> Result<(), Failed> {
    let retry = |error: &dyn std::fmt::Display| Failed::Retry(error.to_string());
    let key = plain::object_path(&file.key).map_err(|error| retry(&error))?;
    let options = GetOptions {
        if_match: Some(file.etag.clone()),
        ..GetOptions::default()
    };
    let got = bucket.store.get_opts(&key, options).await;
    let got = match bucket.or_absent(&key, got).await {
        Ok(got) => got,
        Err(object_store::Error::Precondition { .. } | object_store::Error::NotFound { .. }) => {
            return Err(Failed::Changed);
        }
        Err(error) => return Err(retry(&error)),
    };
    let name = copy_name(&file.key, &file.etag);
    let to = path(disk, &format!("obj/{name}"));
    let mut hasher = Sha256::new();
    let size;
    if file.size <= SINGLE_PUT_BYTES {
        let bytes = got.bytes().await.map_err(|error| retry(&error))?;
        hasher.update(&bytes);
        size = bytes.len() as u64;
        if size == file.size {
            store
                .put(&to, bytes.into())
                .await
                .map_err(|error| retry(&error))?;
        }
    } else {
        let part = plain::part_bytes(file.size);
        let in_flight = (COPY_BUFFER_BYTES / part).max(1) as usize;
        let upload = store
            .put_multipart(&to)
            .await
            .map_err(|error| retry(&error))?;
        let mut writer = WriteMultipart::new_with_chunk_size(upload, part as usize);
        let mut chunks = got.into_stream();
        let mut read = 0;
        let streamed: Result<(), Failed> = async {
            while let Some(chunk) = chunks.next().await {
                let chunk: Bytes = chunk.map_err(|error| retry(&error))?;
                writer
                    .wait_for_capacity(in_flight)
                    .await
                    .map_err(|error| retry(&error))?;
                hasher.update(&chunk);
                read += chunk.len() as u64;
                writer.write(&chunk);
            }

            Ok(())
        }
        .await;
        size = read;
        if streamed.is_err() || size != file.size {
            let _ = writer.abort().await;
            streamed?;
        } else {
            writer.finish().await.map_err(|error| retry(&error))?;
        }
    }
    if size != file.size {
        return Err(Failed::Changed);
    }
    let sum = Sum {
        key: file.key.clone(),
        etag: file.etag.clone(),
        size: size,
        sha256: hex(&hasher.finalize()),
    };
    let sum = serde_json::to_vec(&sum).map_err(|error| retry(&error))?;
    store
        .put(&path(disk, &format!("sum/{name}")), sum.into())
        .await
        .map_err(|error| retry(&error))?;

    Ok(())
}

/// The name a copy and its checksum go by: the same for the same key and etag.
fn copy_name(key: &str, etag: &str) -> String {
    let digest = Sha256::new()
        .chain_update(key.as_bytes())
        .chain_update([0])
        .chain_update(etag.trim_matches('"').as_bytes())
        .finalize();

    hex(&digest[..16])
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Where the import of disk `disk` keeps `name` in the store.
fn path(disk: &str, name: &str) -> Path {
    Path::from(format!("disks/{disk}/import/{name}"))
}

async fn put_record(store: &dyn ObjectStore, disk: &str, record: &Record) -> anyhow::Result<()> {
    store
        .put(&path(disk, "state"), serde_json::to_vec(record)?.into())
        .await?;

    Ok(())
}

fn same_etag(found: Option<&str>, listed: &str) -> bool {
    found.is_some_and(|found| found.trim_matches('"') == listed.trim_matches('"'))
}

fn skipped(key: &str, why: &str) -> Skipped {
    Skipped {
        key: key.to_string(),
        reason: why.to_string(),
    }
}
