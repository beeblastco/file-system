//! Local files under `--data-dir`. Per disk, `wal/<first seq>` holds segments that are not in
//! the store yet and is never evicted; `seg/<first seq>` holds copies of stored segments and
//! `bucket/<block>` blocks of a plain disk's bucket objects. Those two share one read cache
//! with a size cap.

use std::collections::{BTreeMap, HashMap};
use std::io;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, MutexGuard, PoisonError};
use tokio::sync::watch;

/// A disk, the number of a segment or bucket block, and true for a bucket block.
type Key = (String, u64, bool);

/// How far the download of a segment has got. `ended` is set when it stops, complete or not.
#[derive(Clone, Copy, Debug, Default)]
pub struct Fill {
    pub done: u64,
    pub ended: bool,
}

/// Size-capped, least-recently-used registry of the cached segment files.
pub struct SegCache {
    root: PathBuf,
    cap: u64,
    inner: Mutex<Inner>,
}

struct Entry {
    size: u64,
    tick: u64,
}

#[derive(Default)]
struct Inner {
    entries: HashMap<Key, Entry>,
    filling: HashMap<Key, watch::Receiver<Fill>>,
    order: BTreeMap<u64, Key>,
    tick: u64,
    total: u64,
}

impl SegCache {
    /// Marks a segment as being downloaded and returns the handle its progress is reported
    /// on. None when a download is already running.
    pub fn begin_fill(&self, disk: &str, obj: u64) -> Option<watch::Sender<Fill>> {
        let mut inner = self.lock();
        let key = (disk.to_string(), obj, false);
        if inner.filling.contains_key(&key) {
            return None;
        }
        let (sender, receiver) = watch::channel(Fill::default());
        inner.filling.insert(key, receiver);

        Some(sender)
    }

    /// Names of the disks that have a directory under the data dir.
    pub fn disks(&self) -> io::Result<Vec<String>> {
        std::fs::read_dir(self.root.join("disks"))?
            .map(|disk| Ok(disk?.file_name().to_string_lossy().into_owned()))
            .collect()
    }

    pub fn disk_dir(&self, disk: &str) -> PathBuf {
        self.root.join("disks").join(disk)
    }

    /// Forgets the cached segments of a deleted disk. The caller removes the files.
    pub fn drop_disk(&self, disk: &str) {
        let mut inner = self.lock();
        let keys: Vec<Key> = inner
            .entries
            .keys()
            .filter(|key| key.0 == disk)
            .cloned()
            .collect();
        for key in keys {
            inner.forget(&key);
        }
    }

    pub fn end_fill(&self, disk: &str, obj: u64) {
        self.lock().filling.remove(&(disk.to_string(), obj, false));
    }

    /// The progress of a running download of a segment, if there is one.
    pub fn fill(&self, disk: &str, obj: u64) -> Option<watch::Receiver<Fill>> {
        self.lock()
            .filling
            .get(&(disk.to_string(), obj, false))
            .cloned()
    }

    /// Where a block of a bucket object is kept. `block` names the object, its version and
    /// which bytes of it.
    pub fn block_path(&self, disk: &str, block: u64) -> PathBuf {
        self.disk_dir(disk)
            .join("bucket")
            .join(format!("{block:016x}"))
    }

    /// Registers a segment file that now sits at `seg_path`, then evicts old files over the cap.
    pub fn insert(&self, disk: &str, obj: u64, size: u64) {
        self.add((disk.to_string(), obj, false), size);
    }

    /// Registers a bucket block that now sits at `block_path`, then evicts old files over the cap.
    pub fn insert_block(&self, disk: &str, block: u64, size: u64) {
        self.add((disk.to_string(), block, true), size);
    }

    /// Scans `root` for segment files cached by an earlier run.
    pub fn open(root: &Path, cap: u64) -> io::Result<SegCache> {
        let cache = SegCache {
            root: root.to_path_buf(),
            cap: cap,
            inner: Mutex::new(Inner::default()),
        };
        std::fs::create_dir_all(root.join("disks"))?;
        for disk in std::fs::read_dir(root.join("disks"))? {
            let disk = disk?.file_name().to_string_lossy().into_owned();
            for (folder, block, radix) in [("seg", false, 10), ("bucket", true, 16)] {
                let Ok(files) = std::fs::read_dir(cache.disk_dir(&disk).join(folder)) else {
                    continue;
                };
                for file in files {
                    let file = file?;
                    let name = file.file_name().to_string_lossy().into_owned();
                    match u64::from_str_radix(&name, radix) {
                        Ok(number) => {
                            cache.add((disk.clone(), number, block), file.metadata()?.len())
                        }
                        Err(_) => std::fs::remove_file(file.path())?,
                    }
                }
            }
        }

        Ok(cache)
    }

    /// Where a segment is written while it downloads.
    pub fn part_path(&self, disk: &str, obj: u64) -> PathBuf {
        self.seg_path(disk, obj).with_extension("part")
    }

    /// Drops one cached segment and its file.
    pub fn remove(&self, disk: &str, obj: u64) {
        self.lock().forget(&(disk.to_string(), obj, false));
        let _ = std::fs::remove_file(self.seg_path(disk, obj));
    }

    pub fn seg_path(&self, disk: &str, obj: u64) -> PathBuf {
        self.disk_dir(disk).join("seg").join(format!("{obj:020}"))
    }

    /// Marks a cached segment as just used.
    pub fn touch(&self, disk: &str, obj: u64) {
        self.touch_key((disk.to_string(), obj, false));
    }

    /// Marks a cached bucket block as just used.
    pub fn touch_block(&self, disk: &str, block: u64) {
        self.touch_key((disk.to_string(), block, true));
    }

    pub fn wal_path(&self, disk: &str, obj: u64) -> PathBuf {
        self.disk_dir(disk).join("wal").join(format!("{obj:020}"))
    }

    fn add(&self, key: Key, size: u64) {
        let mut inner = self.lock();
        inner.forget(&key);
        inner.tick += 1;
        let tick = inner.tick;
        inner.entries.insert(
            key.clone(),
            Entry {
                size: size,
                tick: tick,
            },
        );
        inner.order.insert(tick, key);
        inner.total += size;
        while inner.total > self.cap {
            let Some((_, oldest)) = inner.order.pop_first() else {
                break;
            };
            if let Some(entry) = inner.entries.remove(&oldest) {
                inner.total -= entry.size;
            }
            let _ = std::fs::remove_file(self.path(&oldest));
        }
    }

    fn touch_key(&self, key: Key) {
        let mut inner = self.lock();
        inner.tick += 1;
        let tick = inner.tick;
        let Some(entry) = inner.entries.get_mut(&key) else {
            return;
        };
        let old = std::mem::replace(&mut entry.tick, tick);
        inner.order.remove(&old);
        inner.order.insert(tick, key);
    }

    fn path(&self, key: &Key) -> PathBuf {
        match key.2 {
            true => self.block_path(&key.0, key.1),
            false => self.seg_path(&key.0, key.1),
        }
    }

    fn lock(&self) -> MutexGuard<'_, Inner> {
        self.inner.lock().unwrap_or_else(PoisonError::into_inner)
    }
}

impl Inner {
    fn forget(&mut self, key: &Key) {
        if let Some(entry) = self.entries.remove(key) {
            self.order.remove(&entry.tick);
            self.total -= entry.size;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn evicts_the_least_recently_used_file() {
        let dir = tempfile::tempdir().unwrap();
        let cache = SegCache::open(dir.path(), 25).unwrap();
        std::fs::create_dir_all(cache.disk_dir("d").join("seg")).unwrap();
        for obj in 1..=3 {
            std::fs::write(cache.seg_path("d", obj), [0u8; 10]).unwrap();
        }

        cache.insert("d", 1, 10);
        cache.insert("d", 2, 10);
        cache.touch("d", 1);
        cache.insert("d", 3, 10);
        assert!(cache.seg_path("d", 1).exists());
        assert!(!cache.seg_path("d", 2).exists());
        assert!(cache.seg_path("d", 3).exists());

        let reopened = SegCache::open(dir.path(), 25).unwrap();
        assert_eq!(reopened.lock().total, 20);
    }
}
