//! The memory that requests may take while they arrive (`--max-receive-bytes`). A frame or body
//! over `SMALL_BYTES` gets room for its length before it is read and gives it back once it is
//! handled. A disk gets a part of the whole only, so a flood on one leaves room for others.
//!
//! Mount frames and HTTP bodies have a half each. An HTTP edit holds its body while it waits for
//! mounts to send what they hold; a mount frame is handled without waiting for another request.
//! So mount frames always get their turn, and with them everything that waits for one.

use super::conn::MAX_REQUEST_BYTES;
use super::lock;
use super::table::Refusal;
use std::collections::HashMap;
use std::path::Path;
use std::sync::{Arc, Mutex};
use std::time::Duration;
use tokio::sync::{OwnedSemaphorePermit, Semaphore};

/// The least `--max-receive-bytes`: in each half, room for the largest request on two disks.
pub const LEAST_BYTES: usize = 4 * MAX_REQUEST_BYTES;
/// A request up to this size waits for no room: the connection limits bound how many there are.
pub const SMALL_BYTES: usize = 64 << 10;
/// How long an HTTP request waits for room before it is told to come back.
const HTTP_WAIT: Duration = Duration::from_secs(5);
/// The part of a half that one disk may take, when that is room for the largest request.
const DISK_PART: usize = 8;

pub struct Budget {
    pub http: Pool,
    pub mounts: Pool,
}

/// One half of the budget.
pub struct Pool {
    all: Arc<Semaphore>,
    bytes: usize,
    /// What is left of the part of each disk that has or waits for room.
    disks: Mutex<HashMap<String, Arc<Semaphore>>>,
}

/// Room for one request, given back when dropped.
pub struct Room {
    _all: OwnedSemaphorePermit,
    _disk: OwnedSemaphorePermit,
}

impl Budget {
    pub fn new(bytes: usize) -> Budget {
        Budget {
            http: Pool::new(bytes / 2),
            mounts: Pool::new(bytes / 2),
        }
    }

    /// The bytes requests have room for now.
    pub fn taken(&self) -> usize {
        self.http.taken() + self.mounts.taken()
    }
}

impl Pool {
    fn new(bytes: usize) -> Pool {
        let bytes = bytes.min(Semaphore::MAX_PERMITS);

        Pool {
            all: Arc::new(Semaphore::new(bytes)),
            bytes: bytes,
            disks: Mutex::default(),
        }
    }

    /// Waits for room for `bytes` of a request to `disk`, in turn. None for a small request.
    pub async fn take(&self, disk: &str, bytes: usize) -> Option<Room> {
        if bytes <= SMALL_BYTES {
            return None;
        }
        let part = (self.bytes / DISK_PART).max(MAX_REQUEST_BYTES);
        let of_disk = {
            let mut disks = lock(&self.disks);
            disks.retain(|_, left| Arc::strong_count(left) > 1);
            let left = disks.entry(disk.to_string());

            left.or_insert_with(|| Arc::new(Semaphore::new(part)))
                .clone()
        };
        let bytes = bytes.min(MAX_REQUEST_BYTES) as u32;

        Some(Room {
            _disk: of_disk.acquire_many_owned(bytes).await.ok()?,
            _all: self.all.clone().acquire_many_owned(bytes).await.ok()?,
        })
    }

    /// `take` for an HTTP request: refused after `HTTP_WAIT`.
    pub async fn take_soon(&self, disk: &str, bytes: usize) -> Result<Option<Room>, Refusal> {
        let taken = tokio::time::timeout(HTTP_WAIT, self.take(disk, bytes)).await;

        taken.map_err(|_| Refusal::new(libc::EAGAIN, "too many large requests, try again"))
    }

    fn taken(&self) -> usize {
        self.bytes - self.all.available_permits()
    }
}

/// A quarter of the memory this process can still get, from the machine or its cgroups.
pub fn default_bytes() -> usize {
    let read = |path: &Path| std::fs::read_to_string(path).ok();
    let available = read(Path::new("/proc/meminfo")).and_then(|text| {
        let line = text
            .lines()
            .find(|line| line.starts_with("MemAvailable:"))?;
        let kib: usize = line.split_whitespace().nth(1)?.parse().ok()?;

        Some(kib << 10)
    });
    let group = read(Path::new("/proc/self/cgroup")).unwrap_or_default();
    let group = group.lines().find_map(|line| line.strip_prefix("0::/"));
    let groups = Path::new("/sys/fs/cgroup").join(group.unwrap_or_default());
    let limits = groups.ancestors().filter_map(|dir| {
        let limit = read(&dir.join("memory.max"))?;

        limit.trim().parse().ok()
    });
    let least = limits.chain(available).min();

    least.map_or(LEAST_BYTES, |bytes: usize| (bytes / 4).max(LEAST_BYTES))
}
