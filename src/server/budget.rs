//! The memory that requests may take while they arrive (`--max-receive-bytes`). A frame or body
//! over `SMALL_BYTES` gets room for its length before it is read and gives it back once it is
//! handled. A disk gets a part of the whole only, so a flood on one leaves room for others.
//!
//! Mount frames and HTTP bodies have a half each. An HTTP edit holds its body while it waits for
//! mounts to send what they hold; a mount frame is handled without waiting for another request.
//! So mount frames always get their turn, and with them everything that waits for one.
//!
//! Room is held while a request arrives, so a sender has to keep a pace (`Pace`), and a body that
//! does not say how long it is takes room as it grows (`Growing`).
//!
//! Large answers have room of their own (`--max-send-bytes`), from before they are read until they
//! are sent. No request waits for an answer to go out, so the two never wait for each other; a
//! client that stops reading loses its connection (`conn::cut_stuck`), and with it the room.

use super::conn::MAX_REQUEST_BYTES;
use super::lock;
use super::table::Refusal;
use bytes::Bytes;
use std::collections::HashMap;
use std::path::Path;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};
use tokio::sync::{OwnedSemaphorePermit, Semaphore};

/// The least `--max-receive-bytes`: in each half, room for the largest request on two disks.
pub const LEAST_RECEIVE_BYTES: usize = 4 * MAX_REQUEST_BYTES;
/// The least `--max-send-bytes`: room for the largest answer on two disks.
pub const LEAST_SEND_BYTES: usize = 2 * MAX_ANSWER_BYTES;
/// The most room one answer takes. Only the whole tree of a large disk, which no mount asks for any
/// more, can be larger.
const MAX_ANSWER_BYTES: usize = 32 << 20;
/// A request up to this size waits for no room: the connection limits bound how many there are.
pub const SMALL_BYTES: usize = 64 << 10;
/// How long an HTTP request waits for room before it is told to come back.
const HTTP_WAIT: Duration = Duration::from_secs(5);
/// What a sender has to bring in every `SLOW_AFTER` the server waits for it, or in `--idle-secs`
/// when that is less.
const SLOW_BYTES: usize = 256 << 10;
const SLOW_AFTER: Duration = Duration::from_secs(30);
/// The part of a half that one disk may take, when that is room for the largest request.
const DISK_PART: usize = 8;

pub struct Budget {
    pub answers: Pool,
    pub http: Pool,
    pub mounts: Pool,
}

/// Room that disks share.
pub struct Pool {
    all: Arc<Semaphore>,
    bytes: usize,
    /// The most one request takes, and the least a disk's part is.
    largest: usize,
    /// What is left of the part of each disk that has or waits for room.
    disks: Mutex<HashMap<String, Arc<Semaphore>>>,
}

/// Room for one request, given back when dropped.
pub struct Room {
    _all: OwnedSemaphorePermit,
    _disk: OwnedSemaphorePermit,
}

/// Room for a body of unknown length, which grows as its bytes arrive.
#[derive(Default)]
pub struct Growing {
    bytes: usize,
    rooms: Vec<Room>,
}

/// How long the server still waits for a sender that brings next to nothing. Only the time spent
/// waiting for its bytes counts.
pub struct Pace {
    brought: usize,
    left: Duration,
    window: Duration,
}

impl Budget {
    pub fn new(receive: usize, send: usize) -> Budget {
        Budget {
            answers: Pool::new(send, MAX_ANSWER_BYTES),
            http: Pool::new(receive / 2, MAX_REQUEST_BYTES),
            mounts: Pool::new(receive / 2, MAX_REQUEST_BYTES),
        }
    }
}

impl Pool {
    fn new(bytes: usize, largest: usize) -> Pool {
        let bytes = bytes.min(Semaphore::MAX_PERMITS);

        Pool {
            all: Arc::new(Semaphore::new(bytes)),
            bytes: bytes,
            largest: largest,
            disks: Mutex::default(),
        }
    }

    /// Waits for room for `bytes` of a request to `disk`, in turn. None for a small request.
    pub async fn take(&self, disk: &str, bytes: usize) -> Option<Room> {
        if bytes <= SMALL_BYTES {
            return None;
        }
        let part = (self.bytes / DISK_PART).max(self.largest);
        let of_disk = {
            let mut disks = lock(&self.disks);
            disks.retain(|_, left| Arc::strong_count(left) > 1);
            let left = disks.entry(disk.to_string());

            left.or_insert_with(|| Arc::new(Semaphore::new(part)))
                .clone()
        };
        let bytes = bytes.min(self.largest) as u32;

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

    /// The bytes that have room now.
    pub fn taken(&self) -> usize {
        self.bytes - self.all.available_permits()
    }
}

impl Growing {
    /// Makes room for `bytes` in all, of the `most` the body may take, twice what it had or more.
    /// Refused as `take_soon` is; what it had before stays until it is dropped.
    pub async fn reach(
        &mut self,
        pool: &Pool,
        disk: &str,
        bytes: usize,
        most: usize,
    ) -> Result<(), Refusal> {
        if bytes <= self.bytes.max(SMALL_BYTES) {
            return Ok(());
        }
        let goal = bytes.max(2 * self.bytes).min(most);
        let more = goal.saturating_sub(self.bytes);
        self.rooms.extend(pool.take_soon(disk, more).await?);
        self.bytes = goal;

        Ok(())
    }
}

impl Pace {
    /// The pace of one request, on a server that closes a silent connection after `idle`.
    pub fn new(idle: Duration) -> Pace {
        let window = idle.min(SLOW_AFTER);

        Pace {
            brought: 0,
            left: window,
            window: window,
        }
    }

    /// Notes that `bytes` came.
    pub fn brought(&mut self, bytes: usize) {
        self.brought += bytes;
        if self.brought >= SLOW_BYTES {
            self.brought = 0;
            self.left = self.window;
        }
    }

    /// Waits for `next` bytes of the sender. None when it is too slow.
    pub async fn wait<T>(&mut self, next: impl Future<Output = T>) -> Option<T> {
        let asked = Instant::now();
        let came = tokio::time::timeout(self.left, next).await.ok()?;
        self.left = self.left.saturating_sub(asked.elapsed());

        Some(came)
    }
}

/// The memory this process can still get: the machine's, or less when its cgroup or one above it
/// has a limit, as a container's does. `root` is `/`.
pub fn available(root: &Path) -> Option<usize> {
    let read = |path: &str| std::fs::read_to_string(root.join(path)).ok();
    let machine = read("proc/meminfo").and_then(|text| {
        let mut lines = text.lines();
        let line = lines.find(|line| line.starts_with("MemAvailable:"))?;
        let kib: usize = line.split_whitespace().nth(1)?.parse().ok()?;

        Some(kib << 10)
    });
    let group = read("proc/self/cgroup").unwrap_or_default();
    let group = group.lines().find_map(|line| line.strip_prefix("0::/"));
    let group = Path::new("sys/fs/cgroup").join(group.unwrap_or_default());
    let files = group.ancestors().map(|dir| dir.join("memory.max"));
    let first_version = "sys/fs/cgroup/memory/memory.limit_in_bytes";
    let limits = files
        .chain([first_version.into()])
        .filter_map(|file| read(file.to_str()?)?.trim().parse().ok());

    limits.chain(machine).min()
}

/// Bytes on their way out that keep their room until they are sent or dropped.
pub fn held(data: Vec<u8>, room: Option<Room>) -> Bytes {
    struct Held {
        data: Vec<u8>,
        _room: Option<Room>,
    }
    impl AsRef<[u8]> for Held {
        fn as_ref(&self) -> &[u8] {
            &self.data
        }
    }

    Bytes::from_owner(Held {
        data: data,
        _room: room,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A sender that brings enough is waited for as long as it takes; one that brings next to
    /// nothing gets one window in all, however often it brings that.
    #[tokio::test]
    async fn a_slow_sender_gets_one_window() {
        let window = Duration::from_millis(300);
        let nap = || tokio::time::sleep(window / 10);
        let mut pace = Pace::new(window);
        for _ in 0..20 {
            assert!(pace.wait(nap()).await.is_some());
            pace.brought(SLOW_BYTES / 3);
        }
        let mut naps = 0;
        while pace.wait(nap()).await.is_some() {
            pace.brought(1);
            naps += 1;
        }
        assert!((1..10).contains(&naps), "{naps}");
    }

    /// Room for a body of unknown length doubles, up to the most it may take, and goes at once.
    #[tokio::test]
    async fn room_grows_with_what_arrives() {
        let pool = Pool::new(100 << 20, 40 << 20);
        let mut room = Growing::default();
        let mut taken = Vec::new();
        for mib in [0, 1, 2, 3, 30, 40] {
            let reached = room.reach(&pool, "d", mib << 20, 40 << 20).await;
            assert!(reached.is_ok());
            taken.push(pool.taken() >> 20);
        }
        assert_eq!(taken, [0, 1, 2, 4, 30, 40]);
        drop(room);
        assert_eq!(pool.taken(), 0);
    }

    /// A container may use what its cgroup lets it, not what the host has.
    #[test]
    fn the_least_limit_counts() {
        let root = tempfile::tempdir().unwrap();
        let write = |path: &str, text: &str| {
            let path = root.path().join(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        };
        assert_eq!(available(root.path()), None);
        write("proc/meminfo", "MemTotal: 90 kB\nMemAvailable: 64 kB\n");
        assert_eq!(available(root.path()), Some(64 << 10));
        write("proc/self/cgroup", "0::/pod/box\n");
        write("sys/fs/cgroup/pod/box/memory.max", "max\n");
        assert_eq!(available(root.path()), Some(64 << 10));
        write("sys/fs/cgroup/pod/memory.max", "3000\n");
        assert_eq!(available(root.path()), Some(3000));
        write("proc/self/cgroup", "0::/\n");
        write("sys/fs/cgroup/memory.max", "2000\n");
        assert_eq!(available(root.path()), Some(2000));
        write("sys/fs/cgroup/memory/memory.limit_in_bytes", "1000\n");
        assert_eq!(available(root.path()), Some(1000));
    }
}
