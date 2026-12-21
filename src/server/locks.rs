//! POSIX record locks and flock across the mounts of one disk. They live in memory only: a
//! server restart forgets them. A mount's locks go when it says goodbye, and `GRACE` after its
//! last connection ended otherwise, unless it connects again by then.

use super::lease::GRACE;
use crate::proto::Ino;
use std::collections::HashMap;
use std::time::Instant;

/// Locks the server keeps for one mount, and for all mounts of one disk: a lock past either is
/// refused with ENOLCK.
pub const MAX_CLIENT_LOCKS: usize = 10_000;
pub const MAX_DISK_LOCKS: usize = 100_000;
const UNLOCK: i32 = libc::F_UNLCK;
const WRITE: i32 = libc::F_WRLCK;

/// The locks of one disk, and the mounts that hold them.
#[derive(Default)]
pub struct Locks {
    held: HashMap<Ino, Vec<Held>>,
    /// How many locks each mount holds, and all of them.
    counts: HashMap<String, usize>,
    total: usize,
    mounts: HashMap<String, Mount>,
}

/// One lock: who holds it, bytes `start..=end`, `READ` or `WRITE`, and the holder's pid.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Held {
    pub client: String,
    pub owner: u64,
    pub start: u64,
    pub end: u64,
    pub typ: i32,
    pub pid: u32,
}

/// Why a lock was not taken: the lock of another owner in the way, or too many held.
#[derive(Debug, PartialEq, Eq)]
pub enum Denied {
    Conflict(Held),
    TooMany,
}

/// A mount's open connections and when the last of them ended.
#[derive(Default)]
struct Mount {
    connections: usize,
    left: Option<Instant>,
}

impl Locks {
    /// A connection of `client` came in: its locks stay.
    pub fn joined(&mut self, client: &str) {
        let mount = self.mounts.entry(client.to_string()).or_default();
        mount.connections += 1;
        mount.left = None;
    }

    /// A connection of `client` ended. With `clean` (a goodbye) and no other connection left,
    /// its locks go now; otherwise they go `GRACE` after its last connection ended.
    pub fn left(&mut self, client: &str, clean: bool, now: Instant) {
        let Some(mount) = self.mounts.get_mut(client) else {
            return;
        };
        mount.connections = mount.connections.saturating_sub(1);
        if mount.connections > 0 {
            return;
        }
        mount.left = Some(now);
        if clean {
            self.forget(client);
        }
    }

    /// Sets, changes or (`UNLOCK`) drops the lock of `lock.client` and `lock.owner` on
    /// `start..=end` of `ino`, as fcntl does: what the owner held there is replaced. The lock
    /// of another owner that stands in the way when it is not taken, or `TooMany` when it would
    /// leave the mount or the disk with more locks than the caps, as an unlock in the middle of
    /// a range may too.
    pub fn set(&mut self, ino: Ino, lock: Held, now: Instant) -> Result<(), Denied> {
        self.expire(now);
        if lock.typ != UNLOCK
            && let Some(conflict) = self.conflict(ino, &lock)
        {
            return Err(Denied::Conflict(conflict));
        }
        let held = self.held.get(&ino).map_or(&[][..], Vec::as_slice);
        let before = held.len();
        let mut kept = Vec::with_capacity(before + 2);
        for other in held.iter().cloned() {
            let mine = other.client == lock.client && other.owner == lock.owner;
            if !mine || other.end < lock.start || other.start > lock.end {
                kept.push(other);
                continue;
            }
            if other.start < lock.start {
                kept.push(Held {
                    end: lock.start - 1,
                    ..other.clone()
                });
            }
            if other.end > lock.end {
                kept.push(Held {
                    start: lock.end + 1,
                    ..other
                });
            }
        }
        let client = lock.client.clone();
        if lock.typ != UNLOCK {
            kept.push(lock);
        }
        let mine = self.counts.get(&client).copied().unwrap_or(0);
        let (mine_after, total_after) =
            (mine + kept.len() - before, self.total + kept.len() - before);
        let grows = kept.len() > before;
        if grows && (mine_after > MAX_CLIENT_LOCKS || total_after > MAX_DISK_LOCKS) {
            return Err(Denied::TooMany);
        }
        self.total = total_after;
        self.counts.insert(client, mine_after);
        match kept.is_empty() {
            true => self.held.remove(&ino),
            false => self.held.insert(ino, kept),
        };

        Ok(())
    }

    /// The lock of another owner that would stand in the way of `lock` on `ino`, as F_GETLK
    /// asks.
    pub fn test(&mut self, ino: Ino, lock: &Held, now: Instant) -> Option<Held> {
        self.expire(now);

        self.conflict(ino, lock)
    }

    fn conflict(&self, ino: Ino, lock: &Held) -> Option<Held> {
        let held = self.held.get(&ino)?;
        let found = held.iter().find(|other| {
            let theirs = other.client != lock.client || other.owner != lock.owner;
            let overlap = other.start <= lock.end && lock.start <= other.end;

            theirs && overlap && (other.typ == WRITE || lock.typ == WRITE)
        });

        found.cloned()
    }

    /// Drops the locks of mounts gone for the grace.
    fn expire(&mut self, now: Instant) {
        let gone: Vec<String> = self
            .mounts
            .iter()
            .filter(|(_, mount)| mount.left.is_some_and(|left| now >= left + GRACE))
            .map(|(client, _)| client.clone())
            .collect();
        for client in gone {
            self.forget(&client);
        }
    }

    fn forget(&mut self, client: &str) {
        self.mounts.remove(client);
        if self.counts.remove(client).unwrap_or(0) == 0 {
            return;
        }
        for held in self.held.values_mut() {
            held.retain(|lock| lock.client != client);
        }
        self.total = self.held.values().map(Vec::len).sum();
        self.held.retain(|_, held| !held.is_empty());
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    const READ: i32 = libc::F_RDLCK;

    fn lock(client: &str, start: u64, end: u64, typ: i32) -> Held {
        Held {
            client: client.to_string(),
            owner: 1,
            start: start,
            end: end,
            typ: typ,
            pid: 7,
        }
    }

    #[test]
    fn locks_exclude_split_and_go_with_their_mount() {
        let now = Instant::now();
        let mut locks = Locks::default();
        locks.joined("a");
        locks.joined("b");
        locks.set(9, lock("a", 0, 99, WRITE), now).unwrap();
        assert_eq!(
            locks.set(9, lock("b", 50, 60, READ), now),
            Err(Denied::Conflict(lock("a", 0, 99, WRITE)))
        );
        locks.set(9, lock("b", 100, 200, WRITE), now).unwrap();
        locks.set(9, lock("a", 40, 69, UNLOCK), now).unwrap();
        locks.set(9, lock("b", 50, 60, READ), now).unwrap();
        assert!(locks.test(9, &lock("b", 0, 39, READ), now).is_some());
        locks.set(9, lock("a", 0, 0, READ), now).unwrap();
        assert!(locks.test(9, &lock("b", 0, 0, READ), now).is_none());
        assert!(locks.test(9, &lock("b", 1, 1, READ), now).is_some());

        locks.left("a", false, now);
        assert!(locks.test(9, &lock("b", 0, 39, WRITE), now).is_some());
        let later = now + GRACE + Duration::from_millis(1);
        assert!(locks.test(9, &lock("b", 0, 39, WRITE), later).is_none());
        locks.joined("c");
        locks.left("b", true, now);
        assert!(locks.test(9, &lock("c", 0, u64::MAX, WRITE), now).is_none());
    }

    /// A mount that holds as many locks as it may gets no more, also not by splitting one, and
    /// others still do; what it gives up it may take again.
    #[test]
    fn locks_are_capped_per_mount_and_per_disk() {
        let now = Instant::now();
        let mut locks = Locks::default();
        for client in 0..MAX_DISK_LOCKS / MAX_CLIENT_LOCKS {
            let name = format!("c{client}");
            locks.joined(&name);
            for at in 0..MAX_CLIENT_LOCKS as u64 {
                let ino = at + 2 + (client * MAX_CLIENT_LOCKS) as u64;
                locks.set(ino, lock(&name, 0, 9, WRITE), now).unwrap();
            }
            let full = locks.set(1, lock(&name, 0, 9, READ), now);
            assert_eq!(full, Err(Denied::TooMany));
        }
        let split = locks.set(2, lock("c0", 4, 5, UNLOCK), now);
        assert_eq!(split, Err(Denied::TooMany));
        locks.joined("late");
        assert_eq!(
            locks.set(1, lock("late", 0, 9, READ), now),
            Err(Denied::TooMany)
        );
        locks.set(2, lock("c0", 0, 9, UNLOCK), now).unwrap();
        locks.set(1, lock("late", 0, 9, READ), now).unwrap();
        locks.left("c1", true, now);
        assert_eq!(locks.total, MAX_DISK_LOCKS - MAX_CLIENT_LOCKS);
        locks.set(1, lock("c0", 0, 9, READ), now).unwrap();
    }
}
