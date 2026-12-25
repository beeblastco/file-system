//! What the latest commits of a disk touched, kept in memory so a mount can ask what other
//! clients changed since a seq, and the admin change feed which paths. A caller that asks for
//! more than is kept reloads the whole tree.

use super::table::{LogOp, PlainOp, Table};
use crate::proto::{Ino, Kind, Op, Overwrite};
use std::collections::{BTreeMap, VecDeque};

const MAX_ENTRIES: usize = 4096;
const MAX_INOS: usize = 1 << 20;
/// A pull that would name more inodes than this is answered with "reload the tree".
const MAX_PULL_INOS: usize = 20_000;
const MAX_RANGES: usize = 64;

/// What the change feed answers for one stretch of commits: the inodes they touched and the
/// ones they made, and the paths they removed, oldest first; `to` is the last seq covered.
pub struct Feed {
    pub touched: Vec<Ino>,
    pub made: Vec<Ino>,
    pub gone: Vec<(String, Kind)>,
    pub to: u64,
}

/// The inodes the commits after `floor` touched, oldest first.
pub struct Changes {
    entries: VecDeque<Entry>,
    floor: u64,
    inos: usize,
}

/// What one commit touched. `writer` is the mount client behind it, None for the admin API.
/// `made` are the inodes it created; `gone` the paths it removed or renamed away, with their
/// kind, as they were before it.
pub struct Entry {
    cut: Vec<Ino>,
    gone: Vec<(String, Kind)>,
    made: Vec<Ino>,
    seq: u64,
    touched: Vec<Ino>,
    writer: Option<String>,
    written: Vec<(Ino, u64, u64)>,
}

impl Changes {
    /// An empty history for a disk whose head is `seq`.
    pub fn starting_at(seq: u64) -> Changes {
        Changes {
            entries: VecDeque::new(),
            floor: seq,
            inos: 0,
        }
    }

    /// True when anyone but `client_id` changed the tree after seq `since`, or when the history
    /// does not reach back that far.
    pub fn foreign_since(&self, since: u64, client_id: &str) -> bool {
        let mut newer = self
            .entries
            .iter()
            .rev()
            .take_while(|entry| entry.seq > since);

        since < self.floor || newer.any(|entry| entry.writer.as_deref() != Some(client_id))
    }

    /// Adds the newest commit and forgets the oldest ones when the history is full.
    pub fn push(&mut self, mut entry: Entry) {
        entry.touched.sort_unstable();
        entry.touched.dedup();
        self.inos += entry.touched.len();
        self.entries.push_back(entry);
        while self.entries.len() > MAX_ENTRIES || self.inos > MAX_INOS {
            let Some(oldest) = self.entries.pop_front() else {
                break;
            };
            self.inos -= oldest.touched.len();
            self.floor = oldest.seq;
        }
    }

    /// The oldest seq a change feed or a pull can start from.
    pub fn floor(&self) -> u64 {
        self.floor
    }

    /// What the commits after `since` touched, from the oldest on, stopping at the end of the
    /// commit that brings the inodes and paths to `limit` or more; `to` is `head` once every
    /// commit is in. None when `since` is older than the history.
    pub fn feed(&self, since: u64, head: u64, limit: usize) -> Option<Feed> {
        if since < self.floor {
            return None;
        }
        let mut feed = Feed {
            touched: Vec::new(),
            made: Vec::new(),
            gone: Vec::new(),
            to: head,
        };
        let mut covered = since;
        for entry in self.entries.iter().filter(|entry| entry.seq > since) {
            if feed.touched.len() + feed.gone.len() >= limit {
                feed.to = covered;
                break;
            }
            feed.touched.extend(&entry.touched);
            feed.made.extend(&entry.made);
            feed.gone.extend(entry.gone.iter().cloned());
            covered = entry.seq;
        }

        Some(feed)
    }

    /// Forgets everything: the tree at `seq` was replaced as a whole.
    pub fn reset(&mut self, seq: u64) {
        *self = Changes::starting_at(seq);
    }

    /// The inodes that anyone but `client_id` changed after seq `since`, and which of their
    /// bytes were overwritten. None when `since` is older than the history, ahead of `head`,
    /// or the answer would be too long.
    pub fn since(
        &self,
        since: u64,
        head: u64,
        client_id: &str,
    ) -> Option<BTreeMap<Ino, Overwrite>> {
        if since < self.floor || since > head {
            return None;
        }
        let mut changed = BTreeMap::new();
        let foreign = self
            .entries
            .iter()
            .filter(|entry| entry.seq > since && entry.writer.as_deref() != Some(client_id));
        for entry in foreign {
            for ino in &entry.touched {
                changed.entry(*ino).or_insert(Overwrite::Nothing);
            }
            for (ino, offset, len) in &entry.written {
                match changed.entry(*ino).or_insert(Overwrite::Nothing) {
                    Overwrite::Ranges(ranges) if ranges.len() < MAX_RANGES => {
                        ranges.push((*offset, *len));
                    }
                    Overwrite::All => {}
                    data @ Overwrite::Ranges(_) => *data = Overwrite::All,
                    data @ Overwrite::Nothing => *data = Overwrite::Ranges(vec![(*offset, *len)]),
                }
            }
            for ino in &entry.cut {
                changed.insert(*ino, Overwrite::All);
            }
            if changed.len() > MAX_PULL_INOS {
                return None;
            }
        }

        Some(changed)
    }
}

impl Entry {
    pub fn new(seq: u64, writer: Option<String>) -> Entry {
        Entry {
            cut: Vec::new(),
            gone: Vec::new(),
            made: Vec::new(),
            seq: seq,
            touched: Vec::new(),
            writer: writer,
            written: Vec::new(),
        }
    }

    /// Notes what `op` is about to change. Call it with the table as it is before the op.
    pub fn note(&mut self, table: &Table, op: &LogOp) {
        let named = |parent: &Ino, name: &Vec<u8>| {
            table
                .dir(*parent)
                .ok()
                .and_then(|entries| entries.get(name))
                .copied()
        };
        match op {
            LogOp::Change(Op::Create { parent, ino, .. }) => {
                self.touched.extend([*parent, *ino]);
                self.made.push(*ino);
            }
            LogOp::Change(Op::Link { parent, ino, .. }) => {
                self.touched.extend([*parent, *ino]);
            }
            LogOp::Change(
                Op::Rename {
                    parent,
                    name,
                    new_parent,
                    new_name,
                }
                | Op::Exchange {
                    parent,
                    name,
                    new_parent,
                    new_name,
                },
            ) => {
                self.touched.extend([*parent, *new_parent]);
                self.touched.extend(named(parent, name));
                self.touched.extend(named(new_parent, new_name));
                self.gone.extend(gone(table, *parent, name));
            }
            LogOp::Change(Op::SetXattr { ino, .. } | Op::RemoveXattr { ino, .. }) => {
                self.touched.push(*ino);
            }
            LogOp::Change(Op::SetAttr { ino, size, .. }) => {
                self.touched.push(*ino);
                if size.is_some() {
                    self.cut.push(*ino);
                }
            }
            // Not sent to other mounts: one that holds a delegation over the inode is ahead of
            // the server there, and only a recall may make it take the server's node.
            LogOp::Change(Op::Accessed { .. }) => {}
            LogOp::Change(Op::Unlink { parent, name }) => {
                self.touched.push(*parent);
                self.touched.extend(named(parent, name));
                self.gone.extend(gone(table, *parent, name));
            }
            LogOp::Change(Op::Write { .. } | Op::Append { .. } | Op::Numbers) => {}
            LogOp::Write {
                ino, offset, len, ..
            } => {
                self.touched.push(*ino);
                self.written.push((*ino, *offset, *len));
            }
            LogOp::Plain(PlainOp::Source { ino, tag: None, .. }) => {
                self.touched.push(*ino);
                self.cut.push(*ino);
            }
            LogOp::Plain(_) | LogOp::Reserve { .. } => {}
        }
    }

    /// The inodes the noted ops change by number or name.
    pub fn touched(&self) -> &[Ino] {
        &self.touched
    }
}

/// The path `name` in directory `parent` has before an op takes it away, with its kind.
fn gone(table: &Table, parent: Ino, name: &[u8]) -> Option<(String, Kind)> {
    let kind = table.kind(*table.dir(parent).ok()?.get(name)?)?;
    let dir = table.dir_path(parent)?;

    Some((
        format!(
            "{}/{}",
            dir.trim_end_matches('/'),
            String::from_utf8_lossy(name)
        ),
        kind,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proto::ROOT_INO;
    use crate::server::table::Owner;

    fn entry(seq: u64, writer: Option<&str>, ops: &[LogOp]) -> Entry {
        let root = Owner {
            mode: 0o755,
            uid: 0,
            gid: 0,
        };
        let table = Table::fresh("d", root, 0);
        let mut entry = Entry::new(seq, writer.map(str::to_string));
        for op in ops {
            entry.note(&table, op);
        }

        entry
    }

    fn write(ino: Ino, offset: u64, len: u64) -> LogOp {
        LogOp::Write {
            ino: ino,
            offset: offset,
            data_offset: 0,
            len: len,
        }
    }

    #[test]
    fn since_skips_own_commits_and_knows_its_limits() {
        let mut changes = Changes::starting_at(10);
        let cut = LogOp::Change(Op::SetAttr {
            ino: 8,
            mode: None,
            uid: None,
            gid: None,
            size: Some(0),
            atime_ns: None,
            mtime_ns: None,
        });
        let unlink = LogOp::Change(Op::Unlink {
            parent: ROOT_INO,
            name: b"gone".to_vec(),
        });
        changes.push(entry(11, Some("a"), &[write(5, 0, 10), write(5, 100, 4)]));
        changes.push(entry(12, Some("b"), &[write(6, 0, 1), unlink]));
        changes.push(entry(13, None, &[write(8, 0, 1), cut, write(8, 0, 2)]));

        assert_eq!(changes.since(9, 13, "a"), None);
        assert_eq!(changes.since(14, 13, "a"), None);
        assert_eq!(
            changes.since(10, 13, "b"),
            Some(BTreeMap::from([
                (5, Overwrite::Ranges(vec![(0, 10), (100, 4)])),
                (8, Overwrite::All),
            ]))
        );
        assert_eq!(
            changes.since(11, 13, "a"),
            Some(BTreeMap::from([
                (ROOT_INO, Overwrite::Nothing),
                (6, Overwrite::Ranges(vec![(0, 1)])),
                (8, Overwrite::All),
            ]))
        );
        assert_eq!(changes.since(13, 13, "a"), Some(BTreeMap::new()));
        changes.push(entry(14, Some("a"), &[write(5, 0, 1)]));
        assert!(changes.foreign_since(12, "a") && changes.foreign_since(9, "a"));
        assert!(!changes.foreign_since(13, "a") && changes.foreign_since(13, "b"));
        changes.reset(20);
        assert!(changes.foreign_since(14, "a") && !changes.foreign_since(20, "a"));
        assert_eq!(changes.since(13, 20, "a"), None);
    }
}
