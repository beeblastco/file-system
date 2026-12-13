//! Files that were removed while a mount may still have them open or mapped. As on a local
//! filesystem, their bytes stay readable until no mount holds them any more. They live in
//! memory only: a server restart forgets them, and a restore never makes any.

use super::disk::FileView;
use super::lease::GRACE;
use super::table::Source;
use crate::proto::Ino;
use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::sync::Arc;
use std::time::Instant;

/// The removed files of one disk that a mount may still read, and what each mount last said.
#[derive(Default)]
pub struct Orphans {
    files: HashMap<Ino, Orphan>,
    mounts: HashMap<String, Mount>,
}

/// A removed file: what it held, and the seq of the commit that removed it.
struct Orphan {
    removed: u64,
    view: FileView,
}

/// One mount: the seq its tree stood at in its last pull, the removed files its kernel held
/// then, its open connections, and when the last of them ended.
struct Mount {
    connections: usize,
    holding: HashSet<Ino>,
    left: Option<Instant>,
    since: u64,
}

impl Orphans {
    /// The removed files that still read bytes from a bucket object, with that object.
    pub fn bucket_sources(&self) -> Vec<(Ino, Source)> {
        let reading = self.files.iter().filter_map(|(ino, orphan)| {
            let source = orphan.view.bucket_source()?;

            Some((*ino, source.clone()))
        });

        reading.collect()
    }

    /// Notes a new connection of a mount. A mount new to the disk has seen nothing removed
    /// up to `head`.
    pub fn joined(&mut self, client_id: &str, head: u64) {
        let mount = self.mounts.entry(client_id.to_string()).or_insert(Mount {
            connections: 0,
            holding: HashSet::new(),
            left: None,
            since: head,
        });
        mount.connections += 1;
        mount.left = None;
    }

    /// Makes removed file `ino` read the bytes of bucket object `source` from `kept`, a local
    /// copy, so the object can go. None means the object changed or went before it was copied.
    /// Nothing happens when the file no longer reads that object.
    pub fn keep(&mut self, ino: Ino, source: &Source, kept: Option<Arc<File>>) {
        let Some(orphan) = self.files.get_mut(&ino) else {
            return;
        };
        if orphan.view.bucket_source() == Some(source) {
            orphan.view.keep(kept);
        }
    }

    /// Notes that a connection of a mount ended. After a clean goodbye of its last one the
    /// mount holds nothing; otherwise it keeps what it held for the grace, to reconnect.
    /// True when that let removed files go.
    pub fn left(&mut self, client_id: &str, clean: bool, now: Instant) -> bool {
        if let Some(mount) = self.mounts.get_mut(client_id) {
            mount.connections = mount.connections.saturating_sub(1);
            if mount.connections == 0 {
                mount.left = Some(now);
                if clean {
                    self.mounts.remove(client_id);
                }
            }
        }

        self.prune(now)
    }

    /// Takes in a pull: the mount's tree stands at `since` and its kernel still holds the
    /// removed files in `holding`. True when that let removed files go.
    pub fn pulled(&mut self, client_id: &str, since: u64, holding: &[Ino], now: Instant) -> bool {
        if let Some(mount) = self.mounts.get_mut(client_id) {
            mount.since = since;
            mount.holding = holding.iter().copied().collect();
        }

        self.prune(now)
    }

    /// Keeps file `ino`, removed by commit `seq`, while a mount may still read it.
    pub fn removed(&mut self, ino: Ino, view: FileView, seq: u64, now: Instant) {
        self.files.insert(
            ino,
            Orphan {
                removed: seq,
                view: view,
            },
        );
        self.prune(now);
    }

    /// True when no removed file is kept.
    pub fn is_empty(&self) -> bool {
        self.files.is_empty()
    }

    /// The segment objects of disk `disk` that removed files still point into.
    pub fn segments(&self, disk: &str) -> HashSet<u64> {
        let views = self.files.values().map(|orphan| &orphan.view);

        views.flat_map(|view| view.segments(disk)).collect()
    }

    /// What removed file `ino` held, while a mount may still read it.
    pub fn view(&self, ino: Ino) -> Option<FileView> {
        self.files.get(&ino).map(|orphan| orphan.view.clone())
    }

    /// Forgets mounts gone for the grace, then every file that no mount can read any more: each
    /// mount has pulled past its removal and does not hold it. True when a file went.
    fn prune(&mut self, now: Instant) -> bool {
        let Orphans { files, mounts } = self;
        let before = files.len();
        mounts.retain(|_, mount| mount.left.is_none_or(|left| now < left + GRACE));
        files.retain(|ino, orphan| {
            let held = |mount: &Mount| mount.since < orphan.removed || mount.holding.contains(ino);

            mounts.values().any(held)
        });

        files.len() < before
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proto::{Kind, Op, ROOT_INO};
    use crate::server::table::{LogOp, Owner, Place, Table};
    use std::time::Duration;

    fn view() -> FileView {
        let root = Owner {
            mode: 0o755,
            uid: 0,
            gid: 0,
        };
        let mut table = Table::fresh("d", root, 0);
        let create = LogOp::Change(Op::Create {
            parent: ROOT_INO,
            name: b"f".to_vec(),
            ino: 2,
            kind: Kind::File,
            mode: 0o644,
            uid: 0,
            gid: 0,
            target: None,
            mtime_ns: 0,
        });
        let place = Place {
            time_ns: 0,
            obj: 1,
            data_base: 0,
        };
        table.apply(&create, &place).unwrap();

        FileView::of(&table, 2).unwrap()
    }

    #[test]
    fn a_removed_file_lives_until_every_mount_pulled_past_it_and_lets_go() {
        let now = Instant::now();
        let mut orphans = Orphans::default();
        orphans.removed(5, view(), 3, now);
        assert!(orphans.view(5).is_none(), "nobody mounted: nothing to keep");

        orphans.joined("a", 2);
        orphans.joined("b", 2);
        orphans.removed(5, view(), 3, now);
        orphans.pulled("a", 3, &[5], now);
        orphans.pulled("b", 3, &[], now);
        assert!(orphans.view(5).is_some(), "a still holds it");
        orphans.pulled("a", 4, &[], now);
        assert!(orphans.view(5).is_none());

        orphans.removed(6, view(), 5, now);
        orphans.pulled("a", 5, &[], now);
        assert!(
            orphans.view(6).is_some(),
            "b has not pulled past the removal"
        );
        orphans.left("b", false, now);
        assert!(
            orphans.view(6).is_some(),
            "b may come back within the grace"
        );
        orphans.joined("b", 9);
        orphans.left("b", false, now);
        orphans.pulled("a", 5, &[], now + GRACE + Duration::from_millis(1));
        assert!(orphans.view(6).is_none(), "b stayed away for the grace");

        orphans.removed(7, view(), 6, now);
        orphans.left("a", true, now);
        assert!(orphans.view(7).is_none(), "a said goodbye");
    }
}
