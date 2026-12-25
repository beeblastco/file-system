//! The file tree of one disk: every inode, held in memory, and the rules for changing it.
//! The maps are persistent, so a clone is cheap and shares structure. Commits, snapshots and
//! checkpoints all lean on that.

use super::extent::{BUCKET, Extent, ExtentMap};
use crate::proto::{Attr, Ino, Kind, Node, Op, ROOT_INO};
use imbl::{OrdMap, Vector};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::ops::Bound;

pub const MAX_DIFF_ENTRIES: usize = 100_000;
pub const MAX_NAME_BYTES: usize = 255;
pub const MAX_PATH_BYTES: usize = 4096;
pub const MAX_TARGET_BYTES: usize = 4095;
/// The most an inode's extended attributes, names and values, may hold together.
pub const MAX_XATTR_BYTES: usize = 64 << 10;
const XATTR_CREATE: u32 = 1;
const XATTR_REPLACE: u32 = 2;

/// What files hold: `bytes` their sizes; `owned` the bytes in the disk's own segments or
/// bucket; `shared` the bytes still in segments of the disks it branched from, which those
/// disks own.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize)]
pub struct Usage {
    pub bytes: u64,
    pub owned: u64,
    pub shared: u64,
}

impl Usage {
    pub fn plus(self, other: Usage) -> Usage {
        Usage {
            bytes: self.bytes + other.bytes,
            owned: self.owned + other.owned,
            shared: self.shared + other.shared,
        }
    }

    pub fn minus(self, other: Usage) -> Usage {
        Usage {
            bytes: self.bytes.saturating_sub(other.bytes),
            owned: self.owned.saturating_sub(other.owned),
            shared: self.shared.saturating_sub(other.shared),
        }
    }
}

/// An inode's extended attributes by name.
pub type Xattrs = BTreeMap<Vec<u8>, Vec<u8>>;

#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub enum Body {
    /// `subdirs` counts the entries that are directories, for the link count. It is not stored:
    /// a table read back counts again (`TableFields`).
    Dir {
        entries: OrdMap<Vec<u8>, Ino>,
        parent: Ino,
        #[serde(skip)]
        subdirs: u32,
    },
    /// `source` is set on a plain disk once the file has bytes in the bucket.
    File {
        extents: ExtentMap,
        size: u64,
        source: Option<Box<Source>>,
    },
    Symlink {
        target: Vec<u8>,
    },
    /// A FIFO, a Unix socket or an overlayfs whiteout: a name and an owner, no bytes.
    Fifo,
    Socket,
    Whiteout,
}

/// One path that differs between two tables. `from` is where a renamed entry was; `old` and
/// `new` are the entry before and after; `changed` says what of a changed or renamed entry
/// changed: `data`, `metadata` or both. `old_ino` and `new_ino` name the inodes behind it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Change {
    pub path: String,
    pub change: ChangeKind,
    pub kind: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub from: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub old: Option<EntryState>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub new: Option<EntryState>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub changed: Vec<&'static str>,
    #[serde(skip)]
    pub old_ino: Option<Ino>,
    #[serde(skip)]
    pub new_ino: Option<Ino>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum ChangeKind {
    Added,
    Changed,
    Removed,
    Renamed,
}

/// What a diff shows of one side of an entry: its mode, size and, for a symlink, its target.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct EntryState {
    pub mode: u32,
    pub size: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub target: Option<String>,
}

#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub struct Inode {
    pub body: Body,
    pub mode: u32,
    pub uid: u32,
    pub gid: u32,
    pub nlink: u32,
    pub atime_ns: i64,
    pub mtime_ns: i64,
    pub ctime_ns: i64,
    /// The directories that name a file or symlink, one per link. Empty for a directory, whose
    /// parent is in its body.
    pub links: Vec<Ino>,
    pub xattrs: Option<Box<Xattrs>>,
}

/// An `Op` as it is stored in a segment: a write names its bytes by position instead of
/// carrying them. `Change` never holds `Op::Write`.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub enum LogOp {
    Change(Op),
    Write {
        ino: Ino,
        offset: u64,
        data_offset: u64,
        len: u64,
    },
    Plain(PlainOp),
    /// Sets inode numbers `first..first + count` aside for a mount that makes inodes inside
    /// its delegations. With `first` 0 the server picks it, as for a `Create` with `ino` 0.
    Reserve {
        first: Ino,
        count: u64,
    },
}

/// Mode and owner for something the server creates itself: a disk root or an API upload.
#[derive(Clone, Copy, Debug)]
pub struct Owner {
    pub mode: u32,
    pub uid: u32,
    pub gid: u32,
}

/// Where and when an op lands: the commit time and the segment position its writes point into.
#[derive(Clone, Copy, Debug)]
pub struct Place {
    pub time_ns: i64,
    pub obj: u64,
    pub data_base: u64,
}

/// Bookkeeping of a plain disk, written only by the server itself: what its bucket holds and
/// which object a file reads its bucket bytes from.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub enum PlainOp {
    /// The bucket holds `key` as `object`: this server wrote it or saw it in a listing.
    Stored { key: String, object: Stored },
    /// The bucket no longer holds `key`.
    Forgot { key: String },
    /// File `ino` reads its bucket bytes from `source` from now on. Without `tag` the object is
    /// the new content of the file, `size` bytes. With `tag` the object holds the file as it was
    /// when its content had that tag, and when it still has that tag all of it is in the object.
    Source {
        ino: Ino,
        source: Source,
        size: u64,
        tag: Option<u64>,
    },
    /// With `tag`, an upload of content with that tag to `key` is about to replace the object;
    /// None once its bookkeeping is done or a listing has settled it.
    Uploading { key: String, tag: Option<u64> },
}

/// Why an op or request was turned down. `code` is a Linux errno.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refusal {
    pub code: i32,
    pub message: String,
}

/// The object a plain file reads its bucket bytes from. A bucket extent keeps `off` equal to
/// its file offset, so any object that holds those bytes at the same offsets can stand in.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub struct Source {
    pub key: String,
    pub etag: Option<String>,
}

/// One object of a plain disk's bucket as the server knows it. `tag` is the content tag of
/// what this server wrote there; None for what it saw in a listing or copied into place.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub struct Stored {
    pub etag: Option<String>,
    pub tag: Option<u64>,
}

/// One page of a directory listing, from `Table::page`.
pub struct Page {
    pub dir: Attr,
    pub entries: Vec<(Vec<u8>, Node)>,
    pub next: Option<Vec<u8>>,
}

/// All inodes of a disk. `disks` names every disk whose segments the extents point into; the
/// last one is the disk this table belongs to. `objects` is, for a plain disk, every object
/// of its bucket by key below the prefix, as far as the server knows; empty otherwise.
/// `uploads` are a plain disk's uploads that may have reached the bucket without their
/// bookkeeping, by key, with the content tag each put there.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Serialize)]
#[serde(from = "TableFields")]
pub struct Table {
    pub disks: Vector<String>,
    pub inodes: OrdMap<Ino, Inode>,
    pub next_ino: Ino,
    pub objects: OrdMap<String, Stored>,
    pub uploads: OrdMap<String, u64>,
}

/// A table as stored, before its directories counted their subdirectories again.
#[derive(Deserialize)]
struct TableFields {
    disks: Vector<String>,
    inodes: OrdMap<Ino, Inode>,
    next_ino: Ino,
    objects: OrdMap<String, Stored>,
    uploads: OrdMap<String, u64>,
}

impl From<TableFields> for Table {
    fn from(fields: TableFields) -> Table {
        let mut counts: HashMap<Ino, u32> = HashMap::new();
        for (ino, inode) in &fields.inodes {
            if let Body::Dir { parent, .. } = &inode.body
                && parent != ino
            {
                *counts.entry(*parent).or_default() += 1;
            }
        }
        let mut inodes = fields.inodes;
        for (ino, count) in counts {
            if let Some(Body::Dir { subdirs, .. }) =
                inodes.get_mut(&ino).map(|inode| &mut inode.body)
            {
                *subdirs = count;
            }
        }

        Table {
            disks: fields.disks,
            inodes: inodes,
            next_ino: fields.next_ino,
            objects: fields.objects,
            uploads: fields.uploads,
        }
    }
}

impl LogOp {
    /// True for bookkeeping that leaves the tree and the bytes of every file as they are.
    pub fn is_bookkeeping(&self) -> bool {
        matches!(
            self,
            LogOp::Reserve { .. }
                | LogOp::Change(Op::Accessed { .. })
                | LogOp::Plain(
                    PlainOp::Stored { .. }
                        | PlainOp::Forgot { .. }
                        | PlainOp::Source { tag: Some(_), .. }
                        | PlainOp::Uploading { .. }
                )
        )
    }
}

impl Refusal {
    pub fn new(code: i32, message: &str) -> Self {
        Self {
            code: code,
            message: message.to_string(),
        }
    }
}

impl Table {
    /// Applies one op. On error the table may be half changed: apply to a clone and drop it.
    pub fn apply(&mut self, op: &LogOp, place: &Place) -> Result<(), Refusal> {
        match op {
            LogOp::Change(Op::Create {
                parent,
                name,
                ino,
                kind,
                mode,
                uid,
                gid,
                target,
                mtime_ns,
            }) => {
                let owner = Owner {
                    mode: *mode,
                    uid: *uid,
                    gid: *gid,
                };
                self.create(
                    (*parent, name),
                    *ino,
                    (*kind, target.as_deref()),
                    owner,
                    *mtime_ns,
                    place,
                )
            }
            LogOp::Change(Op::Link { parent, name, ino }) => self.link(*parent, name, *ino, place),
            LogOp::Change(Op::Rename {
                parent,
                name,
                new_parent,
                new_name,
            }) => self.rename(*parent, name, *new_parent, new_name, place),
            LogOp::Change(Op::Exchange {
                parent,
                name,
                new_parent,
                new_name,
            }) => self.exchange(*parent, name, *new_parent, new_name, place),
            LogOp::Change(Op::SetXattr {
                ino,
                name,
                value,
                flags,
            }) => self.set_xattr(*ino, name, Some(value), *flags, place),
            LogOp::Change(Op::RemoveXattr { ino, name }) => {
                self.set_xattr(*ino, name, None, XATTR_REPLACE, place)
            }
            LogOp::Change(Op::SetAttr {
                ino,
                mode,
                uid,
                gid,
                size,
                atime_ns,
                mtime_ns,
            }) => {
                let times = (*atime_ns, *mtime_ns);
                self.set_attr(*ino, *mode, (*uid, *gid), *size, times, place)
            }
            LogOp::Change(Op::Accessed { ino, atime_ns }) => {
                if let Some(inode) = self.inodes.get_mut(ino) {
                    inode.atime_ns = inode.atime_ns.max(*atime_ns);
                }
                Ok(())
            }
            LogOp::Change(Op::Unlink { parent, name }) => self.unlink(*parent, name, place),
            LogOp::Change(Op::Write { .. } | Op::Append { .. } | Op::Numbers) => {
                Err(Refusal::new(libc::EINVAL, "not an op of the log"))
            }
            LogOp::Write {
                ino,
                offset,
                data_offset,
                len,
            } => self.write(*ino, *offset, *data_offset, *len, place),
            LogOp::Plain(op) => {
                self.apply_plain(op, place);
                Ok(())
            }
            LogOp::Reserve { first, count } => {
                self.next_ino = self.next_ino.max(first.saturating_add(*count));
                Ok(())
            }
        }
    }

    /// Attributes of one inode the way a client sees them.
    pub fn attr(&self, ino: Ino) -> Option<Attr> {
        let inode = self.inodes.get(&ino)?;

        Some(attr_of(ino, inode))
    }

    /// The extended attributes of an inode, by name. None when there is no such inode.
    pub fn xattrs(&self, ino: Ino) -> Option<Vec<(Vec<u8>, Vec<u8>)>> {
        let inode = self.inodes.get(&ino)?;
        let xattrs = inode.xattrs.iter().flat_map(|xattrs| xattrs.iter());

        Some(
            xattrs
                .map(|(name, value)| (name.clone(), value.clone()))
                .collect(),
        )
    }

    /// The table a new branch starts from: same tree, extents still pointing at this disk.
    pub fn branch(&self, new_disk: &str) -> Table {
        let mut table = self.clone();
        table.disks.push_back(new_disk.to_string());

        table
    }

    /// What every file holds, summed.
    pub fn usage(&self) -> Usage {
        self.inodes
            .keys()
            .map(|ino| self.usage_of(*ino))
            .fold(Usage::default(), Usage::plus)
    }

    /// What file `ino` holds; nothing for any other inode.
    pub fn usage_of(&self, ino: Ino) -> Usage {
        let Some(Body::File { extents, size, .. }) = self.inodes.get(&ino).map(|inode| &inode.body)
        else {
            return Usage::default();
        };
        let own = self.disks.len().saturating_sub(1) as u32;
        let (owned, shared) =
            extents.extents().fold((0, 0), |(owned, shared), extent| {
                match extent.disk == own || extent.disk == BUCKET {
                    true => (owned + extent.len, shared),
                    false => (owned, shared + extent.len),
                }
            });

        Usage {
            bytes: *size,
            owned: owned,
            shared: shared,
        }
    }

    /// Entries of a directory.
    pub fn dir(&self, ino: Ino) -> Result<&OrdMap<Vec<u8>, Ino>, Refusal> {
        match self.inodes.get(&ino).map(|inode| &inode.body) {
            Some(Body::Dir { entries, .. }) => Ok(entries),
            Some(_) => Err(Refusal::new(libc::ENOTDIR, "not a directory")),
            None => Err(Refusal::new(libc::ENOENT, "no such inode")),
        }
    }

    /// The path of directory `ino`, `/` for the root. None when it is not a directory.
    pub fn dir_path(&self, ino: Ino) -> Option<String> {
        let mut names = Vec::new();
        let mut at = ino;
        while let Some(up) = self.parent(at) {
            let entries = self.dir(up).ok()?;
            let (name, _) = entries.iter().find(|(_, child)| **child == at)?;
            names.push(String::from_utf8_lossy(name).into_owned());
            at = up;
        }
        self.dir(ino).ok()?;
        names.reverse();

        Some(format!("/{}", names.join("/")))
    }

    /// The kind of inode `ino`.
    pub fn kind(&self, ino: Ino) -> Option<Kind> {
        self.inodes.get(&ino).map(kind_of)
    }

    /// One path of `ino` and its kind: a directory's own, a file's under the first directory
    /// that links it. None for an inode the table does not hold.
    pub fn path_of(&self, ino: Ino) -> Option<(String, Kind)> {
        let inode = self.inodes.get(&ino)?;
        let kind = kind_of(inode);
        if kind == Kind::Dir {
            return Some((self.dir_path(ino)?, kind));
        }
        let parent = *inode.links.first()?;
        let (name, _) = self
            .dir(parent)
            .ok()?
            .iter()
            .find(|(_, child)| **child == ino)?;
        let dir = self.dir_path(parent)?;
        let name = String::from_utf8_lossy(name);

        Some((format!("{}/{name}", dir.trim_end_matches('/')), kind))
    }

    /// An empty disk: only the root directory.
    pub fn fresh(disk: &str, root: Owner, time_ns: i64) -> Table {
        let inode = Inode {
            body: Body::Dir {
                entries: OrdMap::new(),
                parent: ROOT_INO,
                subdirs: 0,
            },
            mode: root.mode & 0o7777,
            uid: root.uid,
            gid: root.gid,
            nlink: 1,
            atime_ns: time_ns,
            mtime_ns: time_ns,
            ctime_ns: time_ns,
            links: Vec::new(),
            xattrs: None,
        };

        Table {
            disks: Vector::unit(disk.to_string()),
            inodes: OrdMap::unit(ROOT_INO, inode),
            next_ino: ROOT_INO + 1,
            objects: OrdMap::new(),
            uploads: OrdMap::new(),
        }
    }

    /// True when `ino` is the directory `root`, sits below it, or is a file or symlink that a
    /// directory there names: what a token confined to `root` may reach.
    pub fn inside(&self, ino: Ino, root: Ino) -> bool {
        match self.inodes.get(&ino) {
            Some(Inode {
                body: Body::Dir { .. },
                ..
            }) => self.is_inside(ino, root),
            Some(inode) => inode.links.iter().any(|dir| self.is_inside(*dir, root)),
            None => false,
        }
    }

    /// True when `ino` is `ancestor` or sits below it.
    pub fn is_inside(&self, ino: Ino, ancestor: Ino) -> bool {
        let mut current = ino;
        loop {
            if current == ancestor {
                return true;
            }
            match self.parent(current) {
                Some(parent) => current = parent,
                None => return false,
            }
        }
    }

    /// The latest ctime of any inode. A commit made after this table has a later time.
    pub fn latest_ctime(&self) -> i64 {
        let ctimes = self.inodes.values().map(|inode| inode.ctime_ns);

        ctimes.max().unwrap_or(0)
    }

    /// One inode the way `Tree` lists it. A directory comes with its entries only when there
    /// is a `budget` and they fit in it, which they then use up. None when there is no such inode.
    pub fn node(&self, ino: Ino, budget: Option<&mut usize>) -> Option<Node> {
        let attr = self.attr(ino)?;
        let (entries, target) = match &self.inodes.get(&ino)?.body {
            Body::Dir { entries, .. } if fits(budget, entries.len()) => (
                Some(
                    entries
                        .iter()
                        .map(|(name, child)| (name.clone(), *child))
                        .collect(),
                ),
                None,
            ),
            Body::Dir { .. } | Body::File { .. } | Body::Fifo | Body::Socket | Body::Whiteout => {
                (None, None)
            }
            Body::Symlink { target } => (None, Some(target.clone())),
        };

        Some(Node {
            attr: attr,
            entries: entries,
            target: target,
        })
    }

    /// Full dump for `Request::Tree`.
    pub fn nodes(&self) -> Vec<Node> {
        self.inodes
            .iter()
            .map(|(ino, inode)| Node {
                attr: attr_of(*ino, inode),
                entries: match &inode.body {
                    Body::Dir { entries, .. } => Some(
                        entries
                            .iter()
                            .map(|(name, child)| (name.clone(), *child))
                            .collect(),
                    ),
                    _ => None,
                },
                target: match &inode.body {
                    Body::Symlink { target } => Some(target.clone()),
                    _ => None,
                },
            })
            .collect()
    }

    /// Index into `disks` of the disk this table belongs to.
    pub fn own_disk(&self) -> u32 {
        (self.disks.len() - 1) as u32
    }

    /// One page of a directory for `Request::List`: its attributes, at most `limit` entries in
    /// name order after `after`, each with its node without entries, and the name to go on
    /// after when there are more.
    pub fn page(&self, dir: Ino, after: Option<&[u8]>, limit: usize) -> Result<Page, Refusal> {
        let entries = self.dir(dir)?;
        let attr = self
            .attr(dir)
            .ok_or_else(|| Refusal::new(libc::ENOENT, "no such inode"))?;
        let rest = match after {
            Some(after) => entries.range::<_, [u8]>((Bound::Excluded(after), Bound::Unbounded)),
            None => entries.range::<_, [u8]>(..),
        };
        let mut listed = Vec::new();
        let mut next = None;
        for (name, child) in rest {
            if listed.len() == limit {
                next = listed
                    .last()
                    .map(|(name, _): &(Vec<u8>, Node)| name.clone());
                break;
            }
            if let Some(node) = self.node(*child, None) {
                listed.push((name.clone(), node));
            }
        }

        Ok(Page {
            dir: attr,
            entries: listed,
            next: next,
        })
    }

    /// The directory above directory `ino`. None for the root and for anything else.
    pub fn parent(&self, ino: Ino) -> Option<Ino> {
        match self.inodes.get(&ino).map(|inode| &inode.body) {
            Some(Body::Dir { parent, .. }) if *parent != ino => Some(*parent),
            _ => None,
        }
    }

    /// Walks `names` down from the root. Symlinks are not followed.
    pub fn resolve(&self, names: &[Vec<u8>]) -> Result<Ino, Refusal> {
        let mut ino = ROOT_INO;
        for name in names {
            ino = *self
                .dir(ino)?
                .get(name)
                .ok_or_else(|| Refusal::new(libc::ENOENT, "no such file or directory"))?;
        }

        Ok(ino)
    }

    /// The segment objects of disk `disk` (an index into `disks`) that any file points into.
    pub fn segments(&self, disk: u32) -> HashSet<u64> {
        let files = self.inodes.values().filter_map(|inode| match &inode.body {
            Body::File { extents, .. } => Some(extents),
            _ => None,
        });

        files
            .flat_map(|extents| extents.extents())
            .filter(|extent| extent.disk == disk)
            .map(|extent| extent.obj)
            .collect()
    }

    /// Gives every inode that is not as it was in `before` the ctime `time_ns`, the time of the
    /// restore that made this table, so mounts can tell which inodes it replaced.
    pub fn stamp_changed(&mut self, before: &Table, time_ns: i64) {
        let changed: Vec<Ino> = self
            .inodes
            .iter()
            .filter(|(ino, inode)| before.inodes.get(*ino) != Some(*inode))
            .map(|(ino, _)| *ino)
            .collect();
        for ino in changed {
            if let Some(inode) = self.inodes.get_mut(&ino) {
                inode.ctime_ns = time_ns;
            }
        }
    }

    /// Applies plain bookkeeping. A `Source` for a file that is gone changes nothing.
    fn apply_plain(&mut self, op: &PlainOp, place: &Place) {
        match op {
            PlainOp::Stored { key, object } => {
                self.objects.insert(key.clone(), object.clone());
            }
            PlainOp::Forgot { key } => {
                self.objects.remove(key);
            }
            PlainOp::Uploading { key, tag } => match tag {
                Some(tag) => {
                    self.uploads.insert(key.clone(), *tag);
                }
                None => {
                    self.uploads.remove(key);
                }
            },
            PlainOp::Source {
                ino,
                source,
                size,
                tag,
            } => {
                let Some(inode) = self.inodes.get_mut(ino) else {
                    return;
                };
                let Body::File {
                    extents,
                    size: current,
                    source: current_source,
                } = &mut inode.body
                else {
                    return;
                };
                let whole = tag.is_none_or(|tag| {
                    tag == file_tag(extents, *current, current_source.as_deref())
                });
                if whole {
                    *extents = ExtentMap::default();
                    let object = Extent {
                        disk: BUCKET,
                        obj: 0,
                        off: 0,
                        len: *size,
                    };
                    extents.write(0, object);
                    *current = *size;
                }
                *current_source = Some(Box::new(source.clone()));
                if tag.is_none() {
                    inode.ctime_ns = place.time_ns;
                }
            }
        }
    }

    fn create(
        &mut self,
        (parent, name): (Ino, &[u8]),
        ino: Ino,
        (kind, target): (Kind, Option<&[u8]>),
        owner: Owner,
        mtime_ns: i64,
        place: &Place,
    ) -> Result<(), Refusal> {
        check_name(name)?;
        if self.dir(parent)?.contains_key(name) {
            return Err(Refusal::new(libc::EEXIST, "name already exists"));
        }
        if ino <= ROOT_INO || self.inodes.contains_key(&ino) {
            return Err(Refusal::new(libc::EEXIST, "inode number is taken"));
        }
        let body = match (kind, target) {
            (Kind::Dir, None) => Body::Dir {
                entries: OrdMap::new(),
                parent: parent,
                subdirs: 0,
            },
            (Kind::File, None) => Body::File {
                extents: ExtentMap::default(),
                size: 0,
                source: None,
            },
            (Kind::Symlink, Some(target))
                if !target.is_empty() && target.len() <= MAX_TARGET_BYTES =>
            {
                Body::Symlink {
                    target: target.to_vec(),
                }
            }
            (Kind::Fifo, None) => Body::Fifo,
            (Kind::Socket, None) => Body::Socket,
            (Kind::Whiteout, None) => Body::Whiteout,
            _ => {
                return Err(Refusal::new(
                    libc::EINVAL,
                    "a target belongs to a symlink and only to a symlink",
                ));
            }
        };
        let inode = Inode {
            body: body,
            mode: owner.mode & 0o7777,
            uid: owner.uid,
            gid: owner.gid,
            nlink: 1,
            atime_ns: mtime_ns,
            mtime_ns: mtime_ns,
            ctime_ns: place.time_ns,
            links: match kind {
                Kind::Dir => Vec::new(),
                _ => vec![parent],
            },
            xattrs: None,
        };
        self.inodes.insert(ino, inode);
        self.entries_mut(parent, place)?.insert(name.to_vec(), ino);
        if kind == Kind::Dir {
            self.count_subdir(parent, 1);
        }
        self.next_ino = self.next_ino.max(ino.saturating_add(1));

        Ok(())
    }

    /// Adds `delta` to the subdirectory count of directory `dir`.
    fn count_subdir(&mut self, dir: Ino, delta: i32) {
        if let Some(Body::Dir { subdirs, .. }) =
            self.inodes.get_mut(&dir).map(|inode| &mut inode.body)
        {
            *subdirs = subdirs.saturating_add_signed(delta);
        }
    }

    /// Takes one link away from an inode and removes it when none are left.
    /// Drops the link to `ino` from directory `parent`. The inode goes with its last.
    fn drop_link(&mut self, ino: Ino, parent: Ino, place: &Place) {
        let gone = match self.inodes.get_mut(&ino) {
            Some(inode) if inode.nlink > 1 => {
                inode.nlink -= 1;
                inode.ctime_ns = place.time_ns;
                if let Some(at) = inode.links.iter().position(|dir| *dir == parent) {
                    inode.links.swap_remove(at);
                }
                false
            }
            _ => true,
        };
        if gone {
            self.inodes.remove(&ino);
        }
    }

    /// Entries of a directory for changing. Also stamps the directory as changed.
    fn entries_mut(
        &mut self,
        ino: Ino,
        place: &Place,
    ) -> Result<&mut OrdMap<Vec<u8>, Ino>, Refusal> {
        let inode = self
            .inodes
            .get_mut(&ino)
            .ok_or_else(|| Refusal::new(libc::ENOENT, "no such inode"))?;
        inode.mtime_ns = place.time_ns;
        inode.ctime_ns = place.time_ns;
        match &mut inode.body {
            Body::Dir { entries, .. } => Ok(entries),
            _ => Err(Refusal::new(libc::ENOTDIR, "not a directory")),
        }
    }

    fn is_dir(&self, ino: Ino) -> bool {
        matches!(
            self.inodes.get(&ino).map(|inode| &inode.body),
            Some(Body::Dir { .. })
        )
    }

    fn link(&mut self, parent: Ino, name: &[u8], ino: Ino, place: &Place) -> Result<(), Refusal> {
        check_name(name)?;
        if self.dir(parent)?.contains_key(name) {
            return Err(Refusal::new(libc::EEXIST, "name already exists"));
        }
        let inode = self
            .inodes
            .get_mut(&ino)
            .ok_or_else(|| Refusal::new(libc::ENOENT, "no such inode"))?;
        if matches!(inode.body, Body::Dir { .. }) {
            return Err(Refusal::new(
                libc::EPERM,
                "a directory cannot be hard linked",
            ));
        }
        inode.nlink = inode
            .nlink
            .checked_add(1)
            .ok_or_else(|| Refusal::new(libc::EMLINK, "too many links"))?;
        inode.ctime_ns = place.time_ns;
        inode.links.push(parent);
        self.entries_mut(parent, place)?.insert(name.to_vec(), ino);

        Ok(())
    }

    fn rename(
        &mut self,
        parent: Ino,
        name: &[u8],
        new_parent: Ino,
        new_name: &[u8],
        place: &Place,
    ) -> Result<(), Refusal> {
        check_name(new_name)?;
        let moved = *self
            .dir(parent)?
            .get(name)
            .ok_or_else(|| Refusal::new(libc::ENOENT, "no such entry"))?;
        let replaced = self.dir(new_parent)?.get(new_name).copied();
        if replaced == Some(moved) {
            return Ok(());
        }
        let moved_is_dir = self.is_dir(moved);
        if moved_is_dir && self.is_inside(new_parent, moved) {
            return Err(Refusal::new(
                libc::EINVAL,
                "a directory cannot move into itself",
            ));
        }
        if let Some(replaced) = replaced {
            match (moved_is_dir, self.dir(replaced)) {
                (true, Ok(entries)) if entries.is_empty() => {}
                (true, Ok(_)) => {
                    return Err(Refusal::new(
                        libc::ENOTEMPTY,
                        "destination directory is not empty",
                    ));
                }
                (true, Err(_)) => {
                    return Err(Refusal::new(
                        libc::ENOTDIR,
                        "destination is not a directory",
                    ));
                }
                (false, Ok(_)) => {
                    return Err(Refusal::new(libc::EISDIR, "destination is a directory"));
                }
                (false, Err(_)) => {}
            }
            if moved_is_dir {
                self.count_subdir(new_parent, -1);
            }
            self.drop_link(replaced, new_parent, place);
        }
        self.entries_mut(parent, place)?.remove(name);
        self.entries_mut(new_parent, place)?
            .insert(new_name.to_vec(), moved);
        if moved_is_dir {
            self.count_subdir(parent, -1);
            self.count_subdir(new_parent, 1);
        }
        self.moved(moved, parent, new_parent, place);

        Ok(())
    }

    /// Swaps the inodes of two existing entries. Neither may be a directory that holds the
    /// other entry's parent.
    fn exchange(
        &mut self,
        parent: Ino,
        name: &[u8],
        new_parent: Ino,
        new_name: &[u8],
        place: &Place,
    ) -> Result<(), Refusal> {
        let named = |table: &Table, dir: Ino, name: &[u8]| -> Result<Ino, Refusal> {
            let entry = table.dir(dir)?.get(name).copied();

            entry.ok_or_else(|| Refusal::new(libc::ENOENT, "no such entry"))
        };
        let (first, second) = (
            named(self, parent, name)?,
            named(self, new_parent, new_name)?,
        );
        if first == second {
            return Ok(());
        }
        let (first_dir, second_dir) = (self.is_dir(first), self.is_dir(second));
        if first_dir && self.is_inside(new_parent, first)
            || second_dir && self.is_inside(parent, second)
        {
            return Err(Refusal::new(
                libc::EINVAL,
                "a directory cannot move into itself",
            ));
        }
        self.entries_mut(parent, place)?
            .insert(name.to_vec(), second);
        self.entries_mut(new_parent, place)?
            .insert(new_name.to_vec(), first);
        let shift = i32::from(first_dir) - i32::from(second_dir);
        if shift != 0 {
            self.count_subdir(parent, -shift);
            self.count_subdir(new_parent, shift);
        }
        self.moved(first, parent, new_parent, place);
        self.moved(second, new_parent, parent, place);

        Ok(())
    }

    /// Points an inode that moved from directory `from` to `to` at its new parent.
    fn moved(&mut self, ino: Ino, from: Ino, to: Ino, place: &Place) {
        if let Some(inode) = self.inodes.get_mut(&ino) {
            inode.ctime_ns = place.time_ns;
            match &mut inode.body {
                Body::Dir { parent, .. } => *parent = to,
                _ => {
                    if let Some(link) = inode.links.iter_mut().find(|dir| **dir == from) {
                        *link = to;
                    }
                }
            }
        }
    }

    /// Sets the extended attribute `name` of an inode to `value`, or removes it with None.
    fn set_xattr(
        &mut self,
        ino: Ino,
        name: &[u8],
        value: Option<&Vec<u8>>,
        flags: u32,
        place: &Place,
    ) -> Result<(), Refusal> {
        if name.is_empty() || name.len() > MAX_NAME_BYTES || name.contains(&0) {
            return Err(Refusal::new(libc::ERANGE, "bad attribute name"));
        }
        let inode = self
            .inodes
            .get_mut(&ino)
            .ok_or_else(|| Refusal::new(libc::ENOENT, "no such inode"))?;
        let mut xattrs = inode
            .xattrs
            .take()
            .map(|xattrs| *xattrs)
            .unwrap_or_default();
        let exists = xattrs.contains_key(name);
        let refused = match (
            exists,
            flags & XATTR_CREATE != 0,
            flags & XATTR_REPLACE != 0,
        ) {
            (true, true, _) => Some(Refusal::new(libc::EEXIST, "the attribute exists")),
            (false, _, true) => Some(Refusal::new(libc::ENODATA, "no such attribute")),
            _ => None,
        };
        match value {
            Some(value) => {
                xattrs.insert(name.to_vec(), value.clone());
            }
            None => {
                xattrs.remove(name);
            }
        }
        let bytes: usize = xattrs
            .iter()
            .map(|(name, value)| name.len() + value.len())
            .sum();
        let refused = refused.or_else(|| {
            (bytes > MAX_XATTR_BYTES)
                .then(|| Refusal::new(libc::ENOSPC, "the inode's attributes are full"))
        });
        if let Some(refusal) = refused {
            return Err(refusal);
        }
        inode.xattrs = (!xattrs.is_empty()).then(|| Box::new(xattrs));
        inode.ctime_ns = place.time_ns;

        Ok(())
    }

    fn set_attr(
        &mut self,
        ino: Ino,
        mode: Option<u32>,
        (uid, gid): (Option<u32>, Option<u32>),
        size: Option<u64>,
        (atime_ns, mtime_ns): (Option<i64>, Option<i64>),
        place: &Place,
    ) -> Result<(), Refusal> {
        let inode = self
            .inodes
            .get_mut(&ino)
            .ok_or_else(|| Refusal::new(libc::ENOENT, "no such inode"))?;
        if let Some(new_size) = size {
            match &mut inode.body {
                Body::File { extents, size, .. } => {
                    extents.truncate(new_size);
                    *size = new_size;
                }
                Body::Dir { .. } => {
                    return Err(Refusal::new(libc::EISDIR, "a directory has no size to set"));
                }
                Body::Symlink { .. } | Body::Fifo | Body::Socket | Body::Whiteout => {
                    return Err(Refusal::new(libc::EINVAL, "only a file has a size to set"));
                }
            }
            inode.mtime_ns = place.time_ns;
        }
        inode.mode = mode.map_or(inode.mode, |mode| mode & 0o7777);
        inode.uid = uid.unwrap_or(inode.uid);
        inode.gid = gid.unwrap_or(inode.gid);
        inode.atime_ns = atime_ns.unwrap_or(inode.atime_ns);
        inode.mtime_ns = mtime_ns.unwrap_or(inode.mtime_ns);
        inode.ctime_ns = place.time_ns;

        Ok(())
    }

    fn unlink(&mut self, parent: Ino, name: &[u8], place: &Place) -> Result<(), Refusal> {
        let ino = *self
            .dir(parent)?
            .get(name)
            .ok_or_else(|| Refusal::new(libc::ENOENT, "no such entry"))?;
        if self.dir(ino).is_ok_and(|entries| !entries.is_empty()) {
            return Err(Refusal::new(libc::ENOTEMPTY, "directory not empty"));
        }
        self.entries_mut(parent, place)?.remove(name);
        if self.is_dir(ino) {
            self.count_subdir(parent, -1);
        }
        self.drop_link(ino, parent, place);

        Ok(())
    }

    fn write(
        &mut self,
        ino: Ino,
        offset: u64,
        data_offset: u64,
        len: u64,
        place: &Place,
    ) -> Result<(), Refusal> {
        let disk = self.own_disk();
        let inode = self
            .inodes
            .get_mut(&ino)
            .ok_or_else(|| Refusal::new(libc::ENOENT, "no such inode"))?;
        let end = offset
            .checked_add(len)
            .ok_or_else(|| Refusal::new(libc::EFBIG, "write runs past the largest file size"))?;
        match &mut inode.body {
            Body::File { extents, size, .. } => {
                extents.write(
                    offset,
                    Extent {
                        disk: disk,
                        obj: place.obj,
                        off: place.data_base + data_offset,
                        len: len,
                    },
                );
                *size = (*size).max(end);
            }
            Body::Dir { .. } => {
                return Err(Refusal::new(libc::EISDIR, "cannot write to a directory"));
            }
            Body::Symlink { .. } | Body::Fifo | Body::Socket | Body::Whiteout => {
                return Err(Refusal::new(libc::EINVAL, "only a file takes bytes"));
            }
        }
        inode.mtime_ns = place.time_ns;
        inode.ctime_ns = place.time_ns;

        Ok(())
    }
}

/// Rejects names that could escape a directory or that no filesystem accepts.
pub fn check_name(name: &[u8]) -> Result<(), Refusal> {
    if name.is_empty() || name == b"." || name == b".." || name.contains(&b'/') || name.contains(&0)
    {
        return Err(Refusal::new(libc::EINVAL, "invalid name"));
    }
    if name.len() > MAX_NAME_BYTES {
        return Err(Refusal::new(
            libc::ENAMETOOLONG,
            "name is longer than 255 bytes",
        ));
    }

    Ok(())
}

/// Lists the paths that differ between two tables of one disk family, sorted by path. An
/// inode removed at one path and added at another is one `renamed` entry. The bool is true
/// when the list was cut at `MAX_DIFF_ENTRIES`. Paths longer than `MAX_PATH_BYTES` are not
/// descended into.
pub fn diff(from: &Table, to: &Table) -> (Vec<Change>, bool) {
    let mut changes = Vec::new();
    let mut cut = false;
    let mut stack = vec![(String::new(), Some(ROOT_INO), Some(ROOT_INO))];
    'walk: while let Some((prefix, old_dir, new_dir)) = stack.pop() {
        let old_entries = old_dir.and_then(|ino| from.dir(ino).ok());
        let new_entries = new_dir.and_then(|ino| to.dir(ino).ok());
        let names: BTreeSet<&Vec<u8>> = old_entries
            .into_iter()
            .chain(new_entries)
            .flat_map(|entries| entries.keys())
            .collect();
        for name in names {
            if changes.len() >= MAX_DIFF_ENTRIES {
                cut = true;
                break 'walk;
            }
            let path = format!("{prefix}/{}", String::from_utf8_lossy(name));
            let old_ino = old_entries.and_then(|entries| entries.get(name)).copied();
            let new_ino = new_entries.and_then(|entries| entries.get(name)).copied();
            let old = old_ino.and_then(|ino| from.inodes.get(&ino));
            let new = new_ino.and_then(|ino| to.inodes.get(&ino));
            let change = match (old, new) {
                (Some(old), Some(new)) if same(old, new) => None,
                (Some(_), Some(_)) => Some(ChangeKind::Changed),
                (Some(_), None) => Some(ChangeKind::Removed),
                (None, Some(_)) => Some(ChangeKind::Added),
                (None, None) => None,
            };
            if let (Some(change), Some(inode)) = (change, new.or(old)) {
                changes.push(Change {
                    path: path.clone(),
                    change: change,
                    kind: kind_name(kind_of(inode)),
                    from: None,
                    old: old.map(entry_state),
                    new: new.map(entry_state),
                    changed: changed(old, new),
                    old_ino: old.and(old_ino),
                    new_ino: new.and(new_ino),
                });
            }
            let old_child = old_ino.filter(|ino| from.is_dir(*ino));
            let new_child = new_ino.filter(|ino| to.is_dir(*ino));
            if (old_child.is_some() || new_child.is_some()) && path.len() <= MAX_PATH_BYTES {
                stack.push((path, old_child, new_child));
            }
        }
    }
    let mut changes = pair_renames(from, to, changes);
    changes.sort_by(|a, b| a.path.cmp(&b.path));

    (changes, cut)
}

/// A fingerprint of a file's content: the same extents, size and source give the same tag.
/// Plain disks use it to tell whether a file changed while its bytes went to the bucket.
pub fn file_tag(extents: &ExtentMap, size: u64, source: Option<&Source>) -> u64 {
    let bytes = bincode::serialize(&(extents, size, source)).unwrap_or_default();
    let digest = Sha256::digest(&bytes);

    u64::from_le_bytes(digest[..8].try_into().unwrap_or_default())
}

/// Lower-case name of a kind for JSON.
pub fn kind_name(kind: Kind) -> &'static str {
    match kind {
        Kind::Dir => "dir",
        Kind::File => "file",
        Kind::Symlink => "symlink",
        Kind::Fifo => "fifo",
        Kind::Socket => "socket",
        Kind::Whiteout => "whiteout",
    }
}

fn attr_of(ino: Ino, inode: &Inode) -> Attr {
    let (size, nlink) = match &inode.body {
        Body::Dir { subdirs, .. } => (0, subdirs.saturating_add(2)),
        Body::File { size, .. } => (*size, inode.nlink),
        Body::Symlink { target } => (target.len() as u64, inode.nlink),
        Body::Fifo | Body::Socket | Body::Whiteout => (0, inode.nlink),
    };

    Attr {
        ino: ino,
        kind: kind_of(inode),
        mode: inode.mode,
        uid: inode.uid,
        gid: inode.gid,
        size: size,
        nlink: nlink,
        atime_ns: inode.atime_ns,
        mtime_ns: inode.mtime_ns,
        ctime_ns: inode.ctime_ns,
    }
}

/// What changed of an entry at one path: `data` when its content or kind did, `metadata`
/// when its mode or owner did, or its mtime alone, `xattrs` when its extended attributes did.
/// Empty for an entry on one side only.
fn changed(old: Option<&Inode>, new: Option<&Inode>) -> Vec<&'static str> {
    let (Some(old), Some(new)) = (old, new) else {
        return Vec::new();
    };
    let dirs = matches!((&old.body, &new.body), (Body::Dir { .. }, Body::Dir { .. }));
    let data = !dirs && old.body != new.body;
    let owner = old.mode != new.mode || old.uid != new.uid || old.gid != new.gid;
    let touched = !dirs && !data && old.mtime_ns != new.mtime_ns;
    let mut changed = Vec::new();
    if data {
        changed.push("data");
    }
    if owner || touched {
        changed.push("metadata");
    }
    if old.xattrs != new.xattrs {
        changed.push("xattrs");
    }

    changed
}

fn entry_state(inode: &Inode) -> EntryState {
    let (size, target) = match &inode.body {
        Body::Dir { .. } | Body::Fifo | Body::Socket | Body::Whiteout => (0, None),
        Body::File { size, .. } => (*size, None),
        Body::Symlink { target } => (
            target.len() as u64,
            Some(String::from_utf8_lossy(target).into_owned()),
        ),
    };

    EntryState {
        mode: inode.mode,
        size: size,
        target: target,
    }
}

/// True when `count` entries fit in what is left of `budget`, which they then take from it.
fn fits(budget: Option<&mut usize>, count: usize) -> bool {
    match budget {
        Some(left) if *left >= count => {
            *left -= count;
            true
        }
        _ => false,
    }
}

/// Turns an inode removed at exactly one path and added at exactly one other into one
/// `renamed` entry at the new path.
fn pair_renames(from: &Table, to: &Table, changes: Vec<Change>) -> Vec<Change> {
    let mut removed: HashMap<Ino, Vec<usize>> = HashMap::new();
    let mut added: HashMap<Ino, Vec<usize>> = HashMap::new();
    for (index, change) in changes.iter().enumerate() {
        match (change.change, change.old_ino, change.new_ino) {
            (ChangeKind::Removed, Some(ino), _) => removed.entry(ino).or_default().push(index),
            (ChangeKind::Added, _, Some(ino)) => added.entry(ino).or_default().push(index),
            _ => {}
        }
    }
    let mut moved: HashMap<usize, String> = HashMap::new();
    for (ino, gone) in &removed {
        if let ([gone], Some([came])) = (gone.as_slice(), added.get(ino).map(Vec::as_slice))
            && changes[*gone].kind == changes[*came].kind
        {
            moved.insert(*came, changes[*gone].path.clone());
        }
    }
    let left: HashSet<String> = moved.values().cloned().collect();
    changes
        .into_iter()
        .enumerate()
        .filter(|(_, change)| change.change != ChangeKind::Removed || !left.contains(&change.path))
        .map(|(index, mut change)| {
            if let Some(path) = moved.remove(&index) {
                let ino = change.new_ino;
                let old = ino.and_then(|ino| from.inodes.get(&ino));
                let new = ino.and_then(|ino| to.inodes.get(&ino));
                change.change = ChangeKind::Renamed;
                change.from = Some(path);
                change.old = old.map(entry_state);
                change.changed = changed(old, new);
                change.old_ino = ino;
            }

            change
        })
        .collect()
}

fn kind_of(inode: &Inode) -> Kind {
    match inode.body {
        Body::Dir { .. } => Kind::Dir,
        Body::File { .. } => Kind::File,
        Body::Symlink { .. } => Kind::Symlink,
        Body::Fifo => Kind::Fifo,
        Body::Socket => Kind::Socket,
        Body::Whiteout => Kind::Whiteout,
    }
}

/// True when two inodes look the same to a reader. A directory compares by mode, owner and
/// extended attributes only: its children are compared on their own.
fn same(old: &Inode, new: &Inode) -> bool {
    let same_meta = old.mode == new.mode
        && old.uid == new.uid
        && old.gid == new.gid
        && old.xattrs == new.xattrs;
    match (&old.body, &new.body) {
        (Body::Dir { .. }, Body::Dir { .. }) => same_meta,
        (old_body, new_body) => same_meta && old_body == new_body && old.mtime_ns == new.mtime_ns,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const PLACE: Place = Place {
        time_ns: 7,
        obj: 1,
        data_base: 100,
    };

    fn create(parent: Ino, name: &str, ino: Ino, kind: Kind) -> LogOp {
        let target = (kind == Kind::Symlink).then(|| b"target".to_vec());

        LogOp::Change(Op::Create {
            parent: parent,
            name: name.as_bytes().to_vec(),
            ino: ino,
            kind: kind,
            mode: 0o644,
            uid: 1,
            gid: 1,
            target: target,
            mtime_ns: 5,
        })
    }

    fn code(result: Result<(), Refusal>) -> i32 {
        result.unwrap_err().code
    }

    fn rename(parent: Ino, name: &str, new_parent: Ino, new_name: &str) -> LogOp {
        LogOp::Change(Op::Rename {
            parent: parent,
            name: name.as_bytes().to_vec(),
            new_parent: new_parent,
            new_name: new_name.as_bytes().to_vec(),
        })
    }

    fn table() -> Table {
        Table::fresh(
            "d",
            Owner {
                mode: 0o755,
                uid: 0,
                gid: 0,
            },
            0,
        )
    }

    fn unlink(parent: Ino, name: &str) -> LogOp {
        LogOp::Change(Op::Unlink {
            parent: parent,
            name: name.as_bytes().to_vec(),
        })
    }

    #[test]
    fn create_checks_names_parents_and_inos() {
        let mut table = table();
        table
            .apply(&create(1, "file", 2, Kind::File), &PLACE)
            .unwrap();

        for bad in ["", ".", "..", "a/b", "a\0b"] {
            assert_eq!(
                code(table.apply(&create(1, bad, 9, Kind::File), &PLACE)),
                libc::EINVAL,
                "{bad:?}"
            );
        }
        assert_eq!(
            code(table.apply(&create(1, &"x".repeat(256), 9, Kind::File), &PLACE)),
            libc::ENAMETOOLONG
        );
        assert_eq!(
            code(table.apply(&create(1, "file", 9, Kind::File), &PLACE)),
            libc::EEXIST
        );
        assert_eq!(
            code(table.apply(&create(1, "other", 2, Kind::File), &PLACE)),
            libc::EEXIST
        );
        assert_eq!(
            code(table.apply(&create(1, "other", 1, Kind::File), &PLACE)),
            libc::EEXIST
        );
        assert_eq!(
            code(table.apply(&create(2, "child", 9, Kind::File), &PLACE)),
            libc::ENOTDIR
        );
        assert_eq!(
            code(table.apply(&create(77, "child", 9, Kind::File), &PLACE)),
            libc::ENOENT
        );
        assert_eq!(table.next_ino, 3);
    }

    #[test]
    fn create_wants_a_target_only_for_symlinks() {
        let mut table = table();
        let mut with_target = create(1, "f", 2, Kind::File);
        if let LogOp::Change(Op::Create { target, .. }) = &mut with_target {
            *target = Some(b"x".to_vec());
        }
        let mut without_target = create(1, "s", 3, Kind::Symlink);
        if let LogOp::Change(Op::Create { target, .. }) = &mut without_target {
            *target = None;
        }

        assert_eq!(code(table.apply(&with_target, &PLACE)), libc::EINVAL);
        assert_eq!(code(table.apply(&without_target, &PLACE)), libc::EINVAL);
        table
            .apply(&create(1, "s", 3, Kind::Symlink), &PLACE)
            .unwrap();
        assert_eq!(table.attr(3).unwrap().size, 6);
    }

    #[test]
    fn diff_lists_added_removed_and_changed_paths() {
        let mut old = table();
        old.apply(&create(1, "dir", 2, Kind::Dir), &PLACE).unwrap();
        old.apply(&create(2, "keep", 3, Kind::File), &PLACE)
            .unwrap();
        old.apply(&create(2, "gone", 4, Kind::File), &PLACE)
            .unwrap();
        old.apply(&create(2, "edit", 5, Kind::File), &PLACE)
            .unwrap();
        let mut new = old.clone();
        new.apply(&unlink(2, "gone"), &PLACE).unwrap();
        new.apply(
            &LogOp::Write {
                ino: 5,
                offset: 0,
                data_offset: 0,
                len: 3,
            },
            &PLACE,
        )
        .unwrap();
        new.apply(&create(1, "sub", 6, Kind::Dir), &PLACE).unwrap();
        new.apply(&create(6, "new", 7, Kind::File), &PLACE).unwrap();

        let (changes, cut) = diff(&old, &new);
        let seen: Vec<(&str, ChangeKind)> = changes
            .iter()
            .map(|change| (change.path.as_str(), change.change))
            .collect();
        assert!(!cut);
        assert_eq!(
            seen,
            vec![
                ("/dir/edit", ChangeKind::Changed),
                ("/dir/gone", ChangeKind::Removed),
                ("/sub", ChangeKind::Added),
                ("/sub/new", ChangeKind::Added),
            ]
        );
        assert_eq!(diff(&old, &old).0, vec![]);
    }

    #[test]
    fn link_and_unlink_count_links() {
        let mut table = table();
        table.apply(&create(1, "a", 2, Kind::File), &PLACE).unwrap();
        table.apply(&create(1, "d", 3, Kind::Dir), &PLACE).unwrap();
        table
            .apply(
                &LogOp::Change(Op::Link {
                    parent: 3,
                    name: b"b".to_vec(),
                    ino: 2,
                }),
                &PLACE,
            )
            .unwrap();

        assert_eq!(table.attr(2).unwrap().nlink, 2);
        assert_eq!(
            code(table.apply(
                &LogOp::Change(Op::Link {
                    parent: 1,
                    name: b"dd".to_vec(),
                    ino: 3
                }),
                &PLACE
            )),
            libc::EPERM
        );
        assert_eq!(
            code(table.apply(
                &LogOp::Change(Op::Link {
                    parent: 1,
                    name: b"x".to_vec(),
                    ino: 99
                }),
                &PLACE
            )),
            libc::ENOENT
        );
        assert_eq!(code(table.apply(&unlink(1, "d"), &PLACE)), libc::ENOTEMPTY);
        table.apply(&unlink(1, "a"), &PLACE).unwrap();
        assert_eq!(table.attr(2).unwrap().nlink, 1);
        table.apply(&unlink(3, "b"), &PLACE).unwrap();
        assert!(table.attr(2).is_none());
        assert_eq!(code(table.apply(&unlink(3, "b"), &PLACE)), libc::ENOENT);
        table.apply(&unlink(1, "d"), &PLACE).unwrap();
        assert_eq!(table.inodes.len(), 1);
    }

    #[test]
    fn nodes_report_directory_link_counts() {
        let mut table = table();
        table.apply(&create(1, "a", 2, Kind::Dir), &PLACE).unwrap();
        table.apply(&create(1, "b", 3, Kind::Dir), &PLACE).unwrap();
        table.apply(&create(1, "f", 4, Kind::File), &PLACE).unwrap();

        let nodes = table.nodes();
        assert_eq!(nodes[0].attr.nlink, 4);
        assert_eq!(nodes[1].attr.nlink, 2);
        assert_eq!(nodes[0].entries.as_ref().unwrap().len(), 3);
        assert_eq!(table.attr(1).unwrap(), nodes[0].attr);
    }

    #[test]
    fn subdirectory_counts_follow_every_op_and_a_reload() {
        let mut table = table();
        for (parent, name, ino) in [(1, "a", 2), (1, "b", 3), (2, "c", 4), (2, "d", 5)] {
            table
                .apply(&create(parent, name, ino, Kind::Dir), &PLACE)
                .unwrap();
        }
        table.apply(&create(2, "f", 6, Kind::File), &PLACE).unwrap();
        table.apply(&rename(2, "c", 3, "c"), &PLACE).unwrap();
        table.apply(&rename(2, "d", 3, "c"), &PLACE).unwrap();
        table.apply(&rename(3, "c", 3, "e"), &PLACE).unwrap();
        table.apply(&create(1, "g", 7, Kind::Dir), &PLACE).unwrap();
        table.apply(&unlink(1, "g"), &PLACE).unwrap();
        let links: Vec<u32> = [1, 2, 3].map(|ino| table.attr(ino).unwrap().nlink).to_vec();
        assert_eq!(links, [4, 2, 3]);

        let loaded: Table = bincode::deserialize(&bincode::serialize(&table).unwrap()).unwrap();
        assert_eq!(loaded, table);
    }

    #[test]
    fn pages_list_a_directory_in_name_order() {
        let mut table = table();
        for (name, ino) in [("c", 2), ("a", 3), ("b", 4)] {
            table
                .apply(&create(1, name, ino, Kind::Dir), &PLACE)
                .unwrap();
        }
        table
            .apply(&create(3, "inner", 5, Kind::File), &PLACE)
            .unwrap();

        let first = table.page(1, None, 2).unwrap();
        let names: Vec<&[u8]> = first
            .entries
            .iter()
            .map(|(name, _)| name.as_slice())
            .collect();
        assert_eq!(names, [b"a".as_slice(), b"b"]);
        assert_eq!(first.next.as_deref(), Some(b"b".as_slice()));
        assert_eq!(first.entries[0].1.entries, None);
        assert_eq!(first.entries[0].1.attr.nlink, 2);
        assert_eq!(first.dir, table.attr(1).unwrap());
        let rest = table.page(1, first.next.as_deref(), 2).unwrap();
        assert_eq!(rest.entries.len(), 1);
        assert_eq!(rest.entries[0].0, b"c");
        assert_eq!(rest.next, None);
        assert_eq!(
            table.page(5, None, 2).err().map(|refusal| refusal.code),
            Some(libc::ENOTDIR)
        );
    }

    #[test]
    fn rename_replaces_and_guards_directories() {
        let mut table = table();
        table.apply(&create(1, "a", 2, Kind::Dir), &PLACE).unwrap();
        table.apply(&create(2, "b", 3, Kind::Dir), &PLACE).unwrap();
        table.apply(&create(1, "f", 4, Kind::File), &PLACE).unwrap();
        table.apply(&create(1, "g", 5, Kind::File), &PLACE).unwrap();

        assert_eq!(
            code(table.apply(&rename(1, "a", 3, "loop"), &PLACE)),
            libc::EINVAL
        );
        assert_eq!(
            code(table.apply(&rename(1, "a", 2, "self"), &PLACE)),
            libc::EINVAL
        );
        assert_eq!(
            code(table.apply(&rename(1, "f", 1, "a"), &PLACE)),
            libc::EISDIR
        );
        assert_eq!(
            code(table.apply(&rename(1, "a", 1, "f"), &PLACE)),
            libc::ENOTDIR
        );
        assert_eq!(
            code(table.apply(&rename(1, "missing", 1, "x"), &PLACE)),
            libc::ENOENT
        );
        assert_eq!(
            code(table.apply(&rename(1, "f", 1, "bad/name"), &PLACE)),
            libc::EINVAL
        );
        table.apply(&rename(1, "f", 1, "g"), &PLACE).unwrap();
        assert!(table.attr(5).is_none());
        assert_eq!(table.resolve(&[b"g".to_vec()]).unwrap(), 4);
        table.apply(&rename(2, "b", 1, "moved"), &PLACE).unwrap();
        assert_eq!(table.resolve(&[b"moved".to_vec()]).unwrap(), 3);
        table.apply(&rename(1, "a", 3, "inside"), &PLACE).unwrap();
        assert_eq!(
            table
                .resolve(&[b"moved".to_vec(), b"inside".to_vec()])
                .unwrap(),
            2
        );
    }

    #[test]
    fn exchange_swaps_entries_and_guards_directories() {
        let mut table = table();
        table.apply(&create(1, "a", 2, Kind::Dir), &PLACE).unwrap();
        table.apply(&create(2, "b", 3, Kind::Dir), &PLACE).unwrap();
        table.apply(&create(1, "f", 4, Kind::File), &PLACE).unwrap();
        let exchange = |parent: Ino, name: &str, new_parent: Ino, new_name: &str| {
            LogOp::Change(Op::Exchange {
                parent: parent,
                name: name.as_bytes().to_vec(),
                new_parent: new_parent,
                new_name: new_name.as_bytes().to_vec(),
            })
        };

        assert_eq!(
            code(table.apply(&exchange(1, "a", 2, "b"), &PLACE)),
            libc::EINVAL
        );
        assert_eq!(
            code(table.apply(&exchange(1, "f", 1, "missing"), &PLACE)),
            libc::ENOENT
        );
        table.apply(&exchange(1, "f", 2, "b"), &PLACE).unwrap();
        assert_eq!(table.resolve(&[b"f".to_vec()]).unwrap(), 3);
        assert_eq!(table.resolve(&[b"a".to_vec(), b"b".to_vec()]).unwrap(), 4);
        assert_eq!(table.parent(3), Some(1));
        assert_eq!(table.attr(1).unwrap().nlink, 4);
        assert_eq!(table.attr(2).unwrap().nlink, 2);
        assert!(table.inside(4, 2));
        table.apply(&exchange(1, "f", 1, "f"), &PLACE).unwrap();
        assert_eq!(table.resolve(&[b"f".to_vec()]).unwrap(), 3);
    }

    /// A file is inside a directory while a link to it is: links, renames and unlinks move
    /// what `inside` says, and a directory is inside by its parents.
    #[test]
    fn inside_follows_every_link() {
        let mut table = table();
        for op in [
            create(ROOT_INO, "a", 2, Kind::Dir),
            create(ROOT_INO, "b", 3, Kind::Dir),
            create(2, "f", 4, Kind::File),
            create(2, "sub", 5, Kind::Dir),
        ] {
            table.apply(&op, &PLACE).unwrap();
        }
        let link = LogOp::Change(Op::Link {
            parent: 3,
            name: b"g".to_vec(),
            ino: 4,
        });
        table.apply(&link, &PLACE).unwrap();
        assert!(table.inside(4, 2) && table.inside(4, 3) && table.inside(5, 2));
        table.apply(&unlink(2, "f"), &PLACE).unwrap();
        assert!(!table.inside(4, 2) && table.inside(4, 3));
        table.apply(&rename(3, "g", 5, "h"), &PLACE).unwrap();
        assert!(table.inside(4, 2) && table.inside(4, 5) && !table.inside(4, 3));
        table.apply(&rename(2, "sub", 3, "sub"), &PLACE).unwrap();
        assert!(table.inside(4, 3) && !table.inside(4, 2) && table.inside(4, ROOT_INO));
    }

    /// A read's atime moves forward only, leaves the ctime, and skips a gone inode; utimensat
    /// sets it as given and stamps the ctime.
    #[test]
    fn accessed_moves_atime_without_ctime() {
        let mut table = table();
        table
            .apply(&create(ROOT_INO, "f", 2, Kind::File), &PLACE)
            .unwrap();
        let later = Place {
            time_ns: 50,
            ..PLACE
        };
        let read = |atime_ns| LogOp::Change(Op::Accessed { ino: 2, atime_ns });
        table.apply(&read(40), &later).unwrap();
        table.apply(&read(30), &later).unwrap();
        let times = |table: &Table| {
            let attr = table.attr(2).unwrap();
            (attr.atime_ns, attr.mtime_ns, attr.ctime_ns)
        };
        assert_eq!(times(&table), (40, 5, 7));
        let utimens = LogOp::Change(Op::SetAttr {
            ino: 2,
            mode: None,
            uid: None,
            gid: None,
            size: None,
            atime_ns: Some(1),
            mtime_ns: None,
        });
        table.apply(&utimens, &later).unwrap();
        assert_eq!(times(&table), (1, 5, 50));
        table.apply(&unlink(ROOT_INO, "f"), &later).unwrap();
        table.apply(&read(60), &later).unwrap();
    }

    #[test]
    fn stamp_changed_marks_only_what_a_restore_changes() {
        let mut checkpoint = table();
        for (name, ino) in [("same", 2), ("edited", 3), ("removed", 4)] {
            checkpoint
                .apply(&create(ROOT_INO, name, ino, Kind::File), &PLACE)
                .unwrap();
        }
        let mut live = checkpoint.clone();
        live.apply(
            &LogOp::Write {
                ino: 3,
                offset: 0,
                data_offset: 0,
                len: 4,
            },
            &PLACE,
        )
        .unwrap();
        live.apply(&unlink(ROOT_INO, "removed"), &PLACE).unwrap();
        let mut restored = checkpoint.clone();
        restored.stamp_changed(&live, 99);
        let ctime = |ino: Ino| restored.inodes[&ino].ctime_ns;
        assert_eq!((ctime(2), ctime(3), ctime(4)), (7, 99, 99));
        assert_eq!(ctime(ROOT_INO), 99);
    }

    #[test]
    fn write_and_truncate_track_size() {
        let mut table = table();
        table.apply(&create(1, "f", 2, Kind::File), &PLACE).unwrap();
        table.apply(&create(1, "d", 3, Kind::Dir), &PLACE).unwrap();
        table
            .apply(
                &LogOp::Write {
                    ino: 2,
                    offset: 10,
                    data_offset: 4,
                    len: 6,
                },
                &PLACE,
            )
            .unwrap();

        assert_eq!(table.attr(2).unwrap().size, 16);
        assert_eq!(
            code(table.apply(
                &LogOp::Write {
                    ino: 3,
                    offset: 0,
                    data_offset: 0,
                    len: 1
                },
                &PLACE
            )),
            libc::EISDIR
        );
        assert_eq!(
            code(table.apply(
                &LogOp::Write {
                    ino: 9,
                    offset: 0,
                    data_offset: 0,
                    len: 1
                },
                &PLACE
            )),
            libc::ENOENT
        );
        assert_eq!(
            code(table.apply(
                &LogOp::Write {
                    ino: 2,
                    offset: u64::MAX,
                    data_offset: 0,
                    len: 2
                },
                &PLACE
            )),
            libc::EFBIG
        );
        let shrink = LogOp::Change(Op::SetAttr {
            ino: 2,
            mode: Some(0o17777),
            uid: None,
            gid: None,
            size: Some(12),
            atime_ns: None,
            mtime_ns: None,
        });
        table.apply(&shrink, &PLACE).unwrap();
        assert_eq!(table.attr(2).unwrap().size, 12);
        assert_eq!(table.attr(2).unwrap().mode, 0o7777);
        let Body::File { extents, .. } = &table.inodes.get(&2).unwrap().body else {
            panic!("not a file")
        };
        assert_eq!(
            extents.resolve(0, 100)[0].extent,
            Extent {
                disk: 0,
                obj: 1,
                off: 104,
                len: 2
            }
        );
        let grow_dir = LogOp::Change(Op::SetAttr {
            ino: 3,
            mode: None,
            uid: None,
            gid: None,
            size: Some(1),
            atime_ns: None,
            mtime_ns: None,
        });
        assert_eq!(code(table.apply(&grow_dir, &PLACE)), libc::EISDIR);
    }
}
