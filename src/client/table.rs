//! The in-memory copy of the part of a disk a mount uses: the inodes it has looked at, the
//! changes not shipped yet, and the data cache. A directory's entries come from the server the
//! first time they are needed (`take_listing`); until then the directory is not listed, and
//! a call that needs its entries answers `NOT_LISTED`. A listed directory holds every child.
//! Under the whole lease this table is the truth and the server only hears about it later.
//! In shared mode the server is the truth: a namespace change is made here after the server
//! took it, only file data and file times are kept back, and what other clients did is taken
//! in with `adopt`. Inside a delegated directory this table is the truth again: a change made
//! there "ahead" is kept back and shipped later, as under the whole lease.

use crate::client::ranges::Ranges;
use crate::proto::{
    Attr, Changed, Ino, Kind, MAX_READ_BYTES, Node, Op, Overwrite, ROOT_INO, Usage, Was,
};
use crate::server::exclude::Prefixes;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs::{File, OpenOptions};
use std::os::unix::fs::FileExt;
use std::path::PathBuf;
use std::sync::Arc;
use std::time::{SystemTime, UNIX_EPOCH};

/// An append shipped in one commit holds at most about this much, so it lands in one piece.
const APPEND_BYTES: u64 = 16 << 20;
const FETCH_ALIGN: u64 = 128 << 10;
const FETCH_BYTES: u64 = MAX_READ_BYTES as u64;
const MAX_NAME_BYTES: usize = 255;
const MAX_PATH_DEPTH: usize = 1024;
const NEIGHBOUR_BYTES: u64 = 4 << 20;
/// Relatime: an atime older than this moves on the next read even when nothing changed since.
const RELATIME_NS: i64 = 24 * 3600 * 1_000_000_000;
const NEIGHBOUR_FILES: usize = 64;
const NEIGHBOUR_MAX_BYTES: u64 = 256 << 10;
/// How many tree entries one read plan may look at.
const NEIGHBOUR_STEPS: usize = 1024;
/// How far ahead a big file read in order is fetched at most, unless the mount says otherwise.
pub const DEFAULT_READ_AHEAD: u64 = 16 * FETCH_BYTES;
/// Past this much the slab takes no new files, so files deleted from it cannot waste more.
const SLAB_LIMIT_BYTES: u64 = 4 << 30;
/// A new file written in one piece up to this size goes into the slab.
const SLAB_MAX_BYTES: usize = 128 << 10;
const MAX_OPEN_CACHE_FILES: usize = 512;
/// How many of its former names an inode remembers.
const MAX_STOOD: usize = 8;
/// The most an inode's extended attributes may hold, names and values, as on the server.
const MAX_XATTR_BYTES: usize = crate::server::table::MAX_XATTR_BYTES;
const XATTR_CREATE: u32 = 1;
const XATTR_REPLACE: u32 = 2;

/// A Linux errno.
pub type Errno = i32;

/// Not an errno: the call needs the entries of a directory this table has not listed yet, or
/// an inode a listed one names that it has not loaded yet; `lacking` names the directory. It
/// never reaches the kernel: `Shared` lists or fills it and calls again.
pub const NOT_LISTED: Errno = -1;
/// The server has to set inode numbers aside first (`Op::Numbers`): the caller asks and tries again.
pub const NO_NUMBERS: Errno = -2;

/// One step of a ship, in the order the server must apply it.
#[derive(Debug, PartialEq, Eq)]
pub enum Item {
    /// Bytes `start..end` of file `ino`, read when the commit is built: from the slab when
    /// `slab` says where byte 0 of the file sits in it, else from the cache file of `ino`.
    /// With `append` they go to the end of the file as the server has it, in one commit.
    /// `id` tells it from any other, for `Table::sent`.
    Data {
        id: u64,
        ino: Ino,
        slab: Option<u64>,
        start: u64,
        end: u64,
        append: bool,
    },
    Meta(Op, Was),
}

/// What is left of a refused change, for the calls on its file or directory.
struct Dropped {
    errno: Errno,
    /// Open files with a handle below this one were open then: their fsync and close fail.
    before: u64,
    /// An fsync heard of it: one through a file opened since is as good as any.
    told: bool,
    left: Left,
}

impl Dropped {
    /// True for what has to be known of a file that the server has, also while the table lets go of it:
    /// that it misses bytes, or an error that nobody heard yet.
    fn lasts(&self) -> bool {
        match self.left {
            Left::Gone => false,
            Left::Short | Left::Mended => true,
            Left::Whole => !self.told,
        }
    }

    fn is_gone(&self) -> bool {
        self.left == Left::Gone
    }
}

/// How a file stands after one of its changes was refused.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Left {
    /// The server has no such file: nothing is written to it any more.
    Gone,
    /// It misses bytes, and the table still shows them: nothing is written to it before `mend`.
    Short,
    /// It misses bytes, and the table shows what the server has. It takes no other file's place
    /// until it is emptied: what is written then is whole.
    Mended,
    /// The change was about something else, such as a name in a directory.
    Whole,
}

/// A name that was looked up or made: the inode behind it and the generation the kernel must
/// be told with it.
#[derive(Debug, PartialEq, Eq)]
pub struct Found {
    pub attr: Attr,
    pub generation: u64,
}

/// What the kernel must forget after other clients changed the disk.
pub enum Stale {
    Attr(Ino),
    Data(Ino),
    Entry(Ino, Vec<u8>),
    /// Answered once the kernel was told everything queued before it.
    Barrier(std::sync::mpsc::Sender<()>),
}

/// Attribute changes of one `setattr` call. `None` leaves a field alone.
#[derive(Default)]
pub struct Change {
    pub atime_ns: Option<i64>,
    pub ctime_ns: Option<i64>,
    pub gid: Option<u32>,
    pub mode: Option<u32>,
    pub mtime_ns: Option<i64>,
    pub size: Option<u64>,
    pub uid: Option<u32>,
}

/// Where cached bytes of a file are: zeros the cache never wrote, or a place in a file.
#[derive(Clone)]
pub enum Located {
    Zeros(usize),
    At(Arc<File>, u64, usize),
}

impl Located {
    /// The bytes, read in full; a file that ends early leaves zeros, as a sparse cache file does.
    pub fn read(&self) -> Result<Vec<u8>, Errno> {
        match self {
            Located::Zeros(len) => Ok(vec![0u8; *len]),
            Located::At(file, at, len) => {
                let mut data = vec![0u8; *len];
                let mut filled = 0;
                while filled < data.len() {
                    match file
                        .read_at(&mut data[filled..], at + filled as u64)
                        .map_err(errno)?
                    {
                        0 => break,
                        count => filled += count,
                    }
                }

                Ok(data)
            }
        }
    }
}

/// Who makes a new inode and how it looks.
pub struct NewInode<'a> {
    pub gid: u32,
    pub kind: Kind,
    pub mode: u32,
    /// When it is made. The server is told the same time, so every mount shows the same.
    pub mtime_ns: i64,
    pub target: Option<&'a [u8]>,
    pub uid: u32,
}

pub struct Table {
    /// Inodes read since the last `take` whose atime moved (relatime), shipped with it.
    accessed: BTreeSet<Ino>,
    cache_dir: PathBuf,
    /// The most bytes of shipped file data the cache keeps; the least recently used go first.
    cache_limit: u64,
    /// At least the shipped file data in the cache: what `trim_cache` counted, and what came in
    /// since.
    cached: u64,
    /// Counts up whenever cached file data is dropped, so a read that was on its way to the
    /// server meanwhile does not store what it brings back.
    data_epoch: u64,
    /// In shared mode, the directories whose subtrees this mount changes alone.
    delegations: HashSet<Ino>,
    /// Inodes, but for directories, whose attributes or data changed and are not in `pending` yet.
    dirty: BTreeSet<Ino>,
    /// Directories whose times or link count changed since the last `take`.
    touched: BTreeSet<Ino>,
    /// Files whose changes the server does not have and never will, while the kernel holds them.
    dropped: HashMap<Ino, Dropped>,
    /// Inodes made since the last `take`.
    fresh: Vec<Ino>,
    inodes: HashMap<Ino, Inode>,
    /// The directory the latest `NOT_LISTED` answer was about.
    lacking: Cell<Option<Ino>>,
    /// With the writeback cache the kernel keeps file times and sends them with `setattr`.
    kernel_keeps_times: bool,
    open_files: HashMap<Ino, Arc<File>>,
    /// Directories a pull or reload brought without their entries after this table had listed
    /// them, with the entries they had: unlisted again until listed, which then tells the
    /// kernel every name that changed, as a pull that brought them would have.
    outdated: HashMap<Ino, BTreeMap<Vec<u8>, Ino>>,
    /// One append-only file for the bytes of small new files. Making a cache file per small
    /// file was the largest cost of creating one.
    slab: Option<Arc<File>>,
    slab_end: u64,
    /// What changed since the last `take`, in the order it happened: before each change of a name go
    /// the files written until then (`seal`). `None` was cancelled.
    pending: Vec<Option<Item>>,
    /// Where in `pending` the changes of a file are that was made since the last `take`, to cancel
    /// them with it.
    sealed: HashMap<Ino, Vec<usize>>,
    /// Files made and removed again since the last `take`, which the server never sees, each with the
    /// one that takes its place as an heir, 0 for none.
    cancelled: HashMap<Ino, Ino>,
    /// By directory, the names that were to be given and that the server refused, with why, until
    /// something is made there. Only names that some inode had before are kept.
    unmade: HashMap<Ino, HashMap<Vec<u8>, Errno>>,
    /// The handle the next open file or directory gets.
    handles: u64,
    /// Inode numbers `[next, end)` that the server set aside for what this mount makes ahead.
    pool: (Ino, Ino),
    /// Files the kernel answered a write to that this table then had no room for, until told.
    refused: BTreeMap<Ino, (String, Errno)>,
    /// Directories nothing may be made at or below, and where the directories of this table are in
    /// them, as far as it was asked: see `admits`.
    rules: Option<Prefixes>,
    ruled: RefCell<HashMap<Ino, Vec<usize>>>,
    /// What the disk holds with every change of this mount, and the most it may hold. Only good to
    /// refuse a change early: the server decides.
    room: Usage,
    /// The part of `room` that `take` has not handed over: bytes and inodes.
    grown: (i64, i64),
    /// True in shared mode and on read-only mounts: the server is the truth.
    shared: bool,
    /// Inodes without a name that the kernel still holds.
    unlinked: BTreeSet<Ino>,
    /// Inodes the kernel may still reach by a name that does not lead to them any more, with the
    /// threads whose open of one was answered ESTALE: those of `unlinked` that another client
    /// removed, and files that have a new generation since they were closed.
    lost: BTreeMap<Ino, BTreeSet<u32>>,
    /// Dirty bytes that `take` has not handed to the shipper yet.
    unshipped_bytes: u64,
    read_ahead: u64,
    /// The id of the latest item `take` handed over.
    last_item: u64,
    /// Counts reads, so the cache can tell which file was used last.
    tick: u64,
}

enum Body {
    /// `entries` are known only once `listed`; before that they are empty.
    Dir {
        entries: BTreeMap<Vec<u8>, Ino>,
        listed: bool,
        parent: Ino,
    },
    File(FileState),
    Symlink(Vec<u8>),
    /// A FIFO or a socket: no bytes.
    Special,
}

#[derive(Default)]
struct FileState {
    /// Bytes written with O_APPEND in shared mode and not shipped yet, each range at most
    /// `APPEND_BYTES`. They are also in `dirty`, which `take` takes them out of.
    appends: Vec<(u64, u64)>,
    dirty: Ranges,
    has_cache_file: bool,
    /// A directory that names the file, to find the files likely read next. 0 when unknown.
    home: Ino,
    present: Ranges,
    /// What `take` handed over and the server has not confirmed: the id and the range of each
    /// item. The shipper reads these bytes from the cache when it builds the commit.
    sending: Vec<(u64, u64, u64)>,
    /// Where the whole file sits in the slab, while it was written once and never changed.
    slab_at: Option<u64>,
    /// The smallest size since the last `take`, when the file was cut.
    truncated_to: Option<u64>,
    /// The table's `tick` when the file was last read or filled.
    used: u64,
    /// Where the last read ended, and how far ahead of it to fetch while reads go on in
    /// order: it doubles with every read that does, up to the mount's read-ahead.
    read_end: u64,
    window: u64,
    /// Read-ahead was asked for up to here.
    asked_to: u64,
}

impl FileState {
    /// The bytes only this mount has: written here and not confirmed by the server. They stay
    /// in the cache as they were written.
    fn unsent(&self) -> Ranges {
        let mut unsent = self.dirty.clone();
        for (_, start, end) in &self.sending {
            unsent.insert(*start, *end);
        }

        unsent
    }
}

struct Inode {
    attr: Attr,
    body: Body,
    /// Index in `pending` of the op that made it, while nothing else names the inode.
    created_at: Option<usize>,
    /// Counts up when another client changed the content of a file. The kernel keeps size and
    /// times of a file it writes to itself, and only a new generation makes it take ours.
    generation: u64,
    /// The time of the last change as the server has it, while this mount has a later word on it that the
    /// server did not confirm.
    told_mtime: Option<i64>,
    /// The generation the kernel was told last, and the first handle after that: it dropped the inode
    /// that the handles below are on.
    told_generation: (u64, u64),
    /// How many times it is open here.
    opens: u32,
    /// Written past the kernel's cache, which then goes on showing the time it knew.
    past_kernel: bool,
    /// Handles below this one are of an earlier inode of this number, which the server never had: a
    /// call with one is about that file and must not reach this one.
    from: u64,
    /// How many references the kernel holds.
    lookups: u64,
    /// Set when a restore replaced the inode while the kernel held it: the kernel's inode is
    /// the file as it was, so its requests fail with ESTALE until a lookup hands out the new
    /// generation, which makes the kernel drop the old inode.
    stale: bool,
    /// The names it had before it was moved, latest last, to see what was made there since.
    stood: Vec<(Ino, Vec<u8>)>,
    /// Its removal was refused because it is the last copy, see `may_remove`.
    warned: bool,
    /// Extended attributes by name, None until they were fetched.
    xattrs: Option<Xattrs>,
}

impl Inode {
    /// Call before its times change here ahead of the server.
    fn keep_times(&mut self) {
        self.told_mtime.get_or_insert(self.attr.mtime_ns);
    }

    /// What the kernel is told for a name that leads here, with `handles` the next handle.
    fn tell(&mut self, handles: u64) -> Found {
        self.lookups += 1;
        if self.told_generation.0 != self.generation {
            self.told_generation = (self.generation, handles);
        }

        Found {
            attr: self.attr.clone(),
            generation: self.generation,
        }
    }
}

/// An inode's extended attributes by name.
pub type Xattrs = BTreeMap<Vec<u8>, Vec<u8>>;

impl Table {
    /// Builds the table from nodes the server sent, at least the root: a directory sent with
    /// its entries is listed. `cache_dir` must be empty and private to this mount. `shared` is
    /// false only for the holder of the whole lease.
    pub fn load(nodes: Vec<Node>, cache_dir: PathBuf, shared: bool) -> anyhow::Result<Table> {
        let mut table = Table {
            accessed: BTreeSet::new(),
            cache_dir: cache_dir,
            cache_limit: u64::MAX,
            cached: 0,
            data_epoch: 0,
            delegations: HashSet::new(),
            dirty: BTreeSet::new(),
            touched: BTreeSet::new(),
            sealed: HashMap::new(),
            cancelled: HashMap::new(),
            unmade: HashMap::new(),
            handles: 1,
            dropped: HashMap::new(),
            fresh: Vec::new(),
            inodes: HashMap::with_capacity(nodes.len()),
            kernel_keeps_times: false,
            lacking: Cell::new(None),
            open_files: HashMap::new(),
            outdated: HashMap::new(),
            pending: Vec::new(),
            pool: (0, 0),
            refused: BTreeMap::new(),
            rules: None,
            ruled: RefCell::default(),
            room: Usage {
                bytes: 0,
                inodes: 0,
                max_bytes: None,
                max_inodes: None,
            },
            grown: (0, 0),
            shared: shared,
            slab: None,
            slab_end: 0,
            unlinked: BTreeSet::new(),
            lost: BTreeMap::new(),
            unshipped_bytes: 0,
            read_ahead: DEFAULT_READ_AHEAD,
            last_item: 0,
            tick: 0,
        };
        for bucket in 0..256 {
            std::fs::create_dir_all(table.cache_dir.join(format!("{bucket:02x}")))?;
        }
        table.inodes = build_inodes(nodes);
        if !matches!(
            table.inodes.get(&ROOT_INO).map(|inode| &inode.body),
            Some(Body::Dir { .. })
        ) {
            anyhow::bail!("the disk has no root directory");
        }

        Ok(table)
    }

    /// Takes in what other clients changed: each inode as the server has it now. Only what the
    /// table holds is changed, and what a listed directory names now is added; the rest is
    /// fetched when it is used. Returns what the kernel must forget, and the `(directory,
    /// inode)` names of a listed directory that point at inodes the answer did not bring,
    /// which the caller fetches (`take_named`).
    pub fn adopt(&mut self, changes: Vec<Changed>) -> (Vec<Stale>, Vec<(Ino, Ino)>) {
        let mut stale = Vec::new();
        let listed: HashSet<Ino> = changes
            .iter()
            .filter(|change| self.is_listed(change.ino) == Ok(true))
            .map(|change| change.ino)
            .collect();
        let named: HashSet<Ino> = changes
            .iter()
            .filter(|change| listed.contains(&change.ino) && !self.owns(change.ino))
            .filter_map(|change| change.node.as_ref()?.entries.as_ref())
            .flat_map(|entries| entries.iter().map(|(_, child)| *child))
            .collect();
        for change in changes {
            match change.node {
                Some(mut node)
                    if self.inodes.contains_key(&change.ino) || named.contains(&change.ino) =>
                {
                    if !self.inodes.contains_key(&change.ino) {
                        node.entries = None;
                    }
                    self.adopt_node(node, change.data, &mut stale);
                }
                Some(_) => {}
                None => {
                    if change.hidden && self.dirty.contains(&change.ino) {
                        let lost = (self.path(change.ino), libc::EACCES);
                        self.refused.insert(change.ino, lost);
                    }
                    self.lose(change.ino, &mut stale);
                    if change.hidden && self.inodes.contains_key(&change.ino) {
                        self.note_refused(change.ino, libc::EACCES, Left::Gone);
                    }
                }
            }
        }
        let listed: Vec<Ino> = listed.into_iter().collect();
        for dir in &listed {
            self.adopt_children(*dir);
        }

        (stale, self.missing_in(&listed))
    }

    pub fn attr(&self, ino: Ino) -> Result<Attr, Errno> {
        self.live(ino).map(|inode| inode.attr.clone())
    }

    /// Makes a file, directory or symlink and counts one kernel reference on it. `ino` is the
    /// number the server picked. Without it the change is made ahead and the table picks the
    /// number, from the ones the server set aside for this mount. `NO_NUMBERS` when none is left.
    pub fn create(
        &mut self,
        parent: Ino,
        name: &[u8],
        new: &NewInode,
        ino: Option<Ino>,
    ) -> Result<Found, Errno> {
        check_name(name)?;
        let ahead = ino.is_none();
        match (self.dir(parent)?.get(name).copied(), ino) {
            (Some(_), None) => return Err(libc::EEXIST),
            (Some(outdated), Some(_)) => drop(self.drop_link(outdated, false)),
            (None, None) => {
                self.admits(parent, name, None, new.kind == Kind::Dir)?;
                self.fits(0, 1)?;
            }
            (None, Some(_)) => {}
        }
        let ino = match ino {
            Some(ino) => ino,
            None => {
                self.numbered()?;
                self.pool.0 += 1;
                self.pool.0 - 1
            }
        };
        let now = new.mtime_ns;
        let attr = Attr {
            ino: ino,
            kind: new.kind,
            mode: new.mode & 0o7777,
            uid: new.uid,
            gid: new.gid,
            size: new.target.map_or(0, |target| target.len() as u64),
            nlink: if new.kind == Kind::Dir { 2 } else { 1 },
            atime_ns: now,
            mtime_ns: now,
            ctime_ns: now,
        };
        let body = match new.kind {
            Kind::Dir => Body::Dir {
                entries: BTreeMap::new(),
                listed: true,
                parent: parent,
            },
            Kind::File => Body::File(FileState {
                home: parent,
                ..FileState::default()
            }),
            Kind::Symlink => Body::Symlink(new.target.unwrap_or_default().to_vec()),
            Kind::Fifo | Kind::Socket | Kind::Whiteout => Body::Special,
        };
        let mut created_at = None;
        if ahead {
            self.seal();
            created_at = (new.kind != Kind::Dir).then_some(self.pending.len());
            let op = Op::Create {
                parent: parent,
                name: name.to_vec(),
                ino: ino,
                kind: new.kind,
                mode: attr.mode,
                uid: new.uid,
                gid: new.gid,
                target: new.target.map(<[u8]>::to_vec),
                mtime_ns: now,
            };
            self.pending.push(Some(Item::Meta(op, Was::default())));
            self.fresh.push(ino);
        }
        self.grow(0, 1, ahead);
        // The kernel may still hold a file of this number that the server never had.
        let before = self
            .inodes
            .get(&ino)
            .map(|old| (old.generation + 1, old.lookups));
        let (generation, held) = before.unwrap_or((0, 0));
        if before.is_some() {
            self.discard(ino);
        }
        self.inodes.insert(
            ino,
            Inode {
                attr: attr.clone(),
                body: body,
                created_at: created_at,
                from: before.map_or(0, |_| self.handles),
                generation: generation,
                lookups: held + 1,
                opens: 0,
                past_kernel: false,
                stale: false,
                stood: Vec::new(),
                told_generation: (generation, 0),
                told_mtime: None,
                warned: false,
                xattrs: Some(Xattrs::new()),
            },
        );
        self.dir_mut(parent)?.insert(name.to_vec(), ino);
        self.made(parent, name);
        self.touch_dir(parent, if new.kind == Kind::Dir { 1 } else { 0 }, ahead);

        Ok(Found {
            attr: attr,
            generation: generation,
        })
    }

    /// Hands this mount the subtrees under `dirs`, and with `inos` a new range of inode
    /// numbers for what it makes inside them.
    pub fn delegate(&mut self, dirs: &[Ino], inos: Option<(Ino, Ino)>) {
        self.delegations.extend(dirs);
        if let Some(inos) = inos {
            self.pool = inos;
        }
    }

    /// The directories this mount changes alone.
    pub fn delegations(&self) -> Vec<Ino> {
        self.delegations.iter().copied().collect()
    }

    /// Gives up inodes that this mount made and never shipped, when it lost its lease.
    pub fn disown(&mut self, made: &[Ino]) {
        for ino in made {
            self.lose(*ino, &mut Vec::new());
            match self.inodes.contains_key(ino) {
                true => self.note_refused(*ino, libc::EIO, Left::Gone),
                false => drop(self.dropped.remove(ino)),
            }
        }
    }

    /// One line that says what an unshipped change was, for the log of a lost lease.
    pub fn describe(&self, item: &Item) -> String {
        let under = |parent: &Ino, name: &[u8]| {
            let dir = self.path(*parent);
            let name = String::from_utf8_lossy(name);

            format!("{}/{name}", dir.trim_end_matches('/'))
        };
        match item {
            Item::Data {
                ino, start, end, ..
            } => {
                format!(
                    "{} bytes at offset {start} of {}",
                    end - start,
                    self.path(*ino)
                )
            }
            Item::Meta(Op::Create { parent, name, .. }, _) => {
                format!("create {}", under(parent, name))
            }
            Item::Meta(Op::Link { parent, name, ino }, _) => {
                format!("link {} to {}", under(parent, name), self.path(*ino))
            }
            Item::Meta(
                Op::Rename {
                    parent,
                    name,
                    new_parent,
                    new_name,
                },
                _,
            ) => format!(
                "rename {} to {}",
                under(parent, name),
                under(new_parent, new_name)
            ),
            Item::Meta(Op::SetAttr { ino, size, .. }, _) => match size {
                Some(size) => format!("size {size} and attributes of {}", self.path(*ino)),
                None => format!("attributes of {}", self.path(*ino)),
            },
            Item::Meta(Op::Accessed { ino, .. }, _) => format!("atime of {}", self.path(*ino)),
            Item::Meta(Op::Numbers, _) => "inode numbers".to_string(),
            Item::Meta(Op::Unlink { parent, name }, _) => format!("remove {}", under(parent, name)),
            Item::Meta(
                Op::Exchange {
                    parent,
                    name,
                    new_parent,
                    new_name,
                },
                _,
            ) => format!(
                "exchange {} and {}",
                under(parent, name),
                under(new_parent, new_name)
            ),
            Item::Meta(Op::Write { ino, .. } | Op::Append { ino, .. }, _) => {
                format!("data of {}", self.path(*ino))
            }
            Item::Meta(Op::SetXattr { ino, name, .. } | Op::RemoveXattr { ino, name }, _) => {
                let name = String::from_utf8_lossy(name);
                format!("extended attribute {name} of {}", self.path(*ino))
            }
        }
    }

    /// The files with changes `take` has not handed over, for a message.
    pub fn unsent(&self) -> impl Iterator<Item = String> + '_ {
        let pending = self.pending.iter().flatten();
        let dirty = self.dirty.iter().filter(|ino| {
            let inode = self.inodes.get(ino);
            inode.is_some_and(|inode| inode.attr.kind != Kind::Dir && inode.attr.nlink > 0)
        });

        pending
            .flat_map(|item| self.subjects(item))
            .chain(dirty.map(|ino| self.path(*ino)))
    }

    /// The paths a change that was refused is about, as the program knows them: every name the file
    /// has now, or the names the change is about when they are not what the program was told. None of
    /// a file that is gone here too, or of a directory's times.
    pub fn subjects(&self, item: &Item) -> Vec<String> {
        let under = |parent: &Ino, name: &[u8]| {
            let dir = self.path(*parent);
            format!(
                "{}/{}",
                dir.trim_end_matches('/'),
                String::from_utf8_lossy(name)
            )
        };
        match item {
            Item::Data { ino, .. }
            | Item::Meta(
                Op::SetAttr { ino, .. } | Op::SetXattr { ino, .. } | Op::RemoveXattr { ino, .. },
                _,
            ) => {
                let Some(attr) = self.inodes.get(ino).map(|inode| &inode.attr) else {
                    return Vec::new();
                };
                let names = self.names_of(*ino);
                match (attr.nlink, attr.kind, names.is_empty()) {
                    (0, ..) | (_, Kind::Dir, _) => Vec::new(),
                    (.., true) => vec![self.path(*ino)],
                    _ => names.iter().map(|(dir, name)| under(dir, name)).collect(),
                }
            }
            Item::Meta(Op::Create { parent, name, .. } | Op::Link { parent, name, .. }, _) => {
                match self.names(*parent, name) {
                    true => vec![under(parent, name)],
                    false => Vec::new(),
                }
            }
            Item::Meta(Op::Unlink { parent, name }, _) => vec![under(parent, name)],
            Item::Meta(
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
                _,
            ) => vec![under(parent, name), under(new_parent, new_name)],
            Item::Meta(
                Op::Accessed { .. } | Op::Write { .. } | Op::Append { .. } | Op::Numbers,
                _,
            ) => Vec::new(),
        }
    }

    /// The inode `name` names in directory `dir`, without a kernel reference. `NOT_LISTED`
    /// while the directory is not listed.
    pub fn child(&self, dir: Ino, name: &[u8]) -> Result<Ino, Errno> {
        self.dir(dir)?.get(name).copied().ok_or(libc::ENOENT)
    }

    /// Counts up whenever cached file data was dropped.
    pub fn data_epoch(&self) -> u64 {
        self.data_epoch
    }

    /// What the close of a file gets that was open when a change of it was refused. It does not count as
    /// heard: it may be the copy of a child process, whose close nobody looks at.
    pub fn dropped(&self, ino: Ino, handle: u64) -> Option<Errno> {
        let dropped = self.dropped.get(&ino)?;

        (handle < dropped.before).then_some(dropped.errno)
    }

    /// The same for an fsync, which also the first one to open the file since hears it from.
    pub fn dropped_unheard(&mut self, ino: Ino, handle: u64) -> Option<Errno> {
        let dropped = self.dropped.get_mut(&ino)?;
        let hears = handle < dropped.before || !dropped.told;
        dropped.told = true;

        hears.then_some(dropped.errno)
    }

    /// Fails for a rename or, with `both`, an exchange that would put a file that misses bytes in the
    /// place of another one: that one is whole.
    pub fn may_replace(
        &self,
        (parent, name): (Ino, &[u8]),
        (new_parent, new_name): (Ino, &[u8]),
        both: bool,
    ) -> Result<(), Errno> {
        let (first, second) = (self.leads(parent, name), self.leads(new_parent, new_name));
        if second == 0 || first == second {
            return Ok(());
        }
        let short = |ino: Ino| {
            let dropped = self.dropped.get(&ino);
            let dropped =
                dropped.filter(|dropped| [Left::Short, Left::Mended].contains(&dropped.left));

            dropped.map(|dropped| dropped.errno)
        };
        match short(first).or_else(|| short(second).filter(|_| both)) {
            Some(errno) => Err(errno),
            None => Ok(()),
        }
    }

    /// The inode `name` in directory `parent` leads to, 0 for none.
    pub fn leads(&self, parent: Ino, name: &[u8]) -> Ino {
        self.child(parent, name).unwrap_or(0)
    }

    /// What `op` is made on if it is made now.
    pub fn named_by(&self, op: &Op) -> Was {
        let (first, second) = match op {
            Op::Create { parent, name, .. }
            | Op::Link { parent, name, .. }
            | Op::Unlink { parent, name } => (self.leads(*parent, name), 0),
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
            } => (self.leads(*parent, name), self.leads(*new_parent, new_name)),
            _ => (0, 0),
        };
        let heir = match op {
            Op::Unlink { parent, name } => self.heir(*parent, name),
            Op::Rename {
                new_parent,
                new_name,
                ..
            } if first != second => self.heir(*new_parent, new_name),
            _ => 0,
        };

        Was {
            first: first,
            second: second,
            heir: heir,
        }
    }

    /// The file that has to hold what `name` in directory `dir` leads to once that name is taken
    /// away, see `Was`.
    pub fn heir(&self, dir: Ino, name: &[u8]) -> Ino {
        let ino = self.leads(dir, name);
        let Some(inode) = self.inodes.get(&ino) else {
            return 0;
        };
        match (inode.attr.kind, inode.attr.nlink) {
            (Kind::Dir, _) => 0,
            (_, 2..) => ino,
            _ => self.stand_in(dir, name).unwrap_or(0),
        }
    }

    /// Fails for taking away the last name of a file whose bytes are nowhere else: while what was to
    /// hold them instead misses some, and once when that was refused and is not there.
    pub fn may_remove(&mut self, dir: Ino, name: &[u8]) -> Result<(), Errno> {
        let (ino, heir) = (self.leads(dir, name), self.heir(dir, name));
        let other = heir != ino && self.misses(heir);
        if let Some(dropped) = self.dropped.get(&heir).filter(|_| other) {
            return Err(dropped.errno);
        }
        let refused = self.stand_in(dir, name).err();
        match (self.inodes.get_mut(&ino), refused) {
            (Some(inode), Some(errno)) if inode.attr.kind != Kind::Dir && inode.attr.nlink < 2 => {
                match std::mem::replace(&mut inode.warned, true) {
                    true => Ok(()),
                    false => Err(errno),
                }
            }
            _ => Ok(()),
        }
    }

    /// Notes that the server refused `op` with `errno`, for the name that it was to give and that the
    /// table still shows, see `may_remove`.
    pub fn note_unmade(&mut self, op: &Op, errno: Errno) {
        let (dir, name, ino) = match op {
            Op::Create {
                parent, name, ino, ..
            }
            | Op::Link { parent, name, ino } => (*parent, name, *ino),
            Op::Rename {
                new_parent,
                new_name,
                ..
            } => (*new_parent, new_name, self.leads(*new_parent, new_name)),
            _ => return,
        };
        if ino == 0 || self.leads(dir, name) != ino {
            return;
        }
        let unmade = self.unmade.entry(dir).or_default();
        unmade.insert(name.clone(), errno);
        if let (Op::Link { .. }, Some(inode)) = (op, self.inodes.get_mut(&ino)) {
            inode.stand_at(dir, name);
        }
    }

    /// True when `ino` misses bytes, or is a file that the server never had.
    pub fn misses(&self, ino: Ino) -> bool {
        let dropped = self.dropped.get(&ino);

        dropped.is_some_and(|dropped| dropped.left != Left::Whole)
    }

    /// The errno of an op on a file or directory whose create was refused: its number may be another
    /// one's on the server by now.
    pub fn never_was(&self, op: &Op) -> Option<Errno> {
        let on = match op {
            Op::Create { parent, .. } | Op::Unlink { parent, .. } => [*parent, 0],
            Op::Link { parent, ino, .. } => [*parent, *ino],
            Op::Rename {
                parent, new_parent, ..
            }
            | Op::Exchange {
                parent, new_parent, ..
            } => [*parent, *new_parent],
            Op::SetAttr { ino, .. }
            | Op::Accessed { ino, .. }
            | Op::Write { ino, .. }
            | Op::Append { ino, .. }
            | Op::SetXattr { ino, .. }
            | Op::RemoveXattr { ino, .. } => [*ino, 0],
            Op::Numbers => [0, 0],
        };
        let gone = |ino: &Ino| self.dropped.get(ino).filter(|dropped| dropped.is_gone());

        on.iter().find_map(gone).map(|dropped| dropped.errno)
    }

    /// A handle for a file or directory that is opened now.
    pub fn handle(&mut self) -> u64 {
        self.handles += 1;

        self.handles - 1
    }

    /// Counts one more open file on `ino`.
    pub fn opened(&mut self, ino: Ino) {
        if let Some(inode) = self.inodes.get_mut(&ino) {
            inode.opens += 1;
        }
    }

    /// Counts one open file on `ino` less. Returns what the kernel must forget once nothing has the file
    /// open any more: the time it shows for one written past its cache. A new generation fails the
    /// handles on the old one, so it waits for the last of them.
    pub fn closed(&mut self, ino: Ino, handle: u64) -> Vec<Stale> {
        let Some(inode) = self
            .inodes
            .get_mut(&ino)
            .filter(|inode| handle >= inode.from)
        else {
            return Vec::new();
        };
        inode.opens = inode.opens.saturating_sub(1);
        if inode.opens > 0 || !std::mem::take(&mut inode.past_kernel) {
            return Vec::new();
        }
        inode.generation += 1;
        // An open that comes before the kernel knows would get a handle that soon fails.
        self.lost.insert(ino, BTreeSet::new());

        self.names_of(ino)
            .into_iter()
            .map(|(dir, name)| Stale::Entry(dir, name))
            .collect()
    }

    /// Refuses a call through a handle of an earlier inode of this number.
    pub fn is_of(&self, ino: Ino, handle: u64) -> Result<(), Errno> {
        match self
            .inodes
            .get(&ino)
            .is_some_and(|inode| handle < inode.from)
        {
            true => Err(libc::ESTALE),
            false => Ok(()),
        }
    }

    /// True for a handle on an inode the kernel dropped since. It still sends the time of the last write
    /// through it, which went nowhere.
    pub fn is_dropped(&self, ino: Ino, handle: u64) -> bool {
        (self.inodes.get(&ino)).is_some_and(|inode| handle < inode.told_generation.1)
    }

    /// The entries of a directory with `.` and `..` first, for one `opendir`.
    pub fn entries(&self, ino: Ino) -> Result<Vec<(Ino, Kind, Vec<u8>)>, Errno> {
        let entries = self.dir(ino)?;
        let Some(Body::Dir { parent, .. }) = self.inodes.get(&ino).map(|inode| &inode.body) else {
            return Err(libc::ENOTDIR);
        };
        let mut listing = vec![
            (ino, Kind::Dir, b".".to_vec()),
            (*parent, Kind::Dir, b"..".to_vec()),
        ];
        for (name, child) in entries {
            if let Some(inode) = self.inodes.get(child) {
                listing.push((*child, inode.attr.kind, name.clone()));
            }
        }

        Ok(listing)
    }

    /// Which reads to send so that `offset..offset + size` can be answered: `(ino, offset, len)`,
    /// the needed one first. The rest is a guess at what comes next: the small files that
    /// follow in the same directory. A big file read in order gets one chunk here and more from
    /// `ahead` meanwhile; one that does not go on from cached bytes only fetches the
    /// `FETCH_ALIGN` blocks it touches, so a random read costs one small exchange. Empty when
    /// nothing is missing.
    pub fn fetch_plan(
        &self,
        ino: Ino,
        offset: u64,
        size: u32,
    ) -> Result<Vec<(Ino, u64, u32)>, Errno> {
        let inode = self.live(ino)?;
        let Body::File(file) = &inode.body else {
            return Err(libc::EISDIR);
        };
        let file_size = inode.attr.size;
        let end = (offset + size as u64).min(file_size);
        let Some(missing) = file.present.first_gap(offset, end) else {
            return Ok(Vec::new());
        };
        let (gap_start, gap_end) = file.present.gap_around(missing, file_size);
        if file_size <= FETCH_BYTES {
            let mut plan = vec![(ino, gap_start, (gap_end - gap_start) as u32)];
            self.plan_neighbours(ino, file.home, &mut plan);
            return Ok(plan);
        }
        let mut start = gap_start.max(missing / FETCH_ALIGN * FETCH_ALIGN);
        if missing != gap_start || missing == 0 || self.read_ahead == 0 {
            let stop = gap_end.min(end.div_ceil(FETCH_ALIGN) * FETCH_ALIGN);
            return Ok(vec![(ino, start, (stop - start) as u32)]);
        }
        let ahead = start.saturating_add(FETCH_BYTES);
        let mut plan = Vec::new();
        while start < gap_end.min(ahead) {
            let stop = gap_end.min(start + FETCH_BYTES);
            plan.push((ino, start, (stop - start) as u32));
            start = stop;
        }

        Ok(plan)
    }

    /// Notes a read of `offset..offset + size` and, when the file is big and read in order,
    /// says which bytes to fetch ahead of it now: `(start, end)`. None when nothing is due.
    pub fn ahead(&mut self, ino: Ino, offset: u64, size: u32) -> Option<(u64, u64)> {
        let read_ahead = self.read_ahead;
        let inode = self.inodes.get_mut(&ino)?;
        let file_size = inode.attr.size;
        let Body::File(file) = &mut inode.body else {
            return None;
        };
        let end = (offset + size as u64).min(file_size);
        let in_order = offset == file.read_end;
        file.read_end = end;
        if !in_order || file_size <= FETCH_BYTES || read_ahead == 0 {
            file.window = 0;
            return None;
        }
        file.window = (file.window * 2).clamp(FETCH_BYTES, read_ahead.max(FETCH_BYTES));
        let limit = (end + file.window).min(file_size);
        let from = end.max(file.asked_to.min(limit));
        let gap = file.present.first_gap(from, limit)?;
        if gap >= end + file.window / 2 && file.asked_to > end {
            return None;
        }
        file.asked_to = limit;

        Some((gap, limit))
    }

    /// The reads that bring the bytes of `start..end` of `ino` the cache lacks, a chunk each.
    pub fn gaps_plan(&self, ino: Ino, start: u64, end: u64) -> Vec<(Ino, u64, u32)> {
        let Some(Inode {
            body: Body::File(file),
            ..
        }) = self.inodes.get(&ino)
        else {
            return Vec::new();
        };
        let mut plan = Vec::new();
        for (from, to) in file.present.gaps(start, end) {
            let mut at = from;
            while at < to {
                let stop = to.min(at + FETCH_BYTES);
                plan.push((ino, at, (stop - at) as u32));
                at = stop;
            }
        }

        plan
    }

    /// Stores bytes the server sent for `offset..offset + asked`, without touching anything that
    /// was written or cut locally while the request was away. A short answer means zeros.
    pub fn fill(&mut self, ino: Ino, offset: u64, asked: u32, data: &[u8]) -> Result<(), Errno> {
        let size = self.inodes.get(&ino).ok_or(libc::ENOENT)?.attr.size;
        let end = (offset + asked as u64).min(size);
        let gaps = self.file(ino)?.present.gaps(offset, end);
        for (start, stop) in gaps {
            let from = ((start - offset) as usize).min(data.len());
            let to = ((stop - offset) as usize).min(data.len());
            if from < to {
                self.cache_file(ino)?
                    .write_all_at(&data[from..to], start)
                    .map_err(errno)?;
            }
            self.cached += self.file(ino)?.present.insert(start, stop);
        }
        self.tick += 1;
        self.file(ino)?.used = self.tick;

        Ok(())
    }

    /// The kernel dropped `count` references. An unlinked inode goes away with its last one.
    pub fn forget(&mut self, ino: Ino, count: u64) {
        if let Some(inode) = self.inodes.get_mut(&ino) {
            inode.lookups = inode.lookups.saturating_sub(count);
            if inode.lookups == 0 && inode.attr.nlink == 0 {
                self.remove(ino);
            }
        }
    }

    /// Drops the cached bytes of every file that are shipped already, so the next read asks the
    /// server, and returns the kernel's copies to drop: every inode. What is not shipped yet
    /// stays.
    pub fn forget_cached(&mut self) -> Vec<Stale> {
        let inos: Vec<Ino> = self.inodes.keys().copied().collect();
        for ino in &inos {
            if self.leave_slab(*ino).is_ok()
                && let Ok(file) = self.file(*ino)
            {
                file.present = file.unsent();
            }
        }
        self.data_epoch += 1;

        inos.into_iter().map(Stale::Data).collect()
    }

    /// Sets the most shipped file data the cache keeps and how far a file read in order is
    /// fetched ahead, 0 for only what a read touches.
    pub fn set_cache(&mut self, limit: u64, read_ahead: u64) {
        self.cache_limit = limit;
        self.read_ahead = read_ahead;
    }

    /// Drops the shipped bytes of the least recently used files until the cache holds at most
    /// its limit. Bytes not shipped yet and files in the slab stay, and so do `keep`'s bytes
    /// `start..end`, which a read is about to answer from. Returns how many bytes it dropped.
    pub fn trim_cache(&mut self, keep: (Ino, u64, u64)) -> u64 {
        if self.cached <= self.cache_limit {
            return 0;
        }
        let mut files: Vec<(u64, Ino, u64)> = self
            .inodes
            .iter()
            .filter_map(|(ino, inode)| match &inode.body {
                Body::File(file) if file.slab_at.is_none() => {
                    let clean = file.present.total().saturating_sub(file.unsent().total());
                    (clean > 0).then_some((file.used, *ino, clean))
                }
                _ => None,
            })
            .collect();
        self.cached = files.iter().map(|(_, _, clean)| clean).sum();
        files.sort_unstable();
        let mut dropped = 0;
        for (_, ino, _) in files {
            if self.cached <= self.cache_limit {
                break;
            }
            let window = match keep.0 == ino {
                true => (keep.1, keep.2),
                false => (0, 0),
            };
            let freed = self.drop_clean(ino, window);
            self.cached -= freed;
            dropped += freed;
        }

        dropped
    }

    /// Drops every delegation and the inode numbers set aside, when the server no longer
    /// counts this mount as their holder.
    pub fn forget_delegations(&mut self) {
        self.delegations.clear();
        self.drop_numbers();
    }

    /// Uses the inode numbers set aside no more: what comes next asks for others.
    pub fn drop_numbers(&mut self) {
        self.pool = (0, 0);
    }

    /// The removed inodes the kernel still holds, open or mapped. The server keeps the bytes
    /// of removed files readable while a mount says it holds them.
    pub fn holding(&self) -> Vec<Ino> {
        self.unlinked.iter().copied().collect()
    }

    /// True when `thread` should get ESTALE for opening `ino`: another client removed it, or its
    /// generation is new, so the kernel reached it by a name it cached and looks the name up again. A
    /// second open by the same thread came without a name, as through `/proc/self/fd`.
    pub fn open_is_stale(&mut self, ino: Ino, thread: u32) -> bool {
        self.lost
            .get_mut(&ino)
            .is_some_and(|threads| threads.insert(thread))
    }

    /// Keeps the extended attributes the server sent for an inode.
    pub fn load_xattrs(&mut self, ino: Ino, xattrs: Xattrs) {
        if let Some(inode) = self.inodes.get_mut(&ino) {
            inode.xattrs = Some(xattrs);
        }
    }

    /// Sets the extended attribute `name` of an inode to `value`, or removes it with None.
    /// `flags` are setxattr's. With `ahead` the change is kept back; otherwise the server has
    /// it already, and attributes not fetched yet stay so.
    pub fn set_xattr(
        &mut self,
        ino: Ino,
        name: &[u8],
        value: Option<&[u8]>,
        flags: u32,
        ahead: bool,
    ) -> Result<(), Errno> {
        let inode = self.inodes.get_mut(&ino).ok_or(libc::ENOENT)?;
        let Some(xattrs) = &mut inode.xattrs else {
            return match ahead {
                true => Err(libc::EIO),
                false => Ok(()),
            };
        };
        let exists = xattrs.contains_key(name);
        match (exists, value) {
            (true, Some(_)) if flags & XATTR_CREATE != 0 => return Err(libc::EEXIST),
            (false, Some(_)) if flags & XATTR_REPLACE != 0 => return Err(libc::ENODATA),
            (false, None) => return Err(libc::ENODATA),
            _ => {}
        }
        if let Some(value) = value.filter(|_| ahead) {
            let others = xattrs.iter().filter(|(other, _)| other.as_slice() != name);
            let held: usize = others.map(|(name, value)| name.len() + value.len()).sum();
            if held + name.len() + value.len() > MAX_XATTR_BYTES {
                return Err(libc::ENOSPC);
            }
        }
        match value {
            Some(value) => xattrs.insert(name.to_vec(), value.to_vec()),
            None => xattrs.remove(name),
        };
        inode.attr.ctime_ns = now_ns();
        if ahead {
            self.seal();
            self.note_sealed(ino, self.pending.len());
            let op = match value {
                Some(value) => Op::SetXattr {
                    ino: ino,
                    name: name.to_vec(),
                    value: value.to_vec(),
                    flags: flags,
                },
                None => Op::RemoveXattr {
                    ino: ino,
                    name: name.to_vec(),
                },
            };
            self.pending.push(Some(Item::Meta(op, Was::default())));
        }

        Ok(())
    }

    /// The extended attributes of an inode, None when they were not fetched yet.
    pub fn xattrs(&self, ino: Ino) -> Result<Option<&Xattrs>, Errno> {
        Ok(self.live(ino)?.xattrs.as_ref())
    }

    pub fn inode_count(&self) -> u64 {
        self.inodes.len() as u64
    }

    /// True for a directory whose entries the table has.
    pub fn is_listed(&self, ino: Ino) -> Result<bool, Errno> {
        match &self.inodes.get(&ino).ok_or(libc::ENOENT)?.body {
            Body::Dir { listed, .. } => Ok(*listed),
            _ => Err(libc::ENOTDIR),
        }
    }

    /// True in shared mode and on read-only mounts: namespace changes go to the server first.
    pub fn is_shared(&self) -> bool {
        self.shared
    }

    /// The directory the latest `NOT_LISTED` answer was about.
    pub fn lacking(&self) -> Option<Ino> {
        self.lacking.take()
    }

    /// Adds a hard link and counts one kernel reference. With `ahead` it is kept back.
    pub fn link(
        &mut self,
        ino: Ino,
        parent: Ino,
        name: &[u8],
        ahead: bool,
    ) -> Result<Found, Errno> {
        check_name(name)?;
        self.live(ino)?;
        if ahead && self.dir(parent)?.contains_key(name) {
            return Err(libc::EEXIST);
        }
        if ahead {
            self.admits(parent, name, None, false)?;
        }
        let handles = self.handles;
        let inode = self.inodes.get_mut(&ino).ok_or(libc::ENOENT)?;
        if inode.attr.kind == Kind::Dir {
            return Err(libc::EPERM);
        }
        inode.attr.nlink += 1;
        inode.attr.ctime_ns = now_ns();
        inode.created_at = None;
        let found = inode.tell(handles);
        self.dir_mut(parent)?.insert(name.to_vec(), ino);
        self.touch_dir(parent, 0, ahead);
        if ahead {
            self.seal();
            let op = Op::Link {
                parent: parent,
                name: name.to_vec(),
                ino: ino,
            };
            self.pending.push(Some(Item::Meta(op, Was::default())));
            self.dirty.insert(ino);
        }

        Ok(found)
    }

    /// Every listed directory.
    pub fn listed_dirs(&self) -> Vec<Ino> {
        let listed = self
            .inodes
            .iter()
            .filter(|(_, inode)| matches!(inode.body, Body::Dir { listed: true, .. }));

        listed.map(|(ino, _)| *ino).collect()
    }

    /// Every inode the table holds, removed ones the kernel still holds too, and whether it is
    /// a listed directory: what a reload asks the server for again.
    pub fn loaded(&self) -> Vec<(Ino, bool)> {
        let inodes = self.inodes.iter();

        inodes
            .map(|(ino, inode)| (*ino, matches!(inode.body, Body::Dir { listed: true, .. })))
            .collect()
    }

    /// Finds a name and counts one kernel reference on what it points to.
    pub fn lookup(&mut self, parent: Ino, name: &[u8]) -> Result<Found, Errno> {
        if name.len() > MAX_NAME_BYTES {
            return Err(libc::ENAMETOOLONG);
        }
        let ino = *self.dir(parent)?.get(name).ok_or(libc::ENOENT)?;
        let handles = self.handles;
        let Some(inode) = self.inodes.get_mut(&ino) else {
            self.lacking.set(Some(parent));
            return Err(NOT_LISTED);
        };
        inode.stale = false;
        self.lost.remove(&ino);

        Ok(inode.tell(handles))
    }

    /// True when a new inode in `parent` can be made ahead: this mount changes that directory alone,
    /// and has a number left.
    pub fn may_create(&self, parent: Ino) -> bool {
        self.numbered().is_ok() && (!self.shared || self.owns(parent))
    }

    /// The names in directories `dirs` that point at inodes the table does not hold, as
    /// `(directory, inode)`. Empty for a table that adds up.
    pub fn missing_in(&self, dirs: &[Ino]) -> Vec<(Ino, Ino)> {
        let mut missing = Vec::new();
        for dir in dirs {
            if let Some(Body::Dir {
                entries,
                listed: true,
                ..
            }) = self.inodes.get(dir).map(|inode| &inode.body)
            {
                let absent = entries
                    .values()
                    .filter(|child| !self.inodes.contains_key(child));
                missing.extend(absent.map(|child| (*dir, *child)));
            }
        }

        missing
    }

    /// True when directory `parent` has an entry `name`.
    pub fn names(&self, parent: Ino, name: &[u8]) -> bool {
        self.dir(parent)
            .is_ok_and(|entries| entries.contains_key(name))
    }

    /// Notes files whose changes were dropped for good: every fsync and close of them fails.
    pub fn note_dropped(&mut self, inos: impl Iterator<Item = Ino>) {
        for ino in inos {
            self.note_refused(ino, libc::EIO, Left::Mended);
            if let Some(dropped) = self.dropped.get_mut(&ino) {
                dropped.before = u64::MAX;
            }
        }
    }

    /// Notes that the server lost changes of `ino` which it had confirmed.
    pub fn note_lost(&mut self, ino: Ino) {
        let left = match self.inodes.get(&ino).map(|inode| inode.attr.kind) {
            Some(Kind::File) => Left::Mended,
            _ => Left::Whole,
        };
        self.note_refused(ino, libc::EIO, left);
    }

    /// Notes that the server refused a change of `ino` with `errno`, and how that leaves it. What was
    /// written to a file since goes with the bytes it misses.
    pub fn note_refused(&mut self, ino: Ino, errno: Errno, left: Left) {
        let before = self.dropped.get(&ino).map(|dropped| dropped.left);
        let left = match (left, before) {
            (Left::Whole, Some(before)) => before,
            (_, Some(Left::Gone)) => Left::Gone,
            (left, _) => left,
        };
        let dropped = Dropped {
            errno: errno,
            before: self.handles,
            told: false,
            left: left,
        };
        self.dropped.insert(ino, dropped);
        if let Some(inode) = self.inodes.get_mut(&ino) {
            inode.told_mtime = None;
        }
        if [Left::Gone, Left::Short].contains(&left) {
            self.abandon(ino);
        }
    }

    /// The table shows every file as the server has it again.
    pub fn mend(&mut self) {
        self.dropped
            .retain(|ino, dropped| dropped.lasts() || self.inodes.contains_key(ino));
        let mut short = Vec::new();
        for (ino, dropped) in &mut self.dropped {
            if dropped.left == Left::Short {
                dropped.left = Left::Mended;
                short.push(*ino);
            }
        }
        for ino in short {
            self.forget_file(ino);
        }
        let stood = self.inodes.values().flat_map(|inode| &inode.stood);
        let asked: HashSet<(Ino, &[u8])> = stood.map(|(dir, name)| (*dir, &**name)).collect();
        for (dir, names) in &mut self.unmade {
            names.retain(|name, _| asked.contains(&(*dir, name)));
        }
        self.unmade.retain(|_, names| !names.is_empty());
    }

    /// Notes that the kernel answered a write to `ino` that this table refuses with `errno`. It is
    /// told as a loss with the next `take_refused`.
    pub fn refuse_answered(&mut self, ino: Ino, errno: Errno) {
        self.note_refused(ino, errno, Left::Mended);
        self.refused.insert(ino, (self.path(ino), errno));
    }

    /// Forgets what was written to `ino` and not handed over.
    fn abandon(&mut self, ino: Ino) {
        self.dirty.remove(&ino);
        if let Ok(file) = self.file(ino) {
            let bytes = file.dirty.total();
            file.dirty.clear();
            file.appends.clear();
            file.truncated_to = None;
            self.unshipped_bytes -= bytes;
        }
    }

    /// The files `refuse_answered` noted, and what the kernel must forget: it shows them with bytes
    /// that are nowhere.
    pub fn take_refused(&mut self) -> (Vec<(String, Errno)>, Vec<Stale>) {
        let refused = std::mem::take(&mut self.refused);
        let mut stale = Vec::new();
        for ino in refused.keys() {
            let names = self.names_of(*ino);
            if let Some(inode) = self.inodes.get_mut(ino) {
                inode.generation += 1;
            }
            stale.push(Stale::Data(*ino));
            stale.extend(names.into_iter().map(|(dir, name)| Stale::Entry(dir, name)));
        }

        (refused.into_values().collect(), stale)
    }

    /// Takes in what the server says the disk holds. `sent` says that it has everything `take`
    /// handed over; the size is not taken otherwise, as it would count part of that twice.
    pub fn note_usage(&mut self, usage: Usage, sent: bool) {
        let (bytes, inodes) = match sent {
            true => (
                usage.bytes.saturating_add_signed(self.grown.0),
                usage.inodes.saturating_add_signed(self.grown.1),
            ),
            false => (self.room.bytes, self.room.inodes),
        };
        self.room = Usage {
            bytes: bytes,
            inodes: inodes,
            ..usage
        };
    }

    /// Sets the patterns of directories that belong to another disk: the server refuses a change
    /// there, so a table that works ahead does too.
    pub fn set_rules(&mut self, patterns: &[String]) {
        self.rules = (!patterns.is_empty()).then(|| Prefixes::new(&[], patterns));
        self.ruled.borrow_mut().clear();
    }

    /// Refuses with EACCES the name `name` in directory `parent` at or below a directory of the
    /// rules, as `Placed` does on the server: an empty directory may be made there, and `moved`, which
    /// gets the name, may bring none with entries into such a place.
    fn admits(
        &self,
        parent: Ino,
        name: &[u8],
        moved: Option<Ino>,
        empty_dir: bool,
    ) -> Result<(), Errno> {
        let Some(rules) = &self.rules else {
            return Ok(());
        };
        let nodes = self.ruled_at(rules, parent)?;
        if rules.ends(&nodes) {
            return Err(libc::EACCES);
        }
        let nodes = rules.step(&nodes, name);
        if rules.ends(&nodes) && !empty_dir {
            return Err(libc::EACCES);
        }
        let brought = moved.filter(|_| !nodes.is_empty());

        brought.map_or(Ok(()), |ino| self.admits_below(rules, ino, &nodes))
    }

    /// The part of `admits` for what lies in `ino` once it is at `nodes`.
    fn admits_below(&self, rules: &Prefixes, ino: Ino, nodes: &[usize]) -> Result<(), Errno> {
        let entries = match self.dir(ino) {
            Err(libc::ENOTDIR) => return Ok(()),
            entries => entries?,
        };
        for (name, child) in entries {
            let nodes = rules.step(nodes, name);
            if nodes.is_empty() {
                continue;
            }
            if !self.inodes.contains_key(child) {
                self.lacking.set(Some(ino));
                return Err(NOT_LISTED);
            }
            if rules.ends(&nodes) {
                match self.dir(*child) {
                    Ok(entries) if entries.is_empty() => {}
                    Err(NOT_LISTED) => return Err(NOT_LISTED),
                    _ => return Err(libc::EACCES),
                }
            } else {
                self.admits_below(rules, *child, &nodes)?;
            }
        }

        Ok(())
    }

    /// Where directory `dir` is in the rules. At one that ends a rule, or below, all are the same.
    fn ruled_at(&self, rules: &Prefixes, dir: Ino) -> Result<Vec<usize>, Errno> {
        if dir == ROOT_INO {
            return Ok(vec![0]);
        }
        if let Some(nodes) = self.ruled.borrow().get(&dir) {
            return Ok(nodes.clone());
        }
        let up = match self.inodes.get(&dir).map(|inode| &inode.body) {
            Some(Body::Dir { parent, .. }) => *parent,
            _ => return Err(libc::ENOTDIR),
        };
        let above = self.ruled_at(rules, up)?;
        let nodes = match above.is_empty() || rules.ends(&above) {
            true => above,
            false => {
                let mut entries = self.dir(up)?.iter();
                let named = entries.find(|(_, child)| **child == dir);
                let (name, _) = named.ok_or(libc::ENOENT)?;
                rules.step(&above, name)
            }
        };
        self.ruled.borrow_mut().insert(dir, nodes.clone());

        Ok(nodes)
    }

    /// Fails when the disk has no room for `bytes` and `inodes` more, as far as this table knows.
    /// What takes no more room always fits.
    fn fits(&self, bytes: i64, inodes: i64) -> Result<(), Errno> {
        let over = |held: u64, more: i64, max: Option<u64>| {
            more > 0 && max.is_some_and(|max| held.saturating_add_signed(more) > max)
        };
        match over(self.room.bytes, bytes, self.room.max_bytes)
            || over(self.room.inodes, inodes, self.room.max_inodes)
        {
            true => Err(libc::EDQUOT),
            false => Ok(()),
        }
    }

    /// Counts a change of this mount. `ahead` says that the server has not heard of it.
    fn grow(&mut self, bytes: i64, inodes: i64, ahead: bool) {
        self.room.bytes = self.room.bytes.saturating_add_signed(bytes);
        self.room.inodes = self.room.inodes.saturating_add_signed(inodes);
        if ahead {
            self.grown.0 += bytes;
            self.grown.1 += inodes;
        }
    }

    /// What the disk holds, as far as this table knows.
    pub fn room(&self) -> Usage {
        self.room
    }

    /// True when the disk has less than `bytes` left.
    pub fn tight(&self, bytes: i64) -> bool {
        self.fits(bytes, 0).is_err()
    }

    /// True when this mount alone changes the names of `ino`: a directory inside one of its
    /// delegations, or a file with one link whose directory is.
    pub fn owns(&self, ino: Ino) -> bool {
        self.owner_of(ino).is_some()
    }

    /// The delegation of this mount that covers `ino`, the nearest one above it.
    pub fn owner_of(&self, ino: Ino) -> Option<Ino> {
        if self.delegations.is_empty() {
            return None;
        }
        let mut at = ino;
        for _ in 0..MAX_PATH_DEPTH {
            if self.delegations.contains(&at) {
                return Some(at);
            }
            let up = match self.inodes.get(&at) {
                Some(Inode {
                    body: Body::Dir { parent, .. },
                    ..
                }) => *parent,
                Some(Inode {
                    attr,
                    body: Body::File(file),
                    ..
                }) if attr.nlink == 1 => file.home,
                _ => return None,
            };
            if up == at {
                return None;
            }
            at = up;
        }

        None
    }

    /// The path of an inode as this mount knows it, for messages. A part it cannot name is
    /// shown as `<inode N>`.
    /// Moves the atime of `ino` to now after a read, as relatime does: when it is not after the
    /// mtime or ctime, or older than a day. The next `take` ships it, so reads never commit.
    pub fn note_read(&mut self, ino: Ino) {
        let Some(inode) = self.inodes.get_mut(&ino) else {
            return;
        };
        let attr = &mut inode.attr;
        let now = now_ns();
        if attr.atime_ns > attr.mtime_ns
            && attr.atime_ns > attr.ctime_ns
            && now - attr.atime_ns < RELATIME_NS
        {
            return;
        }
        attr.atime_ns = now;
        self.accessed.insert(ino);
    }

    pub fn path(&self, ino: Ino) -> String {
        let mut parts = Vec::new();
        let mut at = ino;
        while at != ROOT_INO && parts.len() < MAX_PATH_DEPTH {
            let up = match self.inodes.get(&at).map(|inode| &inode.body) {
                Some(Body::Dir { parent, .. }) => *parent,
                Some(Body::File(file)) => file.home,
                _ => 0,
            };
            let name = self.dir(up).ok().and_then(|entries| {
                let named = entries.iter().find(|(_, child)| **child == at);
                named.map(|(name, _)| String::from_utf8_lossy(name).into_owned())
            });
            // A file with more names than one may have lost the one in its home.
            let elsewhere = || self.names_of(at).into_iter().next();
            let named = name.map(|name| (up, name)).or_else(|| {
                let (dir, name) = elsewhere()?;

                Some((dir, String::from_utf8_lossy(&name).into_owned()))
            });
            let Some((up, name)) = named else {
                parts.push(format!("<inode {at}>"));
                break;
            };
            parts.push(name);
            at = up;
        }
        parts.reverse();

        format!("/{}", parts.join("/"))
    }

    /// `NO_NUMBERS` when no inode number is left for what is made ahead.
    pub fn numbered(&self) -> Result<(), Errno> {
        match self.numbers_left() {
            0 => Err(NO_NUMBERS),
            _ => Ok(()),
        }
    }

    /// How many inode numbers are left for what is made ahead.
    pub fn numbers_left(&self) -> u64 {
        self.pool.1 - self.pool.0
    }

    /// Where the cache holds `offset..offset + size` of a file, to read without holding the
    /// table: the caller reads it, then checks `data_epoch` did not move meanwhile. `None` when
    /// part of the range has to come from the server first.
    pub fn locate_local(
        &mut self,
        ino: Ino,
        offset: u64,
        size: u32,
    ) -> Result<Option<Located>, Errno> {
        let inode = self.live(ino)?;
        let Body::File(file) = &inode.body else {
            return Err(libc::EISDIR);
        };
        let end = (offset + size as u64).min(inode.attr.size);
        if offset >= end {
            return Ok(Some(Located::Zeros(0)));
        }
        if !file.present.contains(offset, end) {
            return Ok(None);
        }
        let (slab_at, has_cache_file) = (file.slab_at, file.has_cache_file);
        self.tick += 1;
        self.file(ino)?.used = self.tick;
        let len = (end - offset) as usize;
        let located = match (slab_at, has_cache_file) {
            (Some(at), _) => {
                let slab = self.slab.clone().ok_or(libc::EIO)?;
                Located::At(slab, at + offset, len)
            }
            (None, true) => {
                self.cache_file(ino)?;
                if !self.file(ino)?.present.contains(offset, end) {
                    return Ok(None);
                }
                let cache_file = self.open_files.get(&ino).cloned().ok_or(libc::EIO)?;
                Located::At(cache_file, offset, len)
            }
            (None, false) => Located::Zeros(len),
        };

        Ok(Some(located))
    }

    /// Reads from the cache. `None` when part of the range has to come from the server first.
    pub fn read_local(
        &mut self,
        ino: Ino,
        offset: u64,
        size: u32,
    ) -> Result<Option<Vec<u8>>, Errno> {
        self.locate_local(ino, offset, size)?
            .map(|located| located.read())
            .transpose()
    }

    pub fn readlink(&self, ino: Ino) -> Result<Vec<u8>, Errno> {
        match &self.live(ino)?.body {
            Body::Symlink(target) => Ok(target.clone()),
            _ => Err(libc::EINVAL),
        }
    }

    /// Takes in what a reload brought after a restore this mount had not seen: every inode of
    /// `loaded` that still exists. `restored_ns` is the ctime the restore gave every inode it
    /// changed. A file or symlink that the restore changed or removed, or brought back under a
    /// number this mount knew as removed, is replaced: what was kept back for it is dropped,
    /// the kernel drops the bytes it cached, and it gets a new generation for it and keeps
    /// getting ESTALE for its old inode until a lookup. Unlike a removal, a restore does not
    /// keep the old file readable. Directories keep who they are. Returns what the kernel must
    /// forget and the replaced inodes.
    pub fn restore(&mut self, nodes: Vec<Node>, restored_ns: i64) -> (Vec<Stale>, HashSet<Ino>) {
        let after: HashMap<Ino, i64> = nodes
            .iter()
            .map(|node| (node.attr.ino, node.attr.ctime_ns))
            .collect();
        let replaced: HashSet<Ino> = self
            .inodes
            .iter()
            .filter(|(ino, inode)| {
                let kept = match (inode.attr.nlink, after.get(ino)) {
                    (0, now) => now.is_none(),
                    (_, Some(ctime_ns)) => *ctime_ns < restored_ns,
                    (_, None) => false,
                };
                inode.attr.kind != Kind::Dir && !kept
            })
            .map(|(ino, _)| *ino)
            .collect();
        let mut stale = Vec::new();
        let unsaved = self.unsaved(|ino| after.contains_key(&ino));
        for ino in &replaced {
            let names = self.names_of(*ino);
            stale.extend(names.into_iter().map(|(dir, name)| Stale::Entry(dir, name)));
            stale.push(Stale::Data(*ino));
            self.lose(*ino, &mut stale);
        }
        stale.extend(self.resync(nodes));
        self.tell_unsaved(unsaved);
        for ino in &replaced {
            if let Some(inode) = self.inodes.get_mut(ino).filter(|inode| inode.lookups > 0) {
                inode.stale = true;
            }
        }

        (stale, replaced)
    }

    /// Takes in what a reload brought, for a mount that fell too far behind to be told what
    /// changed: every inode of `loaded` that still exists, as the server has it now. File data
    /// and file times that are not shipped yet stay. What is unsent of a file that the server does not
    /// have is told as lost: nobody can say who removed it. Returns what the kernel must forget.
    pub fn resync(&mut self, nodes: Vec<Node>) -> Vec<Stale> {
        let mut stale = Vec::new();
        let mut dirs = Vec::new();
        let listed: HashSet<Ino> = nodes.iter().map(|node| node.attr.ino).collect();
        let unsaved = self.unsaved(|ino| listed.contains(&ino));
        for node in nodes {
            let ino = node.attr.ino;
            if node.attr.kind == Kind::Dir {
                dirs.push(ino);
            }
            let unchanged = self.inodes.get(&ino).is_none_or(|inode| {
                inode.attr.size == node.attr.size
                    && inode.attr.mtime_ns == node.attr.mtime_ns
                    && inode.attr.ctime_ns == node.attr.ctime_ns
            });
            let data = match unchanged || node.attr.kind != Kind::File {
                true => Overwrite::Nothing,
                false => Overwrite::All,
            };
            self.adopt_node(node, data, &mut stale);
        }
        let gone: Vec<Ino> = self
            .inodes
            .iter()
            .filter(|(ino, inode)| !listed.contains(ino) && inode.attr.nlink > 0)
            .map(|(ino, _)| *ino)
            .collect();
        for ino in gone {
            self.lose(ino, &mut stale);
        }
        self.tell_unsaved(unsaved);
        for dir in dirs {
            self.adopt_children(dir);
        }
        self.data_epoch += 1;

        stale
    }

    /// The files with unsent bytes that the server does not have (`there`), with their paths.
    fn unsaved(&self, there: impl Fn(Ino) -> bool) -> Vec<(Ino, String)> {
        let unsent = |ino: &&Ino| match self.inodes.get(ino).map(|inode| &inode.body) {
            Some(Body::File(file)) => file.dirty.total() > 0 && !there(**ino),
            _ => false,
        };
        let unsaved = self.dirty.iter().filter(unsent);

        unsaved.map(|ino| (*ino, self.path(*ino))).collect()
    }

    /// Has the files `unsaved` found told as lost, once the table let go of them.
    fn tell_unsaved(&mut self, unsaved: Vec<(Ino, String)>) {
        for (ino, path) in unsaved {
            self.refused.insert(ino, (path, libc::ENOENT));
            if self.inodes.contains_key(&ino) {
                self.note_refused(ino, libc::ENOENT, Left::Gone);
            }
        }
    }

    /// Moves an entry, replacing what is at the destination unless `no_replace` is set. With
    /// `ahead` the table checks it and keeps it back.
    pub fn rename(
        &mut self,
        parent: Ino,
        name: &[u8],
        new_parent: Ino,
        new_name: &[u8],
        no_replace: bool,
        ahead: bool,
    ) -> Result<(), Errno> {
        check_name(new_name)?;
        let ino = *self.dir(parent)?.get(name).ok_or(libc::ENOENT)?;
        let is_dir = self.inodes.get(&ino).ok_or(libc::ENOENT)?.attr.kind == Kind::Dir;
        if ahead {
            self.admits(new_parent, new_name, Some(ino), false)?;
            self.may_replace((parent, name), (new_parent, new_name), false)?;
            self.may_remove(new_parent, new_name)?;
        }
        let mut was = Was {
            first: ino,
            second: self.leads(new_parent, new_name),
            heir: self.heir(new_parent, new_name),
        };
        if let Some(&replaced) = self.dir(new_parent)?.get(new_name) {
            if no_replace {
                return Err(libc::EEXIST);
            }
            if replaced == ino {
                return Ok(());
            }
            match self.inodes.get(&replaced).map(|inode| &inode.body) {
                Some(Body::Dir { .. }) if !is_dir && ahead => return Err(libc::EISDIR),
                Some(Body::Dir { .. }) if ahead && !self.dir(replaced)?.is_empty() => {
                    return Err(libc::ENOTEMPTY);
                }
                Some(Body::Dir { .. }) => self.touch_dir(new_parent, -1, ahead),
                Some(_) if is_dir && ahead => return Err(libc::ENOTDIR),
                _ => {}
            }
            if self.drop_link(replaced, ahead) {
                self.cancelled.insert(replaced, ino);
                was.second = 0;
                was.heir = 0;
            }
        }
        if ahead {
            self.seal();
        }
        self.dir_mut(parent)?.remove(name);
        self.dir_mut(new_parent)?.insert(new_name.to_vec(), ino);
        self.made(new_parent, new_name);
        self.touch_dir(parent, if is_dir { -1 } else { 0 }, ahead);
        self.touch_dir(new_parent, if is_dir { 1 } else { 0 }, ahead);
        self.moved(ino, new_parent, (parent, name));
        self.ruled.borrow_mut().clear();
        if ahead {
            let op = Op::Rename {
                parent: parent,
                name: name.to_vec(),
                new_parent: new_parent,
                new_name: new_name.to_vec(),
            };
            self.pending.push(Some(Item::Meta(op, was)));
        }

        Ok(())
    }

    /// Swaps the inodes two existing entries name. With `ahead` the change is kept back.
    pub fn swap(
        &mut self,
        parent: Ino,
        name: &[u8],
        new_parent: Ino,
        new_name: &[u8],
        ahead: bool,
    ) -> Result<(), Errno> {
        let first = *self.dir(parent)?.get(name).ok_or(libc::ENOENT)?;
        let second = *self.dir(new_parent)?.get(new_name).ok_or(libc::ENOENT)?;
        if first == second {
            return Ok(());
        }
        if ahead {
            self.admits(parent, name, Some(second), false)?;
            self.admits(new_parent, new_name, Some(first), false)?;
            self.may_replace((parent, name), (new_parent, new_name), true)?;
            self.seal();
        }
        self.ruled.borrow_mut().clear();
        let is_dir = |table: &Table, ino: Ino| {
            table
                .inodes
                .get(&ino)
                .is_some_and(|inode| inode.attr.kind == Kind::Dir)
        };
        let shift = i32::from(is_dir(self, first)) - i32::from(is_dir(self, second));
        self.dir_mut(parent)?.insert(name.to_vec(), second);
        self.dir_mut(new_parent)?.insert(new_name.to_vec(), first);
        self.touch_dir(parent, -shift, ahead);
        self.touch_dir(new_parent, shift, ahead);
        self.moved(first, new_parent, (parent, name));
        self.moved(second, parent, (new_parent, new_name));
        if ahead {
            let op = Op::Exchange {
                parent: parent,
                name: name.to_vec(),
                new_parent: new_parent,
                new_name: new_name.to_vec(),
            };
            let was = Was {
                first: first,
                second: second,
                heir: 0,
            };
            self.pending.push(Some(Item::Meta(op, was)));
        }

        Ok(())
    }

    /// Applies chmod, chown, truncate and utimens. `settled` says the server has the change
    /// already, so it is not shipped again.
    pub fn set_attr(&mut self, ino: Ino, change: &Change, settled: bool) -> Result<Attr, Errno> {
        self.live(ino)?;
        if let Some(size) = change.size {
            self.resize(ino, size, !settled)?;
        }
        let inode = self.inodes.get_mut(&ino).ok_or(libc::ENOENT)?;
        let now = now_ns();
        if !settled
            && (change.size.is_some() || change.mtime_ns.is_some() || change.atime_ns.is_some())
        {
            inode.keep_times();
        }
        if let Some(mode) = change.mode {
            inode.attr.mode = mode & 0o7777;
        }
        inode.attr.uid = change.uid.unwrap_or(inode.attr.uid);
        inode.attr.gid = change.gid.unwrap_or(inode.attr.gid);
        if change.size.is_some() {
            inode.attr.mtime_ns = now;
        }
        inode.attr.atime_ns = change.atime_ns.unwrap_or(inode.attr.atime_ns);
        inode.attr.mtime_ns = change.mtime_ns.unwrap_or(inode.attr.mtime_ns);
        inode.attr.ctime_ns = change.ctime_ns.unwrap_or(now);
        if !settled {
            match inode.attr.kind {
                Kind::Dir => self.touched.insert(ino),
                _ => self.dirty.insert(ino),
            };
        }

        Ok(inode.attr.clone())
    }

    /// Switches between working ahead of the server (the whole lease) and shared mode.
    pub fn set_shared(&mut self, shared: bool) {
        self.shared = shared;
    }

    /// Gives up the delegations on `dirs`: from now on a change inside goes to the server.
    pub fn undelegate(&mut self, dirs: &[Ino]) {
        for dir in dirs {
            self.delegations.remove(dir);
        }
    }

    /// Hands over everything that changed since the last call, in an order the server can
    /// apply, and how many data bytes that is. In shared mode that is file data and file times
    /// only: everything else of an inode is the server's to say. In the order it happened, but for
    /// access times and the times of directories, which come last.
    pub fn take(&mut self) -> (Vec<Item>, u64) {
        let dirty = std::mem::take(&mut self.dirty);
        let mut items: Vec<Item> = std::mem::take(&mut self.pending)
            .into_iter()
            .flatten()
            .collect();
        let cancelled = std::mem::take(&mut self.cancelled);
        for item in &mut items {
            if let Item::Meta(_, was) = item {
                while let Some(heir) = cancelled.get(&was.heir) {
                    was.heir = *heir;
                }
            }
        }
        for ino in &dirty {
            self.take_changed(*ino, &mut items);
        }
        self.sealed.clear();
        for ino in self.fresh.drain(..) {
            if let Some(inode) = self.inodes.get_mut(&ino) {
                inode.created_at = None;
            }
        }
        for ino in std::mem::take(&mut self.accessed) {
            let read = self.inodes.get(&ino).filter(|inode| inode.attr.nlink > 0);
            let changed = dirty.contains(&ino) || self.touched.contains(&ino);
            if let Some(inode) = read.filter(|_| !changed) {
                let op = Op::Accessed {
                    ino: ino,
                    atime_ns: inode.attr.atime_ns,
                };
                items.push(Item::Meta(op, Was::default()));
            }
        }
        for ino in std::mem::take(&mut self.touched) {
            self.take_changed(ino, &mut items);
        }
        self.grown = (0, 0);

        (items, std::mem::take(&mut self.unshipped_bytes))
    }

    /// Puts every file changed so far in line, before a change of a name goes there. So whatever the
    /// server has taken of the line, it stands where this mount stood at some moment: no name is gone
    /// or leads elsewhere without the bytes that were written before.
    fn seal(&mut self) {
        for ino in std::mem::take(&mut self.dirty) {
            let mut items = Vec::new();
            self.take_changed(ino, &mut items);
            for item in items {
                self.note_sealed(ino, self.pending.len());
                self.pending.push(Some(item));
            }
        }
    }

    /// Notes that change `index` of `pending` goes when `ino`, made since the last `take`, does.
    fn note_sealed(&mut self, ino: Ino, index: usize) {
        let made = self
            .inodes
            .get(&ino)
            .is_some_and(|inode| inode.created_at.is_some());
        if made {
            self.sealed.entry(ino).or_default().push(index);
        }
    }

    /// Hands over the data and attributes of one inode.
    fn take_changed(&mut self, ino: Ino, items: &mut Vec<Item>) {
        if self.dropped.get(&ino).is_some_and(Dropped::is_gone) {
            return;
        }
        let whole = !self.shared;
        let Some(inode) = self
            .inodes
            .get_mut(&ino)
            .filter(|inode| inode.attr.nlink > 0)
        else {
            return;
        };
        let mut size = None;
        if let Body::File(file) = &mut inode.body {
            size = Some(inode.attr.size);
            if let Some(cut) = file.truncated_to.take() {
                items.push(Item::Meta(set_size(ino, cut), Was::default()));
            }
            let appends = std::mem::take(&mut file.appends);
            for (start, end) in &appends {
                file.dirty.remove(*start, *end);
            }
            // An append lands at the end of the file: what was written before it in the file goes first.
            let from = appends.first().map_or(u64::MAX, |(start, _)| *start);
            let written = file.dirty.take().into_iter();
            let (before, after): (Vec<_>, Vec<_>) = written.partition(|(start, _)| *start < from);
            let line = before.into_iter().map(|range| (range, false));
            let line = line.chain(appends.into_iter().map(|range| (range, true)));
            for ((start, end), append) in line.chain(after.into_iter().map(|range| (range, false)))
            {
                self.last_item += 1;
                file.sending.push((self.last_item, start, end));
                items.push(Item::Data {
                    id: self.last_item,
                    ino: ino,
                    slab: file.slab_at.filter(|_| !append),
                    start: start,
                    end: end,
                    append: append,
                });
            }
        }
        let op = Op::SetAttr {
            ino: ino,
            mode: whole.then_some(inode.attr.mode),
            uid: whole.then_some(inode.attr.uid),
            gid: whole.then_some(inode.attr.gid),
            size: size.filter(|_| whole),
            atime_ns: Some(inode.attr.atime_ns),
            mtime_ns: Some(inode.attr.mtime_ns),
        };
        items.push(Item::Meta(op, Was::default()));
    }

    /// The server has the bytes of item `id` of file `ino` up to `end`, or the item was dropped:
    /// from now on the server says what they are.
    pub fn sent(&mut self, ino: Ino, id: u64, end: u64) {
        let Ok(file) = self.file(ino) else {
            return;
        };
        file.sending.retain_mut(|item| {
            let kept = item.0 != id || item.2 > end;
            if item.0 == id {
                item.1 = item.1.max(end);
            }

            kept
        });
        let kept = !file.sending.is_empty();
        if self
            .inodes
            .get(&ino)
            .is_some_and(|inode| !kept && inode.attr.nlink == 0 && inode.lookups == 0)
        {
            self.remove(ino);
        }
    }

    /// The server has `mtime_ns` as the time of `ino`, from this mount.
    pub fn sent_time(&mut self, ino: Ino, mtime_ns: i64) {
        if let Some(inode) = self.inodes.get_mut(&ino)
            && inode.told_mtime.is_some()
        {
            inode.told_mtime = Some(mtime_ns).filter(|told| *told != inode.attr.mtime_ns);
        }
    }

    /// Lists a directory with the entries the server sent: name and node of each, as one seq
    /// saw them. A child the table holds already stays as it is; a number it last knew as a
    /// removed inode, or as one of another kind, is taken over as `adopt` does. Returns what
    /// the kernel must forget about such numbers.
    pub fn take_listing(
        &mut self,
        dir: Ino,
        listing: Vec<(Vec<u8>, Node)>,
    ) -> Result<Vec<Stale>, Errno> {
        if self.is_listed(dir)? {
            return Ok(Vec::new());
        }
        let mut stale = Vec::new();
        let mut entries = BTreeMap::new();
        let mut fresh = Vec::new();
        for (name, node) in listing {
            let ino = node.attr.ino;
            entries.insert(name, ino);
            let outdated = self
                .inodes
                .get(&ino)
                .is_some_and(|inode| inode.attr.nlink == 0 || inode.attr.kind != node.attr.kind);
            if outdated {
                self.adopt_node(node, Overwrite::Nothing, &mut stale);
            } else if !self.inodes.contains_key(&ino) {
                fresh.push((dir, node));
            }
        }
        self.take_named(fresh);
        if let Some(old) = self.outdated.remove(&dir) {
            let moved = old
                .iter()
                .filter(|(name, child)| entries.get(*name) != Some(child));
            let added = entries.keys().filter(|name| !old.contains_key(*name));
            // Files the kernel holds that changed while nobody could say what names them.
            let held = |ino: &Ino| self.inodes.get(ino).filter(|inode| inode.lookups > 0);
            let untold = entries.iter().filter(|(_, child)| {
                held(child).is_some_and(|inode| inode.told_generation.0 != inode.generation)
            });
            let names = moved.chain(untold).map(|(name, _)| name).chain(added);
            stale.extend(names.map(|name| Stale::Entry(dir, name.clone())));
        }
        if let Some(Body::Dir {
            entries: known,
            listed,
            ..
        }) = self.inodes.get_mut(&dir).map(|inode| &mut inode.body)
        {
            *known = entries;
            *listed = true;
        }
        self.adopt_children(dir);

        Ok(stale)
    }

    /// The directories that came without their entries since they were listed: listed again
    /// at once, so the kernel hears of every name that changed in them.
    pub fn outdated(&self) -> Vec<Ino> {
        self.outdated.keys().copied().collect()
    }

    /// Fills in nodes the table lacks, each with the directory that names it. A directory
    /// comes in unlisted. What the table holds already stays as it is.
    pub fn take_named(&mut self, named: Vec<(Ino, Node)>) {
        for (dir, mut node) in named {
            let ino = node.attr.ino;
            if self.inodes.contains_key(&ino) {
                continue;
            }
            node.entries = None;
            self.inodes.extend(build_inodes(vec![node]));
            match self.inodes.get_mut(&ino).map(|inode| &mut inode.body) {
                Some(Body::Dir { parent, .. }) => *parent = dir,
                Some(Body::File(file)) => file.home = dir,
                _ => {}
            }
        }
    }

    /// Removes a name. `dir` tells `rmdir` from `unlink`. With `ahead` the table checks it and
    /// keeps it back.
    pub fn unlink(
        &mut self,
        parent: Ino,
        name: &[u8],
        dir: bool,
        ahead: bool,
    ) -> Result<(), Errno> {
        let ino = *self.dir(parent)?.get(name).ok_or(libc::ENOENT)?;
        match &self.inodes.get(&ino).ok_or(libc::ENOENT)?.body {
            _ if !ahead => {}
            Body::Dir { .. } if dir && !self.dir(ino)?.is_empty() => return Err(libc::ENOTEMPTY),
            Body::Dir { .. } if !dir => return Err(libc::EISDIR),
            Body::File(_) | Body::Symlink(_) | Body::Special if dir => return Err(libc::ENOTDIR),
            _ => {}
        }
        if ahead {
            self.may_remove(parent, name)?;
        }
        let heir = self.heir(parent, name);
        self.dir_mut(parent)?.remove(name);
        self.touch_dir(parent, if dir { -1 } else { 0 }, ahead);
        if self.drop_link(ino, ahead) {
            self.cancelled.insert(ino, heir);
        } else if ahead {
            self.seal();
            let op = Op::Unlink {
                parent: parent,
                name: name.to_vec(),
            };
            let was = Was {
                first: ino,
                second: 0,
                heir: heir,
            };
            self.pending.push(Some(Item::Meta(op, was)));
        }

        Ok(())
    }

    /// Call when the kernel granted the writeback cache: writes then leave file times alone.
    pub fn trust_kernel_times(&mut self) {
        self.kernel_keeps_times = true;
    }

    /// True when data or times of `ino` wait for the next `take`.
    pub fn unshipped(&self, ino: Ino) -> bool {
        self.dirty.contains(&ino)
    }

    /// True when the next `take` hands over more than access times.
    pub fn has_unshipped(&self) -> bool {
        let changes = [&self.dirty, &self.touched];

        !self.pending.is_empty()
            || !self.refused.is_empty()
            || changes.iter().any(|changes| !changes.is_empty())
    }

    pub fn unshipped_bytes(&self) -> u64 {
        self.unshipped_bytes
    }

    /// Writes into the cache and remembers the range as not shipped.
    /// Writes `data` at the end of the file and keeps it back as an append: the server puts it
    /// at the end of the file as it has it then, so appends of several mounts never overwrite
    /// each other. Until then this mount reads it where it wrote it.
    pub fn append(&mut self, ino: Ino, data: &[u8]) -> Result<(), Errno> {
        let start = self.live(ino)?.attr.size;
        self.leave_slab(ino)?;
        self.cache_file(ino)?;
        self.write(ino, start, data)?;
        let end = start + data.len() as u64;
        let appends = &mut self.file(ino)?.appends;
        match appends.last_mut() {
            Some(last) if last.1 == start && last.1 - last.0 < APPEND_BYTES => last.1 = end,
            _ => appends.push((start, end)),
        }

        Ok(())
    }

    /// After appends to `ino` from `from` on reached the server, perhaps further on than this
    /// mount wrote them: the cached bytes from there on go, the size becomes the server's,
    /// and the kernel drops its copy. Bytes not shipped yet stay.
    pub fn appended(&mut self, ino: Ino, from: u64, server_size: u64) -> Vec<Stale> {
        let Some(inode) = self.inodes.get_mut(&ino) else {
            return Vec::new();
        };
        let Body::File(file) = &mut inode.body else {
            return Vec::new();
        };
        let unsent = file.unsent();
        for (start, end) in unsent.gaps(from, u64::MAX) {
            file.present.remove(start, end);
        }
        inode.attr.size = server_size.max(unsent.end());
        file.present.truncate(inode.attr.size);
        self.data_epoch += 1;

        vec![Stale::Data(ino)]
    }

    /// Notes that file `ino` was written now, for a write that went past the kernel's cache.
    pub fn touch(&mut self, ino: Ino) {
        if let Some(inode) = self.inodes.get_mut(&ino) {
            inode.keep_times();
            inode.attr.mtime_ns = now_ns();
            inode.attr.ctime_ns = inode.attr.mtime_ns;
            inode.past_kernel = true;
        }
    }

    pub fn write(&mut self, ino: Ino, offset: u64, data: &[u8]) -> Result<(), Errno> {
        let end = offset + data.len() as u64;
        let Attr { size, nlink, .. } = self.live(ino)?.attr;
        self.takes_writes(ino)?;
        let more = match nlink {
            0 => 0,
            _ => end.saturating_sub(size) as i64,
        };
        self.fits(more, 0)?;
        let file = self.file(ino)?;
        let untouched = size == 0 && offset == 0 && !file.has_cache_file && file.slab_at.is_none();
        if untouched && data.len() <= SLAB_MAX_BYTES && self.slab_end < SLAB_LIMIT_BYTES {
            let at = self.slab_end;
            self.slab_file()?.write_all_at(data, at).map_err(errno)?;
            self.slab_end += data.len() as u64;
            self.file(ino)?.slab_at = Some(at);
        } else {
            self.leave_slab(ino)?;
            if offset > size {
                self.zero_from(ino, size)?;
            }
            self.write_cached(ino, offset, data)?;
        }
        let inode = self.inodes.get_mut(&ino).ok_or(libc::ENOENT)?;
        let size = inode.attr.size;
        let now = now_ns();
        inode.attr.size = size.max(end);
        // It takes ours with a generation that it was not told yet.
        if !self.kernel_keeps_times || inode.told_generation.0 != inode.generation {
            inode.keep_times();
            inode.attr.mtime_ns = now;
            inode.attr.ctime_ns = now;
        }
        self.grow(more, 0, true);
        let file = self.file(ino)?;
        let added = file.present.insert(size.min(offset), end);
        self.cached += added;
        let file = self.file(ino)?;
        if nlink > 0 {
            let added = file.dirty.insert(offset, end);
            self.unshipped_bytes += added;
            self.dirty.insert(ino);
        }

        Ok(())
    }

    /// Refuses what would write to a file the server has not, or one that misses bytes until the table
    /// shows it as the server has it.
    fn takes_writes(&self, ino: Ino) -> Result<(), Errno> {
        let dropped = self.dropped.get(&ino);
        match dropped.filter(|dropped| [Left::Gone, Left::Short].contains(&dropped.left)) {
            Some(dropped) => Err(dropped.errno),
            None => Ok(()),
        }
    }

    /// Writes into the file's own cache file. When that is full nothing written before is touched:
    /// what needs new room goes first, and over bytes the server does not have only then.
    fn write_cached(&mut self, ino: Ino, offset: u64, data: &[u8]) -> Result<(), Errno> {
        let end = offset + data.len() as u64;
        let file = self.file(ino)?;
        let mut fresh = file.dirty.gaps(offset, end);
        for (_, start, stop) in &file.sending {
            if *start < end && offset < *stop {
                let mut rest = Ranges::default();
                for (from, to) in fresh {
                    rest.insert(from, to);
                }
                rest.remove(*start, *stop);
                fresh = rest.take();
            }
        }
        let mut unsent = Ranges::default();
        unsent.insert(offset, end);
        for (from, to) in &fresh {
            unsent.remove(*from, *to);
        }
        let part = |from: u64, to: u64| &data[(from - offset) as usize..(to - offset) as usize];
        let cache = self.cache_file(ino)?;
        let room = fresh
            .iter()
            .try_for_each(|(from, to)| cache.write_all_at(part(*from, *to), *from));
        let over = || {
            unsent
                .spans()
                .iter()
                .try_for_each(|(from, to)| cache.write_all_at(part(*from, *to), *from))
        };
        let written = room.map(|()| over());
        match written {
            Ok(Ok(())) => Ok(()),
            // Bytes answered before may be half gone: the file misses them.
            Ok(Err(error)) => {
                self.refuse_answered(ino, errno(error));
                Err(libc::EIO)
            }
            Err(error) => {
                let file = self.file(ino)?;
                for (from, to) in fresh {
                    file.present.remove(from, to);
                }
                self.data_epoch += 1;

                Err(errno(error))
            }
        }
    }

    /// Has the cache read as zeros from `size` on, where the file ends and is about to grow: bytes that
    /// were refused, or that others cut off, may still lie there.
    fn zero_from(&mut self, ino: Ino, size: u64) -> Result<(), Errno> {
        match self.file(ino)?.has_cache_file {
            true => self.cache_file(ino)?.set_len(size).map_err(errno),
            false => Ok(()),
        }
    }

    /// Points the children of a directory that was taken in back at it. False when it names
    /// an inode this table does not have.
    fn adopt_children(&mut self, dir: Ino) -> bool {
        let children: Vec<Ino> = match self.dir(dir) {
            Ok(entries) => entries.values().copied().collect(),
            Err(_) => return true,
        };
        let mut complete = true;
        self.ruled.borrow_mut().clear();
        for child in children {
            match self.inodes.get_mut(&child).map(|inode| &mut inode.body) {
                Some(Body::Dir { parent, .. }) => *parent = dir,
                Some(Body::File(file)) => file.home = dir,
                Some(Body::Symlink(_) | Body::Special) => {}
                None => complete = false,
            }
        }

        complete
    }

    /// Makes one inode what the server says it is. `data` names the cached bytes of a file
    /// that are no longer true, and the kernel drops its copy of the file whenever there are
    /// any, even when size and times came out the same. A new generation, which makes the
    /// kernel fail the handles it holds, comes only with a new size or time. Bytes written
    /// here and not shipped yet stay: they will go to the server later and win. A number that
    /// this mount last knew as a removed inode, or as one of another kind, now belongs to a new
    /// inode: a mount that lost its lease had given it to something the server never heard of.
    /// The kernel is told a new generation for it. A listed directory that comes without its
    /// entries, too many for one answer or never listed on this server, is unlisted until it
    /// is listed again (`outdated`).
    fn adopt_node(&mut self, node: Node, data: Overwrite, stale: &mut Vec<Stale>) {
        let ino = node.attr.ino;
        let outdated = self
            .inodes
            .get(&ino)
            .filter(|inode| {
                // The server never had the file of a refused create: this one is another mount's.
                let gone = self.dropped.get(&ino).is_some_and(Dropped::is_gone);
                gone || inode.attr.nlink == 0 || inode.attr.kind != node.attr.kind
            })
            .map(|inode| (inode.generation, inode.lookups));
        if outdated.is_some() {
            self.discard(ino);
            stale.push(Stale::Data(ino));
        }
        if !self.inodes.contains_key(&ino) {
            let (generation, lookups) =
                outdated.map_or((0, 0), |(old, lookups)| (old + 1, lookups));
            self.inodes.extend(build_inodes(vec![node]));
            let handles = self.handles;
            if let Some(inode) = self.inodes.get_mut(&ino).filter(|_| lookups > 0) {
                inode.generation = generation;
                inode.lookups = lookups;
                // What the kernel holds is another file: nothing of it reaches this one.
                inode.stale = true;
                inode.from = handles;
            }
            return;
        }
        if data != Overwrite::Nothing {
            let _ = self.leave_slab(ino);
            self.data_epoch += 1;
        }
        let names = self.names_of(ino);
        let bumps = self.kernel_keeps_times;
        let owned = self.owns(ino);
        let Some(inode) = self.inodes.get_mut(&ino) else {
            return;
        };
        inode.xattrs = None;
        let mut attr = node.attr;
        // A time the server did not hear of yet stands, unless someone changed the file after it.
        let news = inode.told_mtime != Some(attr.mtime_ns);
        if inode.told_mtime.is_some() && (!news || inode.attr.mtime_ns > attr.mtime_ns) {
            inode.told_mtime = Some(attr.mtime_ns);
            attr.mtime_ns = inode.attr.mtime_ns;
            attr.atime_ns = inode.attr.atime_ns;
        } else {
            inode.told_mtime = None;
        }
        match (&mut inode.body, node.entries) {
            (Body::Dir { .. }, _) if owned => {
                attr.nlink = inode.attr.nlink;
                stale.push(Stale::Attr(ino));
            }
            (
                Body::Dir {
                    entries,
                    listed: listed @ true,
                    ..
                },
                None,
            ) => {
                self.outdated.insert(ino, std::mem::take(entries));
                *listed = false;
                stale.push(Stale::Attr(ino));
            }
            (
                Body::Dir {
                    entries,
                    listed: true,
                    ..
                },
                Some(listed),
            ) => {
                let listed: BTreeMap<Vec<u8>, Ino> = listed.into_iter().collect();
                let moved = entries
                    .iter()
                    .filter(|(name, child)| listed.get(*name) != Some(child));
                let added = listed
                    .iter()
                    .filter(|(name, _)| !entries.contains_key(*name));
                stale.extend(
                    moved
                        .chain(added)
                        .map(|(name, _)| Stale::Entry(ino, name.clone())),
                );
                *entries = listed;
                if let Some(unmade) = self.unmade.get_mut(&ino) {
                    unmade.retain(|name, _| !entries.contains_key(name));
                }
                stale.push(Stale::Attr(ino));
            }
            (Body::File(file), _) => {
                let overwritten = data != Overwrite::Nothing;
                let unsent = file.unsent();
                match data {
                    Overwrite::Nothing => {}
                    Overwrite::Ranges(ranges) => {
                        for (offset, len) in ranges {
                            for (start, end) in unsent.gaps(offset, offset.saturating_add(len)) {
                                file.present.remove(start, end);
                            }
                        }
                    }
                    Overwrite::All => file.present = unsent.clone(),
                }
                attr.size = attr.size.max(unsent.end());
                file.present.truncate(attr.size);
                let rewritten =
                    attr.size != inode.attr.size || attr.mtime_ns != inode.attr.mtime_ns;
                if overwritten || rewritten {
                    stale.push(Stale::Data(ino));
                } else if attr != inode.attr {
                    stale.push(Stale::Attr(ino));
                }
                if rewritten && bumps {
                    inode.generation += 1;
                    stale.extend(names.into_iter().map(|(dir, name)| Stale::Entry(dir, name)));
                }
            }
            _ => stale.push(Stale::Attr(ino)),
        }
        inode.attr = attr;
    }

    fn cache_file(&mut self, ino: Ino) -> Result<&File, Errno> {
        if !self.open_files.contains_key(&ino) {
            if self.open_files.len() >= MAX_OPEN_CACHE_FILES {
                self.open_files.clear();
            }
            let path = self.cache_path(ino);
            let mut made = !self.file(ino)?.has_cache_file;
            if !made && !path.exists() {
                // Someone cleaned the cache. What the server has is read again.
                if !self.file(ino)?.unsent().spans().is_empty() {
                    return Err(libc::EIO);
                }
                self.forget_file(ino);
                made = true;
            }
            let opened = OpenOptions::new()
                .read(true)
                .write(true)
                .create(made)
                .truncate(false)
                .open(path);
            self.open_files
                .insert(ino, Arc::new(opened.map_err(errno)?));
            self.file(ino)?.has_cache_file = true;
        }

        self.open_files
            .get(&ino)
            .map(|file| &**file)
            .ok_or(libc::EIO)
    }

    /// Lets go of every cached byte of file `ino`, which has none that the server lacks.
    fn forget_file(&mut self, ino: Ino) {
        self.open_files.remove(&ino);
        self.data_epoch += 1;
        let path = self.cache_path(ino);
        if let Ok(file) = self.file(ino) {
            file.present = Ranges::default();
            file.slab_at = None;
            if std::mem::take(&mut file.has_cache_file) {
                let _ = std::fs::remove_file(path);
            }
        }
    }

    /// Where the bytes of a `Data` item are, for the shipper: the slab or the cache file of `ino`. One
    /// that is open is read also when someone cleaned the cache.
    pub fn cached_file(&self, ino: Ino, slab: bool) -> std::io::Result<Arc<File>> {
        let open = match slab {
            true => self.slab.clone(),
            false => self.open_files.get(&ino).cloned(),
        };

        match open {
            Some(file) => Ok(file),
            None if slab => Err(std::io::ErrorKind::NotFound.into()),
            None => File::open(self.cache_path(ino)).map(Arc::new),
        }
    }

    fn cache_path(&self, ino: Ino) -> PathBuf {
        cache_path(&self.cache_dir, ino)
    }

    /// The entries of a listed directory. `NOT_LISTED`, and noted in `lacking`, when the
    /// table does not have them yet.
    fn dir(&self, ino: Ino) -> Result<&BTreeMap<Vec<u8>, Ino>, Errno> {
        match &self.inodes.get(&ino).ok_or(libc::ENOENT)?.body {
            Body::Dir {
                entries,
                listed: true,
                ..
            } => Ok(entries),
            Body::Dir { .. } => {
                self.lacking.set(Some(ino));
                Err(NOT_LISTED)
            }
            _ => Err(libc::ENOTDIR),
        }
    }

    fn dir_mut(&mut self, ino: Ino) -> Result<&mut BTreeMap<Vec<u8>, Ino>, Errno> {
        self.dir(ino)?;
        match &mut self.inodes.get_mut(&ino).ok_or(libc::ENOENT)?.body {
            Body::Dir { entries, .. } => Ok(entries),
            _ => Err(libc::ENOTDIR),
        }
    }

    /// Takes the shipped bytes of file `ino` out of the cache, except those in `keep`, and gives
    /// their space back. Returns how many bytes it took out.
    fn drop_clean(&mut self, ino: Ino, keep: (u64, u64)) -> u64 {
        let Ok(file) = self.file(ino) else {
            return 0;
        };
        let unsent = file.unsent();
        let mut clean = Vec::new();
        for (start, end) in file.present.spans() {
            for (from, to) in unsent.gaps(*start, *end) {
                if from < keep.0 {
                    clean.push((from, to.min(keep.0)));
                }
                if to > keep.1 {
                    clean.push((from.max(keep.1), to));
                }
            }
        }
        let whole = unsent.is_empty() && keep.0 >= keep.1;
        let mut freed = 0;
        for (from, to) in clean.iter().filter(|(from, to)| from < to) {
            file.present.remove(*from, *to);
            freed += to - from;
        }
        if whole {
            file.has_cache_file = false;
            self.open_files.remove(&ino);
            let _ = std::fs::remove_file(self.cache_path(ino));
        } else if let Ok(cache) = self.cache_file(ino) {
            for (from, to) in clean.iter().filter(|(from, to)| from < to) {
                let mode = libc::FALLOC_FL_PUNCH_HOLE | libc::FALLOC_FL_KEEP_SIZE;
                let fd = std::os::fd::AsRawFd::as_raw_fd(cache);
                unsafe { libc::fallocate(fd, mode, *from as i64, (to - from) as i64) };
            }
        }

        freed
    }

    /// Takes one name away from an inode. Returns true when the server never has to hear of the
    /// inode at all, because it was made and removed between two ships. With `ahead` a change
    /// of its link count is kept back.
    fn drop_link(&mut self, ino: Ino, ahead: bool) -> bool {
        let Some(inode) = self.inodes.get_mut(&ino) else {
            return false;
        };
        inode.attr.ctime_ns = now_ns();
        inode.attr.nlink = if inode.attr.kind == Kind::Dir {
            0
        } else {
            inode.attr.nlink - 1
        };
        if inode.attr.nlink > 0 {
            if ahead {
                self.dirty.insert(ino);
            }
            return false;
        }
        let cancelled = inode.created_at.take();
        let lookups = inode.lookups;
        let held = match inode.attr.kind {
            Kind::File => inode.attr.size as i64,
            _ => 0,
        };
        if let Body::File(file) = &mut inode.body {
            self.unshipped_bytes -= file.dirty.total();
            file.dirty.clear();
            file.truncated_to = None;
        }
        self.dirty.remove(&ino);
        self.touched.remove(&ino);
        self.grow(-held, -1, ahead);
        if let Some(index) = cancelled {
            let sealed = self.sealed.remove(&ino).unwrap_or_default();
            for index in sealed.into_iter().chain([index]) {
                if let Some(Item::Data { start, end, .. }) = self.pending[index].take() {
                    self.unshipped_bytes -= end - start;
                }
            }
            if let Ok(file) = self.file(ino) {
                file.sending.clear();
            }
        }
        if lookups == 0 {
            self.remove(ino);
        } else {
            self.unlinked.insert(ino);
        }

        cancelled.is_some()
    }

    fn file(&mut self, ino: Ino) -> Result<&mut FileState, Errno> {
        match &mut self.inodes.get_mut(&ino).ok_or(libc::ENOENT)?.body {
            Body::File(file) => Ok(file),
            Body::Dir { .. } => Err(libc::EISDIR),
            Body::Symlink(_) | Body::Special => Err(libc::EINVAL),
        }
    }

    /// Copies a file out of the slab into its own cache file, before it is changed in place.
    fn leave_slab(&mut self, ino: Ino) -> Result<(), Errno> {
        let Some(at) = self.file(ino)?.slab_at else {
            return Ok(());
        };
        let size = self.inodes.get(&ino).ok_or(libc::ENOENT)?.attr.size;
        let mut data = vec![0u8; size as usize];
        self.slab
            .as_ref()
            .ok_or(libc::EIO)?
            .read_exact_at(&mut data, at)
            .map_err(errno)?;

        // Only a whole copy takes its place: the cache may be full.
        self.cache_file(ino)?
            .write_all_at(&data, 0)
            .map_err(errno)?;
        self.file(ino)?.slab_at = None;

        Ok(())
    }

    /// The inode a kernel request names. ESTALE while the kernel's inode for this number is
    /// one a restore replaced.
    fn live(&self, ino: Ino) -> Result<&Inode, Errno> {
        match self.inodes.get(&ino) {
            Some(inode) if inode.stale => Err(libc::ESTALE),
            Some(inode) => Ok(inode),
            None => Err(libc::ENOENT),
        }
    }

    /// Another client removed this inode. It stays, without a name and with its size, while
    /// the kernel still holds it: the kernel keeps its cached bytes and mappings, and what is
    /// not cached here comes from the server, which keeps removed files that a mount holds.
    fn lose(&mut self, ino: Ino, stale: &mut Vec<Stale>) {
        let Some(inode) = self.inodes.get_mut(&ino) else {
            return;
        };
        inode.attr.nlink = 0;
        let lookups = inode.lookups;
        if let Body::File(file) = &mut inode.body {
            self.unshipped_bytes -= file.dirty.total();
            file.dirty.clear();
            file.truncated_to = None;
        }
        self.dirty.remove(&ino);
        self.touched.remove(&ino);
        stale.push(Stale::Attr(ino));
        if lookups == 0 {
            self.remove(ino);
        } else {
            self.unlinked.insert(ino);
            self.lost.insert(ino, BTreeSet::new());
        }
    }

    /// Every directory entry that names a file: its home directory when it has one link, a
    /// walk over all directories otherwise.
    fn names_of(&self, ino: Ino) -> Vec<(Ino, Vec<u8>)> {
        let (home, links) = match self.inodes.get(&ino) {
            Some(Inode {
                attr,
                body: Body::File(file),
                ..
            }) => (file.home, attr.nlink),
            _ => return Vec::new(),
        };
        let named_in = |dir: Ino, entries: &BTreeMap<Vec<u8>, Ino>| -> Vec<(Ino, Vec<u8>)> {
            let named = entries.iter().filter(|(_, child)| **child == ino);

            named.map(|(name, _)| (dir, name.clone())).collect()
        };
        let at_home = self
            .dir(home)
            .map_or(Vec::new(), |entries| named_in(home, entries));
        if links == 1 && !at_home.is_empty() {
            return at_home;
        }
        let dirs = self
            .inodes
            .iter()
            .filter_map(|(dir, inode)| match &inode.body {
                Body::Dir { entries, .. } => Some(named_in(*dir, entries)),
                _ => None,
            });

        dirs.flatten().collect()
    }

    /// Adds the small uncached files that come after `ino` when the tree is walked in order:
    /// the rest of directory `home`, its subdirectories, then what follows `home` higher up.
    fn plan_neighbours(&self, ino: Ino, home: Ino, plan: &mut Vec<(Ino, u64, u32)>) {
        let mut budget = NEIGHBOUR_BYTES;
        let mut steps = NEIGHBOUR_STEPS;
        let (mut after, mut dir) = (ino, home);
        while let Some(Body::Dir {
            entries, parent, ..
        }) = self.inodes.get(&dir).map(|inode| &inode.body)
        {
            for child in entries
                .values()
                .skip_while(|child| **child != after)
                .skip(1)
            {
                if !self.plan_subtree(*child, plan, &mut budget, &mut steps) {
                    return;
                }
            }
            if dir == ROOT_INO {
                return;
            }
            (after, dir) = (dir, *parent);
        }
    }

    /// Adds the files under `ino` to a read plan. False when the plan is full.
    fn plan_subtree(
        &self,
        ino: Ino,
        plan: &mut Vec<(Ino, u64, u32)>,
        budget: &mut u64,
        steps: &mut usize,
    ) -> bool {
        if *steps == 0 || plan.len() >= NEIGHBOUR_FILES {
            return false;
        }
        *steps -= 1;
        match self.inodes.get(&ino) {
            Some(Inode {
                attr,
                body: Body::File(file),
                ..
            }) => {
                let wanted = attr.size > 0 && attr.size <= (*budget).min(NEIGHBOUR_MAX_BYTES);
                if wanted && file.present.is_empty() {
                    plan.push((ino, 0, attr.size as u32));
                    *budget -= attr.size;
                }
            }
            Some(Inode {
                body: Body::Dir { entries, .. },
                ..
            }) => {
                for child in entries.values() {
                    if !self.plan_subtree(*child, plan, budget, steps) {
                        return false;
                    }
                }
            }
            _ => {}
        }

        true
    }

    /// Forgets an inode without names or kernel references. A file whose bytes are still in line for
    /// the server stays until they are there (`sent`).
    fn remove(&mut self, ino: Ino) {
        if self.file(ino).is_ok_and(|file| !file.sending.is_empty()) {
            return;
        }
        self.discard(ino);
    }

    fn discard(&mut self, ino: Ino) {
        self.open_files.remove(&ino);
        self.outdated.remove(&ino);
        self.unlinked.remove(&ino);
        self.lost.remove(&ino);
        // The server may still have it, under a name whose change was refused.
        if self
            .dropped
            .get(&ino)
            .is_some_and(|dropped| !dropped.lasts())
        {
            self.dropped.remove(&ino);
        }
        if let Some(Inode {
            body: Body::File(file),
            ..
        }) = self.inodes.remove(&ino)
            && file.has_cache_file
        {
            let _ = std::fs::remove_file(self.cache_path(ino));
        }
    }

    /// Sets the size of a file. With `ahead` a cut is kept back to be shipped.
    fn resize(&mut self, ino: Ino, size: u64, ahead: bool) -> Result<(), Errno> {
        let Attr {
            size: old, nlink, ..
        } = self.inodes.get(&ino).ok_or(libc::ENOENT)?.attr;
        let more = match nlink {
            0 => 0,
            _ => size as i64 - old as i64,
        };
        if ahead {
            self.takes_writes(ino)?;
            self.fits(more, 0)?;
        }
        if size == 0 {
            // What is written from here on is a whole file again. Who had it open before is still owed
            // the error.
            if let Some(dropped) = self
                .dropped
                .get_mut(&ino)
                .filter(|dropped| dropped.left == Left::Mended)
            {
                dropped.left = Left::Whole;
                dropped.told = true;
            }
            self.file(ino)?.slab_at = None;
        } else if size != old {
            self.leave_slab(ino)?;
        }
        if size < old {
            if self.file(ino)?.has_cache_file {
                self.cache_file(ino)?.set_len(size).map_err(errno)?;
            }
            let file = self.file(ino)?;
            file.present.truncate(size);
            if ahead {
                file.truncated_to = Some(file.truncated_to.map_or(size, |cut| cut.min(size)));
            }
            file.appends.clear();
            file.sending.retain_mut(|item| {
                item.2 = item.2.min(size);
                item.1 < item.2
            });
            let dropped = file.dirty.truncate(size);
            self.unshipped_bytes -= dropped;
        } else if size > old {
            self.zero_from(ino, old)?;
            self.file(ino)?.present.insert(old, size);
        }
        if let Some(inode) = self.inodes.get_mut(&ino) {
            inode.attr.size = size;
        }
        self.grow(more, 0, ahead);

        Ok(())
    }

    fn slab_file(&mut self) -> Result<&File, Errno> {
        if self.slab.is_none() {
            let path = slab_path(&self.cache_dir);
            let opened = OpenOptions::new()
                .read(true)
                .write(true)
                .create(true)
                .truncate(true)
                .open(path);
            self.slab = Some(Arc::new(opened.map_err(errno)?));
        }

        self.slab.as_deref().ok_or(libc::EIO)
    }

    /// What stands where `ino` stood before it was moved, 0 for nothing. Fails when that was refused.
    fn successor(&self, ino: Ino) -> Result<Ino, Errno> {
        let stood = self.inodes.get(&ino).map(|inode| &inode.stood);
        for (dir, name) in stood.into_iter().flatten().rev() {
            match self.stands(*dir, name)? {
                0 => {}
                made if made == ino => {}
                made => return Ok(made),
            }
        }

        Ok(0)
    }

    /// `successor` of the file `name` in `dir`, or when a directory above it was moved aside, what is at
    /// the same path in the one that stands there now.
    fn stand_in(&self, dir: Ino, name: &[u8]) -> Result<Ino, Errno> {
        let own = self.successor(self.leads(dir, name))?;
        if own != 0 {
            return Ok(own);
        }
        let up = |at: &Ino| match self.inodes.get(at).map(|inode| &inode.body) {
            Some(Body::Dir { parent, .. }) if *at != ROOT_INO => Some(*parent),
            _ => None,
        };
        let above: Vec<Ino> = std::iter::successors(Some(dir), up)
            .take(MAX_PATH_DEPTH)
            .collect();
        for (depth, moved) in above.iter().enumerate() {
            let mut at = self.successor(*moved)?;
            if at == 0 {
                continue;
            }
            for level in (0..depth).rev() {
                let named = self.dir(above[level + 1]).ok().and_then(|entries| {
                    let named = entries.iter().find(|(_, child)| **child == above[level]);

                    named.map(|(name, _)| name)
                });
                at = named.map_or(Ok(0), |name| self.stands(at, name))?;
            }

            return self.stands(at, name);
        }

        Ok(0)
    }

    /// `leads`, which fails when the server refused what was to be there.
    fn stands(&self, dir: Ino, name: &[u8]) -> Result<Ino, Errno> {
        let unmade = self.unmade.get(&dir).and_then(|names| names.get(name));
        match (self.leads(dir, name), unmade) {
            (0, Some(errno)) => Err(*errno),
            (ino, _) => Ok(ino),
        }
    }

    /// Something is made or removed at `name`: what was refused there before does not matter any more.
    fn made(&mut self, dir: Ino, name: &[u8]) {
        if let Some(names) = self.unmade.get_mut(&dir) {
            names.remove(name);
        }
    }

    /// Points an inode that moved into directory `to` at it, and notes the name it had.
    fn moved(&mut self, ino: Ino, to: Ino, (dir, name): (Ino, &[u8])) {
        if let Some(inode) = self.inodes.get_mut(&ino) {
            inode.stand_at(dir, name);
            inode.warned = false;
            inode.attr.ctime_ns = now_ns();
            inode.created_at = None;
            match &mut inode.body {
                Body::Dir { parent, .. } => *parent = to,
                Body::File(file) => file.home = to,
                Body::Symlink(_) | Body::Special => {}
            }
        }
    }

    /// Marks a directory as changed now and moves its link count by `links`. With `ahead` its
    /// new times are kept back to be shipped.
    fn touch_dir(&mut self, ino: Ino, links: i32, ahead: bool) {
        if let Some(inode) = self.inodes.get_mut(&ino) {
            let now = now_ns();
            inode.attr.mtime_ns = now;
            inode.attr.ctime_ns = now;
            inode.attr.nlink = inode.attr.nlink.saturating_add_signed(links);
            if ahead {
                self.touched.insert(ino);
            }
        }
    }
}

impl Inode {
    /// Notes `name` in directory `dir` as the latest place it had before.
    fn stand_at(&mut self, dir: Ino, name: &[u8]) {
        self.stood
            .retain(|before| before.1 != name || before.0 != dir);
        self.stood.push((dir, name.to_vec()));
        let old = self.stood.len().saturating_sub(MAX_STOOD);
        self.stood.drain(..old);
    }
}

/// Where the cached bytes of an inode live.
pub fn cache_path(cache_dir: &std::path::Path, ino: Ino) -> PathBuf {
    cache_dir.join(format!("{:02x}/{ino}", ino % 256))
}

/// Where the bytes of small new files live.
pub fn slab_path(cache_dir: &std::path::Path) -> PathBuf {
    cache_dir.join("slab")
}

pub fn now_ns() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |elapsed| elapsed.as_nanos() as i64)
}

fn build_inodes(nodes: Vec<Node>) -> HashMap<Ino, Inode> {
    let mut inodes = HashMap::with_capacity(nodes.len());
    let mut parents = HashMap::new();
    for node in nodes {
        let ino = node.attr.ino;
        let body = match node.attr.kind {
            Kind::Dir => {
                let listed = node.entries.is_some();
                let entries: BTreeMap<Vec<u8>, Ino> =
                    node.entries.unwrap_or_default().into_iter().collect();
                for child in entries.values() {
                    parents.insert(*child, ino);
                }
                Body::Dir {
                    entries: entries,
                    listed: listed,
                    parent: ROOT_INO,
                }
            }
            Kind::File => Body::File(FileState::default()),
            Kind::Symlink => Body::Symlink(node.target.unwrap_or_default()),
            Kind::Fifo | Kind::Socket | Kind::Whiteout => Body::Special,
        };
        inodes.insert(
            ino,
            Inode {
                attr: node.attr,
                body: body,
                created_at: None,
                from: 0,
                generation: 0,
                lookups: 0,
                opens: 0,
                past_kernel: false,
                stale: false,
                stood: Vec::new(),
                told_generation: (0, 0),
                told_mtime: None,
                warned: false,
                xattrs: None,
            },
        );
    }
    for (ino, inode) in inodes.iter_mut() {
        match (&mut inode.body, parents.get(ino)) {
            (Body::Dir { parent, .. }, Some(up)) => *parent = *up,
            (Body::File(file), Some(up)) => file.home = *up,
            _ => {}
        }
    }

    inodes
}

fn check_name(name: &[u8]) -> Result<(), Errno> {
    if name.len() > MAX_NAME_BYTES {
        return Err(libc::ENAMETOOLONG);
    }

    Ok(())
}

fn errno(error: std::io::Error) -> Errno {
    error.raw_os_error().unwrap_or(libc::EIO)
}

fn set_size(ino: Ino, size: u64) -> Op {
    Op::SetAttr {
        ino: ino,
        mode: None,
        uid: None,
        gid: None,
        size: Some(size),
        atime_ns: None,
        mtime_ns: None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn file() -> NewInode<'static> {
        NewInode {
            gid: 0,
            kind: Kind::File,
            mode: 0o644,
            mtime_ns: now_ns(),
            target: None,
            uid: 0,
        }
    }

    fn root() -> Node {
        Node {
            attr: Attr {
                ino: ROOT_INO,
                kind: Kind::Dir,
                mode: 0o755,
                uid: 0,
                gid: 0,
                size: 0,
                nlink: 2,
                atime_ns: 0,
                mtime_ns: 0,
                ctime_ns: 0,
            },
            entries: Some(Vec::new()),
            target: None,
        }
    }

    fn table(name: &str) -> Table {
        let cache_dir =
            std::env::temp_dir().join(format!("file-system-table-{}-{name}", std::process::id()));

        let mut table = Table::load(vec![root()], cache_dir, false).unwrap();
        table.delegate(&[], Some((2, 1 << 20)));

        table
    }

    /// What the server refused is remembered for the files that may be the last copy, and no longer.
    #[test]
    fn f6_refused_names_do_not_pile_up() {
        let mut table = table("refused-names");
        let ino = table
            .create(ROOT_INO, b"file", &file(), None)
            .unwrap()
            .attr
            .ino;
        for at in 0..100 {
            let name = format!("link-{at}").into_bytes();
            table.link(ino, ROOT_INO, &name, true).unwrap();
            let op = Op::Link {
                parent: ROOT_INO,
                name: name,
                ino: ino,
            };
            table.note_unmade(&op, libc::EDQUOT);
        }
        assert!(table.inodes[&ino].stood.len() <= MAX_STOOD);
        table.mend();
        assert!(table.unmade[&ROOT_INO].len() <= MAX_STOOD);
    }

    fn metas(items: &[Item]) -> Vec<&Op> {
        items
            .iter()
            .filter_map(|item| match item {
                Item::Meta(op, _) => Some(op),
                Item::Data { .. } => None,
            })
            .collect()
    }

    #[test]
    fn adopt_takes_in_what_others_did_and_keeps_unshipped_data() {
        let mut table = table("adopt");
        table.trust_kernel_times();
        let mine = table.create(ROOT_INO, b"mine", &file(), None).unwrap().attr;
        table.write(mine.ino, 0, &[1u8; 100]).unwrap();
        table.take();
        table.sent(mine.ino, 1, 100);
        table.set_shared(true);
        table.write(mine.ino, 40, &[2u8; 20]).unwrap();

        let node = |ino, kind, size, entries: Option<Vec<(&str, Ino)>>| Node {
            attr: Attr {
                ino: ino,
                kind: kind,
                mode: 0o644,
                uid: 0,
                gid: 0,
                size: size,
                nlink: 1,
                atime_ns: 9,
                mtime_ns: 9,
                ctime_ns: 9,
            },
            entries: entries.map(|entries| {
                let named = entries.into_iter();
                named
                    .map(|(name, ino)| (name.as_bytes().to_vec(), ino))
                    .collect()
            }),
            target: None,
        };
        let changed = |node: Node, data| Changed {
            ino: node.attr.ino,
            node: Some(node),
            data: data,
            hidden: false,
        };
        let listed = Some(vec![("mine", mine.ino), ("theirs", 7)]);
        let (stale, missing) = table.adopt(vec![
            changed(node(ROOT_INO, Kind::Dir, 0, listed), Overwrite::Nothing),
            changed(
                node(mine.ino, Kind::File, 50, None),
                Overwrite::Ranges(vec![(0, 50)]),
            ),
            changed(node(7, Kind::File, 5, None), Overwrite::Nothing),
        ]);
        assert!(missing.is_empty());
        assert!(stale.iter().any(
            |entry| matches!(entry, Stale::Entry(ROOT_INO, name) if name.as_slice() == b"theirs")
        ));
        assert!(stale.iter().any(
            |entry| matches!(entry, Stale::Entry(ROOT_INO, name) if name.as_slice() == b"mine")
        ));
        assert!(
            stale
                .iter()
                .any(|entry| matches!(entry, Stale::Data(ino) if *ino == mine.ino))
        );
        let found = table.lookup(ROOT_INO, b"mine").unwrap();
        assert_eq!((found.attr.size, found.generation), (60, 1));
        assert_eq!(table.read_local(mine.ino, 0, 100).unwrap(), None);
        assert_eq!(
            table.read_local(mine.ino, 40, 20).unwrap().unwrap(),
            vec![2u8; 20]
        );
        assert_eq!(
            table.fetch_plan(mine.ino, 0, 100).unwrap()[0],
            (mine.ino, 0, 40)
        );
        assert_eq!(table.path(7), "/theirs");
        let (items, bytes) = table.take();
        assert_eq!(bytes, 20);
        assert!(items.contains(&Item::Meta(
            Op::SetAttr {
                ino: mine.ino,
                mode: None,
                uid: None,
                gid: None,
                size: None,
                atime_ns: Some(9),
                mtime_ns: Some(9),
            },
            Was::default()
        )));

        let gone = Changed {
            ino: mine.ino,
            node: None,
            data: Overwrite::Nothing,
            hidden: false,
        };
        // Nothing of it is on its way any more.
        table.sent(mine.ino, 2, 60);
        let listed = Some(vec![("theirs", 7), ("unknown", 99)]);
        let root = changed(node(ROOT_INO, Kind::Dir, 0, listed), Overwrite::Nothing);
        let (stale, missing) = table.adopt(vec![root, gone]);
        assert_eq!(missing, vec![(ROOT_INO, 99)]);
        assert!(
            !stale
                .iter()
                .any(|entry| matches!(entry, Stale::Data(ino) if *ino == mine.ino)),
            "a removed file keeps what the kernel cached of it"
        );
        assert_eq!(table.lookup(ROOT_INO, b"mine"), Err(libc::ENOENT));
        assert_eq!(table.attr(mine.ino).unwrap().nlink, 0);
        assert_eq!(table.attr(mine.ino).unwrap().size, 60);
        assert_eq!(table.holding(), vec![mine.ino]);
        table.forget(mine.ino, 2);
        assert_eq!(table.attr(mine.ino), Err(libc::ENOENT));
        assert!(table.holding().is_empty());

        let tree = vec![
            node(ROOT_INO, Kind::Dir, 0, Some(vec![("other", 8)])),
            node(8, Kind::File, 3, None),
        ];
        table.resync(tree);
        assert_eq!(table.lookup(ROOT_INO, b"theirs"), Err(libc::ENOENT));
        assert_eq!(table.lookup(ROOT_INO, b"other").unwrap().attr.size, 3);
        std::fs::remove_dir_all(&table.cache_dir).unwrap();
    }

    /// Another mount overwrote the bytes of a file, and the times it ended with are this
    /// mount's own: the kernel must still drop the bytes it holds.
    #[test]
    fn lazy_table_lists_on_demand_and_takes_in_only_what_it_holds() {
        let node = |ino, kind, entries: Option<Vec<(&str, Ino)>>| Node {
            attr: Attr {
                ino: ino,
                kind: kind,
                mode: 0o755,
                uid: 0,
                gid: 0,
                size: 0,
                nlink: if kind == Kind::Dir { 2 } else { 1 },
                atime_ns: 3,
                mtime_ns: 3,
                ctime_ns: 3,
            },
            entries: entries.map(|entries| {
                let named = entries.into_iter();
                named
                    .map(|(name, ino)| (name.as_bytes().to_vec(), ino))
                    .collect()
            }),
            target: None,
        };
        let cache_dir =
            std::env::temp_dir().join(format!("file-system-table-{}-lazy", std::process::id()));
        let mut table =
            Table::load(vec![node(ROOT_INO, Kind::Dir, None)], cache_dir, true).unwrap();
        assert_eq!(table.lookup(ROOT_INO, b"d"), Err(NOT_LISTED));
        assert_eq!(table.lacking(), Some(ROOT_INO));
        let listing = vec![
            (b"d".to_vec(), node(2, Kind::Dir, None)),
            (b"f".to_vec(), node(3, Kind::File, None)),
        ];
        assert!(table.take_listing(ROOT_INO, listing).unwrap().is_empty());
        assert_eq!(table.lookup(ROOT_INO, b"f").unwrap().attr.ino, 3);
        assert_eq!(table.entries(2), Err(NOT_LISTED));
        assert_eq!(table.path(3), "/f");
        assert_eq!(table.inode_count(), 3);

        let changed = |node: Node| Changed {
            ino: node.attr.ino,
            node: Some(node),
            data: Overwrite::Nothing,
            hidden: false,
        };
        let (_, missing) = table.adopt(vec![
            changed(node(2, Kind::Dir, Some(vec![("inner", 5)]))),
            changed(node(5, Kind::File, None)),
            changed(node(
                ROOT_INO,
                Kind::Dir,
                Some(vec![("d", 2), ("f", 3), ("g", 6), ("h", 7)]),
            )),
            changed(node(6, Kind::File, None)),
            changed(node(8, Kind::File, None)),
        ]);
        assert_eq!(
            table.entries(2),
            Err(NOT_LISTED),
            "a pull lists no directory"
        );
        assert_eq!(
            table.attr(5),
            Err(libc::ENOENT),
            "nor takes in what nothing listed names"
        );
        assert_eq!(table.attr(8), Err(libc::ENOENT));
        assert_eq!(table.lookup(ROOT_INO, b"g").unwrap().attr.ino, 6);
        assert_eq!(missing, vec![(ROOT_INO, 7)]);
        assert_eq!(
            table.lookup(ROOT_INO, b"h"),
            Err(NOT_LISTED),
            "a name whose inode is on its way is not missing"
        );
        table.take_named(vec![(ROOT_INO, node(7, Kind::Dir, Some(Vec::new())))]);
        assert_eq!(table.is_listed(7), Ok(false));
        assert_eq!(table.path(7), "/h");
        let mut loaded = table.loaded();
        loaded.sort();
        assert_eq!(
            loaded,
            vec![
                (ROOT_INO, true),
                (2, false),
                (3, false),
                (6, false),
                (7, false)
            ]
        );

        table.adopt(vec![changed(node(ROOT_INO, Kind::Dir, None))]);
        assert_eq!(
            table.lookup(ROOT_INO, b"g"),
            Err(NOT_LISTED),
            "a listed directory that comes without its entries is listed again"
        );
        let listing = vec![(b"g".to_vec(), node(6, Kind::File, None))];
        table.take_listing(ROOT_INO, listing).unwrap();

        // Seed 730480: a file in it changed as well, and the kernel goes by its name to the old one.
        table.trust_kernel_times();
        table.lookup(ROOT_INO, b"g").unwrap();
        let mut longer = node(6, Kind::File, None);
        longer.attr.size += 1;
        table.adopt(vec![
            changed(node(ROOT_INO, Kind::Dir, None)),
            changed(longer),
        ]);
        let listing = vec![(b"g".to_vec(), node(6, Kind::File, None))];
        let stale = table.take_listing(ROOT_INO, listing).unwrap();
        assert!(
            matches!(&stale[..], [Stale::Entry(ROOT_INO, name)] if name == b"g"),
            "the kernel is not told"
        );
        // Nor is it bothered with one that it does not hold.
        table.forget(6, u64::MAX);
        let mut longer = node(6, Kind::File, None);
        longer.attr.size += 2;
        table.adopt(vec![
            changed(node(ROOT_INO, Kind::Dir, None)),
            changed(longer),
        ]);
        let listing = vec![(b"g".to_vec(), node(6, Kind::File, None))];
        assert!(table.take_listing(ROOT_INO, listing).unwrap().is_empty());
        assert_eq!(table.lookup(ROOT_INO, b"g").unwrap().attr.ino, 6);
        assert_eq!(table.lookup(ROOT_INO, b"f"), Err(libc::ENOENT));
    }

    #[test]
    fn bytes_overwritten_elsewhere_are_dropped_even_when_size_and_times_agree() {
        let mut table = table("overwritten");
        table.trust_kernel_times();
        let attr = table.create(ROOT_INO, b"same", &file(), None).unwrap().attr;
        table.write(attr.ino, 0, &[1u8; 64]).unwrap();
        table.take();
        table.sent(attr.ino, 1, 64);
        table.set_shared(true);
        let now = table.attr(attr.ino).unwrap();
        let theirs = Changed {
            ino: attr.ino,
            node: Some(Node {
                attr: now.clone(),
                entries: None,
                target: None,
            }),
            data: Overwrite::Ranges(vec![(0, 64)]),
            hidden: false,
        };

        let (stale, _) = table.adopt(vec![theirs]);
        assert!(
            stale
                .iter()
                .any(|entry| matches!(entry, Stale::Data(ino) if *ino == attr.ino))
        );
        assert_eq!(table.lookup(ROOT_INO, b"same").unwrap().generation, 0);
        assert_eq!(table.read_local(attr.ino, 0, 64).unwrap(), None);
        std::fs::remove_dir_all(&table.cache_dir).unwrap();
    }

    /// Appends kept back in shared mode are plain writes once the file is cut under the whole
    /// lease: appended after the cut, they would land behind it and leave a hole.
    #[test]
    fn a_cut_file_ships_no_append_from_before_the_cut() {
        let mut table = table("cut-append");
        table.set_shared(true);
        let made = table.create(ROOT_INO, b"log", &file(), Some(5));
        let ino = made.unwrap().attr.ino;
        table.append(ino, &[1u8; 200]).unwrap();
        table.set_shared(false);
        let cut = Change {
            size: Some(100),
            ..Change::default()
        };
        table.set_attr(ino, &cut, false).unwrap();
        let (items, _) = table.take();
        let data: Vec<(u64, u64, bool)> = items
            .iter()
            .filter_map(|item| match item {
                Item::Data {
                    start, end, append, ..
                } => Some((*start, *end, *append)),
                Item::Meta(..) => None,
            })
            .collect();
        assert_eq!(data, vec![(0, 100, false)]);
        std::fs::remove_dir_all(&table.cache_dir).unwrap();
    }

    /// The data of a file goes before the rename that puts it over another one, in one hand-over and
    /// across two, so a refusal of the data can stop the rename.
    #[test]
    fn data_goes_before_the_rename_over_another_file() {
        let mut table = table("over");
        let old = table.create(ROOT_INO, b"f", &file(), None).unwrap().attr;
        table.take();
        let new = table.create(ROOT_INO, b"f.new", &file(), None).unwrap();
        let (new, other) = (new.attr.ino, table.create(ROOT_INO, b"o", &file(), None));
        table.write(new, 0, &[1u8; 10]).unwrap();
        table.write(other.unwrap().attr.ino, 0, &[1u8; 10]).unwrap();
        let rename = |table: &mut Table| table.rename(1, b"f.new", 1, b"f", false, true);
        rename(&mut table).unwrap();
        let (items, _) = table.take();
        let data = items
            .iter()
            .position(|item| matches!(item, Item::Data { ino, .. } if *ino == new));
        let over = items.iter().position(
            |item| matches!(item, Item::Meta(Op::Rename { .. }, was) if was.first == new && was.second != 0),
        );
        assert!(data.unwrap() < over.unwrap(), "{items:?}");
        assert!(table.attr(old.ino).unwrap().nlink == 0);
        std::fs::remove_dir_all(&table.cache_dir).unwrap();
    }

    /// The table refuses what does not fit, counts its own changes and what the server says once,
    /// and lets everything pass that takes no more room.
    #[test]
    fn a_full_disk_is_known_ahead() {
        let mut table = table("room");
        let usage = |bytes, inodes| Usage {
            bytes: bytes,
            inodes: inodes,
            max_bytes: Some(100),
            max_inodes: Some(3),
        };
        table.note_usage(usage(40, 1), true);
        let a = table
            .create(ROOT_INO, b"a", &file(), None)
            .unwrap()
            .attr
            .ino;
        table.write(a, 0, &[1u8; 60]).unwrap();
        assert_eq!(table.write(a, 60, &[1u8; 1]), Err(libc::EDQUOT));
        table.write(a, 10, &[2u8; 50]).unwrap();
        // Handed over and not counted by the server yet, then counted by it.
        table.note_usage(usage(40, 1), true);
        assert_eq!(table.write(a, 60, &[1u8; 1]), Err(libc::EDQUOT));
        table.take();
        assert_eq!(table.write(a, 60, &[1u8; 1]), Err(libc::EDQUOT));
        table.note_usage(usage(100, 2), true);
        let cut = Change {
            size: Some(20),
            ..Change::default()
        };
        table.set_attr(a, &cut, false).unwrap();
        table.write(a, 20, &[1u8; 40]).unwrap();
        assert_eq!(table.write(a, 60, &[1u8; 1]), Err(libc::EDQUOT));
        let b = table
            .create(ROOT_INO, b"b", &file(), None)
            .unwrap()
            .attr
            .ino;
        assert_eq!(
            table.create(ROOT_INO, b"c", &file(), None),
            Err(libc::EDQUOT)
        );
        table.unlink(ROOT_INO, b"a", false, true).unwrap();
        table.create(ROOT_INO, b"c", &file(), None).unwrap();
        table.write(b, 0, &[1u8; 60]).unwrap();
        // An open file without a name takes no room.
        table.write(a, 0, &[1u8; 90]).unwrap();
        // A limit that goes down below what is there refuses only more.
        table.take();
        table.note_usage(
            Usage {
                max_bytes: Some(50),
                ..usage(100, 3)
            },
            true,
        );
        assert_eq!(table.write(b, 60, &[1u8; 1]), Err(libc::EDQUOT));
        table.write(b, 0, &[2u8; 60]).unwrap();
        std::fs::remove_dir_all(&table.cache_dir).unwrap();
    }

    /// A file that lost the name in its home directory goes by the one it has elsewhere.
    #[test]
    fn a_file_goes_by_any_name_it_has() {
        let mut table = table("names");
        let dir = NewInode {
            kind: Kind::Dir,
            ..file()
        };
        let dir = table.create(ROOT_INO, b"dir", &dir, None).unwrap().attr.ino;
        let ino = table.create(dir, b"first", &file(), None).unwrap().attr.ino;
        table.link(ino, ROOT_INO, b"second", true).unwrap();
        table.unlink(dir, b"first", false, true).unwrap();
        assert_eq!(table.path(ino), "/second");
        std::fs::remove_dir_all(&table.cache_dir).unwrap();
    }

    /// A file written anew and appended to before it is sent: the append goes behind the bytes it was
    /// put behind.
    #[test]
    fn an_append_goes_behind_what_was_written_before_it() {
        let mut table = table("append-order");
        let made = table.create(ROOT_INO, b"log", &file(), Some(5));
        let ino = made.unwrap().attr.ino;
        table.set_shared(true);
        table.write(ino, 0, &[1u8; 700]).unwrap();
        table.append(ino, &[2u8; 5]).unwrap();
        let (items, _) = table.take();
        let line: Vec<(u64, u64, bool)> = items
            .iter()
            .filter_map(|item| match item {
                Item::Data {
                    start, end, append, ..
                } => Some((*start, *end, *append)),
                Item::Meta(..) => None,
            })
            .collect();
        assert_eq!(line, [(0, 700, false), (700, 705, true)]);
        std::fs::remove_dir_all(&table.cache_dir).unwrap();
    }

    /// A small file whose copy out of the slab fails, as in a full cache, keeps its bytes.
    #[test]
    fn a_failed_copy_out_of_the_slab_keeps_the_bytes() {
        let mut table = table("slab-copy");
        let ino = table
            .create(ROOT_INO, b"a", &file(), None)
            .unwrap()
            .attr
            .ino;
        table.write(ino, 0, b"answered").unwrap();
        // Stands in for a full cache: the file of its own cannot be made.
        let bucket = table.cache_path(ino).parent().unwrap().to_path_buf();
        std::fs::remove_dir(&bucket).unwrap();
        assert!(table.write(ino, 8, b" more").is_err());
        assert_eq!(table.read_local(ino, 0, 8).unwrap().unwrap(), b"answered");
        std::fs::create_dir(&bucket).unwrap();
        table.write(ino, 8, b" more").unwrap();
        assert_eq!(
            table.read_local(ino, 0, 13).unwrap().unwrap(),
            b"answered more"
        );
        std::fs::remove_dir_all(&table.cache_dir).unwrap();
    }

    /// A file cut and written again while what it held before is still on its way: that being
    /// confirmed says nothing about the new bytes, which start at the same place.
    #[test]
    fn a_confirmed_item_does_not_release_a_later_one_at_the_same_place() {
        for append in [false, true] {
            let mut table = table(&format!("again-{append}"));
            table.set_shared(true);
            let made = table.create(ROOT_INO, b"log", &file(), Some(5));
            let ino = made.unwrap().attr.ino;
            let write = |table: &mut Table, byte: u8| match append {
                true => table.append(ino, &[byte; 32]).unwrap(),
                false => table.write(ino, 0, &[byte; 32]).unwrap(),
            };
            let data = |items: Vec<Item>| {
                let mut items = items.into_iter();
                items
                    .find(|item| matches!(item, Item::Data { .. }))
                    .unwrap()
            };
            write(&mut table, 1);
            let old = data(table.take().0);
            let cut = Change {
                size: Some(0),
                ..Change::default()
            };
            table.set_attr(ino, &cut, true).unwrap();
            write(&mut table, 2);
            let new = data(table.take().0);
            let sent = |table: &mut Table, item: &Item| match item {
                Item::Data { id, end, .. } => table.sent(ino, *id, *end),
                _ => panic!("no data"),
            };
            sent(&mut table, &old);
            table.forget_cached();
            table.fill(ino, 0, 32, &[3u8; 32]).unwrap();
            let kept = table.read_local(ino, 0, 32).unwrap();
            assert_eq!(kept, Some(vec![2u8; 32]), "append: {append}");
            sent(&mut table, &new);
            table.forget_cached();
            assert_eq!(table.read_local(ino, 0, 32).unwrap(), None);
            std::fs::remove_dir_all(&table.cache_dir).unwrap();
        }
    }

    /// Bytes `take` handed over stay in the cache as this mount wrote them until the server has
    /// them, whatever another mount wrote there, a fill brings or the cache drops.
    #[test]
    fn bytes_on_their_way_are_never_overwritten() {
        for append in [false, true] {
            let mut table = table(&format!("sending-{append}"));
            table.set_shared(true);
            let made = table.create(ROOT_INO, b"log", &file(), Some(5));
            let ino = made.unwrap().attr.ino;
            table.write(ino, 0, &[1u8; 64]).unwrap();
            table.take();
            table.sent(ino, 1, 64);
            match append {
                true => table.append(ino, &[2u8; 32]).unwrap(),
                false => table.write(ino, 64, &[2u8; 32]).unwrap(),
            }
            let (items, _) = table.take();
            assert!(items.iter().any(|item| matches!(
                item,
                Item::Data { start: 64, end: 96, append: as_append, .. } if *as_append == append
            )));

            let kept = |table: &mut Table| {
                let bytes = table.read_local(ino, 64, 32).unwrap();
                assert_eq!(bytes, Some(vec![2u8; 32]), "append: {append}");
            };
            for data in [Overwrite::Ranges(vec![(0, 96)]), Overwrite::All] {
                let attr = Attr {
                    mtime_ns: 1,
                    size: 80,
                    ..table.attr(ino).unwrap()
                };
                let node = Node {
                    attr: attr,
                    entries: None,
                    target: None,
                };
                table.adopt(vec![Changed {
                    ino: ino,
                    node: Some(node),
                    data: data,
                    hidden: false,
                }]);
                table.fill(ino, 0, 96, &[3u8; 96]).unwrap();
                kept(&mut table);
            }
            table.appended(ino, 0, 80);
            table.fill(ino, 0, 96, &[3u8; 96]).unwrap();
            kept(&mut table);
            table.forget_cached();
            table.set_cache(0, 0);
            table.trim_cache((0, 0, 0));
            table.fill(ino, 0, 96, &[3u8; 96]).unwrap();
            kept(&mut table);
            table.append(ino, &[4u8; 8]).unwrap();
            assert_eq!(table.attr(ino).unwrap().size, 104);
            kept(&mut table);

            table.sent(ino, 2, 96);
            table.forget_cached();
            assert_eq!(table.read_local(ino, 64, 32).unwrap(), None);
            std::fs::remove_dir_all(&table.cache_dir).unwrap();
        }
    }

    #[test]
    fn file_made_and_removed_between_ships_is_never_shipped() {
        let mut table = table("temp");
        let attr = table.create(ROOT_INO, b"tmp", &file(), None).unwrap().attr;
        table.write(attr.ino, 0, b"hello").unwrap();
        assert_eq!(table.unshipped_bytes(), 5);
        table.unlink(ROOT_INO, b"tmp", false, true).unwrap();
        assert_eq!(table.unshipped_bytes(), 0);
        assert_eq!(table.read_local(attr.ino, 0, 5).unwrap().unwrap(), b"hello");
        let (items, bytes) = table.take();
        assert_eq!(bytes, 0);
        assert!(
            metas(&items)
                .iter()
                .all(|op| matches!(op, Op::SetAttr { ino: ROOT_INO, .. }))
        );
        table.forget(attr.ino, 1);
        assert_eq!(table.attr(attr.ino), Err(libc::ENOENT));
        std::fs::remove_dir_all(&table.cache_dir).unwrap();
    }

    #[test]
    fn read_plan_brings_the_files_that_follow_in_tree_order() {
        let attr = |ino, kind, size| Attr {
            ino: ino,
            kind: kind,
            mode: 0o755,
            uid: 0,
            gid: 0,
            size: size,
            nlink: 1,
            atime_ns: 0,
            mtime_ns: 0,
            ctime_ns: 0,
        };
        let dir = |ino, entries: &[(&str, Ino)]| Node {
            attr: attr(ino, Kind::Dir, 0),
            entries: Some(
                entries
                    .iter()
                    .map(|(name, child)| (name.as_bytes().to_vec(), *child))
                    .collect(),
            ),
            target: None,
        };
        let file = |ino, size| Node {
            attr: attr(ino, Kind::File, size),
            entries: None,
            target: None,
        };
        let nodes = vec![
            dir(ROOT_INO, &[("a", 2), ("b", 5), ("big", 7), ("c", 8)]),
            dir(2, &[("one", 3), ("two", 4)]),
            file(3, 10),
            file(4, 20),
            dir(5, &[("three", 6)]),
            file(6, 30),
            file(7, 100 << 20),
            file(8, 0),
        ];
        let cache_dir =
            std::env::temp_dir().join(format!("file-system-table-{}-plan", std::process::id()));
        let mut table = Table::load(nodes, cache_dir, false).unwrap();
        assert_eq!(
            table.fetch_plan(3, 0, 4096).unwrap(),
            vec![(3, 0, 10), (4, 0, 20), (6, 0, 30)]
        );
        table.fill(4, 0, 20, &[1u8; 20]).unwrap();
        assert_eq!(
            table.fetch_plan(3, 0, 4096).unwrap(),
            vec![(3, 0, 10), (6, 0, 30)]
        );
        assert_eq!(table.fetch_plan(4, 0, 4096).unwrap(), vec![]);
        assert_eq!(
            table.fetch_plan(7, 0, 4096).unwrap(),
            vec![(7, 0, 128 << 10)]
        );
        assert_eq!(
            table.fetch_plan(7, 50 << 20, 200 << 10).unwrap(),
            vec![(7, 50 << 20, 256 << 10)]
        );
        table.fill(7, 0, 4 << 20, &[]).unwrap();
        let next = table.fetch_plan(7, 4 << 20, 4096).unwrap();
        assert_eq!(next, vec![(7, 4 << 20, 4 << 20)]);
        let mib = 1u64 << 20;
        assert_eq!(table.ahead(7, 0, 4096), Some((4 * mib, 4 * mib + 4096)));
        assert_eq!(
            table.ahead(7, 4096, 4096),
            Some((4 * mib + 4096, 8 * mib + 8192)),
            "the window doubles and starts where the last ask ended"
        );
        assert_eq!(table.ahead(7, 1 << 30, 4096), None, "out of order");
        assert_eq!(
            table.ahead(7, 8192, 4096),
            None,
            "out of order again: the window starts over"
        );
        let ahead = table.gaps_plan(7, 4 << 20, 13 << 20);
        assert_eq!(ahead[0], (7, 4 << 20, 4 << 20));
        assert_eq!(ahead[2], (7, 12 << 20, 1 << 20));
        std::fs::remove_dir_all(&table.cache_dir).unwrap();
    }

    #[test]
    fn renamed_temp_file_ships_and_replaced_file_goes() {
        let mut table = table("rename");
        let old = table
            .create(ROOT_INO, b"index", &file(), None)
            .unwrap()
            .attr;
        table.write(old.ino, 0, b"old").unwrap();
        let new = table
            .create(ROOT_INO, b"index.lock", &file(), None)
            .unwrap()
            .attr;
        table.write(new.ino, 0, b"newer").unwrap();
        table
            .rename(ROOT_INO, b"index.lock", ROOT_INO, b"index", false, true)
            .unwrap();
        let (items, bytes) = table.take();
        assert_eq!(bytes, 5);
        assert!(items.contains(&Item::Data {
            id: 2,
            ino: new.ino,
            slab: Some(3),
            start: 0,
            end: 5,
            append: false,
        }));
        assert!(
            !items
                .iter()
                .any(|item| matches!(item, Item::Data { ino, .. } if *ino == old.ino))
        );
        assert_eq!(table.lookup(ROOT_INO, b"index").unwrap().attr.ino, new.ino);
        std::fs::remove_dir_all(&table.cache_dir).unwrap();
    }

    #[test]
    fn restore_replaces_what_it_changed_and_keeps_the_rest() {
        let mut table = table("restore");
        let made: Vec<Ino> = ["changed", "kept", "removed", "revived"]
            .iter()
            .map(|name| {
                let found = table.create(ROOT_INO, name.as_bytes(), &file(), None);
                found.unwrap().attr.ino
            })
            .collect();
        let [changed, kept, removed, revived] = made[..] else {
            panic!("four files")
        };
        table.take();
        table.set_shared(true);
        table.unlink(ROOT_INO, b"revived", false, false).unwrap();
        table.write(changed, 0, b"unshipped").unwrap();
        table.write(kept, 0, b"unshipped").unwrap();

        let node = |ino, kind, ctime_ns, entries: Option<Vec<(Vec<u8>, Ino)>>| Node {
            attr: Attr {
                ino: ino,
                kind: kind,
                mode: 0o644,
                uid: 0,
                gid: 0,
                size: 0,
                nlink: 1,
                atime_ns: 0,
                mtime_ns: 0,
                ctime_ns: ctime_ns,
            },
            entries: entries,
            target: None,
        };
        let names = [("changed", changed), ("kept", kept), ("revived", revived)];
        let listed = names.map(|(name, ino)| (name.as_bytes().to_vec(), ino));
        let tree = vec![
            node(ROOT_INO, Kind::Dir, 100, Some(listed.to_vec())),
            node(changed, Kind::File, 100, None),
            node(kept, Kind::File, 50, None),
            node(revived, Kind::File, 100, None),
        ];
        let (stale, replaced) = table.restore(tree, 100);
        assert_eq!(replaced, HashSet::from([changed, removed, revived]));
        assert!(
            stale
                .iter()
                .any(|entry| matches!(entry, Stale::Data(ino) if *ino == changed))
        );
        assert!(stale.iter().any(
            |entry| matches!(entry, Stale::Entry(ROOT_INO, name) if name.as_slice() == b"changed")
        ));
        for ino in [changed, removed, revived] {
            assert_eq!(table.attr(ino), Err(libc::ESTALE));
            assert_eq!(table.write(ino, 0, b"old handle"), Err(libc::ESTALE));
            assert_eq!(table.read_local(ino, 0, 1), Err(libc::ESTALE));
        }
        let found = table.lookup(ROOT_INO, b"changed").unwrap();
        assert_eq!((found.attr.size, found.generation), (0, 1));
        assert_eq!(table.attr(changed).unwrap().size, 0);
        assert_eq!(table.lookup(ROOT_INO, b"revived").unwrap().generation, 1);
        assert_eq!(table.lookup(ROOT_INO, b"removed"), Err(libc::ENOENT));
        assert_eq!(table.lookup(ROOT_INO, b"kept").unwrap().generation, 0);
        let (items, bytes) = table.take();
        assert_eq!(bytes, 9);
        assert!(items.iter().all(|item| match item {
            Item::Data { ino, .. } => *ino == kept,
            Item::Meta(op, _) => matches!(op, Op::SetAttr { ino, .. } if *ino == kept),
        }));
        assert!(!items.is_empty());
        std::fs::remove_dir_all(&table.cache_dir).unwrap();
    }

    #[test]
    fn small_new_files_share_the_slab_until_changed() {
        let mut table = table("slab");
        let first = table
            .create(ROOT_INO, b"first", &file(), None)
            .unwrap()
            .attr;
        let second = table
            .create(ROOT_INO, b"second", &file(), None)
            .unwrap()
            .attr;
        table.write(first.ino, 0, b"first file").unwrap();
        table.write(second.ino, 0, b"second file").unwrap();
        assert!(!cache_path(&table.cache_dir, first.ino).exists());
        table.write(first.ino, 6, b"FILE, longer").unwrap();
        assert!(cache_path(&table.cache_dir, first.ino).exists());
        assert_eq!(
            table.read_local(first.ino, 0, 100).unwrap().unwrap(),
            b"first FILE, longer"
        );
        assert_eq!(
            table.read_local(second.ino, 0, 100).unwrap().unwrap(),
            b"second file"
        );
        table
            .set_attr(
                second.ino,
                &Change {
                    size: Some(20),
                    ..Change::default()
                },
                false,
            )
            .unwrap();
        assert_eq!(
            table.read_local(second.ino, 0, 100).unwrap().unwrap(),
            b"second file\0\0\0\0\0\0\0\0\0"
        );
        let (items, bytes) = table.take();
        assert_eq!(bytes, 18 + 11);
        assert!(
            items
                .iter()
                .all(|item| !matches!(item, Item::Data { slab: Some(_), .. }))
        );
        std::fs::remove_dir_all(&table.cache_dir).unwrap();
    }

    #[test]
    fn truncate_then_extend_ships_the_cut() {
        let mut table = table("truncate");
        let attr = table.create(ROOT_INO, b"f", &file(), None).unwrap().attr;
        table.write(attr.ino, 0, &[7u8; 100]).unwrap();
        table.take();
        table
            .set_attr(
                attr.ino,
                &Change {
                    size: Some(10),
                    ..Change::default()
                },
                false,
            )
            .unwrap();
        table
            .set_attr(
                attr.ino,
                &Change {
                    size: Some(50),
                    ..Change::default()
                },
                false,
            )
            .unwrap();
        let data = table.read_local(attr.ino, 0, 100).unwrap().unwrap();
        assert_eq!(data.len(), 50);
        assert!(
            data[..10].iter().all(|byte| *byte == 7) && data[10..].iter().all(|byte| *byte == 0)
        );
        let (items, _) = table.take();
        let sizes: Vec<Option<u64>> = metas(&items)
            .iter()
            .filter_map(|op| match op {
                Op::SetAttr { ino, size, .. } if *ino == attr.ino => Some(*size),
                _ => None,
            })
            .collect();
        assert_eq!(sizes, vec![Some(10), Some(50)]);
        std::fs::remove_dir_all(&table.cache_dir).unwrap();
    }

    /// A reload finds a file gone to which something was written since the queue went: it is told.
    #[test]
    fn s2_what_a_reload_drops_unsent_is_told() {
        let mut table = table("dropped");
        let ino = table
            .create(ROOT_INO, b"log", &file(), Some(7))
            .unwrap()
            .attr
            .ino;
        table.set_shared(true);
        table.write(ino, 0, b"a line").unwrap();
        let handle = table.handle();
        table.resync(vec![root()]);
        assert_eq!(table.take_refused().0, [("/log".to_string(), libc::ENOENT)]);
        assert_eq!(table.dropped(ino, handle), Some(libc::ENOENT));
    }

    /// The heir of a file is never one that the server does not hear of.
    #[test]
    fn r8_a_file_made_and_removed_at_once_is_no_heir() {
        for over in [false, true] {
            let mut table = table(&format!("heir-{over}"));
            for (name, ino) in [(&b"f"[..], 7), (b"new", 8)] {
                table.create(ROOT_INO, name, &file(), Some(ino)).unwrap();
            }
            table
                .rename(ROOT_INO, b"f", ROOT_INO, b"f~", false, true)
                .unwrap();
            table.create(ROOT_INO, b"f", &file(), None).unwrap();
            table.unlink(ROOT_INO, b"f~", false, true).unwrap();
            match over {
                true => table.rename(ROOT_INO, b"new", ROOT_INO, b"f", false, true),
                false => table.unlink(ROOT_INO, b"f", false, true),
            }
            .unwrap();
            let heirs: Vec<Ino> = (table.take().0.iter())
                .filter_map(|item| match item {
                    Item::Meta(Op::Unlink { .. }, was) => Some(was.heir),
                    _ => None,
                })
                .collect();
            assert_eq!(heirs, [if over { 8 } else { 0 }]);
        }
    }
}
