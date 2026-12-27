//! Wire protocol between the mount client and the server, and the mount token format.
//! A connection carries length-prefixed bincode frames: one `Request`, then one `Response`.
//! A notification connection opens with `Watch` instead and then only carries `Notify` frames
//! from the server.

use anyhow::{Context, bail, ensure};
use base64::Engine;
use base64::engine::general_purpose::URL_SAFE_NO_PAD;
use hmac::{Hmac, Mac};
use serde::{Deserialize, Serialize};
use sha2::Sha256;
use std::io::{Read, Write};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

/// How long a mount keeps the answers to writes of a file back while another writer replaces it
/// on a condition, counted from when it learns of that. The server counts from before it says
/// so, and commits the replace only within it.
pub const HOLD: Duration = Duration::from_secs(5);
pub const MAX_COMMIT_BYTES: usize = 64 << 20;
/// The most changes of one `Request::CommitEach`: the disk takes nothing else meanwhile.
pub const MAX_EACH_OPS: usize = 20_000;
/// The most file data one `Request::Read` may ask for: the server holds that much of an answer.
pub const MAX_READ_BYTES: u32 = 4 << 20;
pub const MAX_FRAME_BYTES: usize = 256 << 20;
pub const ROOT_INO: Ino = 1;

pub type Ino = u64;

#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub enum Kind {
    Dir,
    File,
    Symlink,
    /// A named pipe: its bytes pass between processes on one host and are never stored.
    Fifo,
    /// A Unix socket's name: what binds to it lives on one host only.
    Socket,
    /// An overlayfs whiteout: a character device 0/0 that hides a name of a lower layer.
    Whiteout,
}

#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub enum Lease {
    /// The client is the only writer: it may change anything locally and ship it later.
    Whole,
    /// Several clients write. Each sends a namespace change to the server before it answers its
    /// caller, keeps file data until fsync, close or the next tick, and pulls what others did.
    /// Inside a directory it delegates, a client changes the namespace locally and ships later.
    Shared,
    ReadOnly,
}

#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub struct Attr {
    pub ino: Ino,
    pub kind: Kind,
    /// Permission bits only (0o7777).
    pub mode: u32,
    pub uid: u32,
    pub gid: u32,
    pub size: u64,
    pub nlink: u32,
    pub atime_ns: i64,
    pub mtime_ns: i64,
    pub ctime_ns: i64,
}

/// One inode in a full dump of a disk. `entries` is set for directories, `target` for symlinks.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub struct Node {
    pub attr: Attr,
    pub entries: Option<Vec<(Vec<u8>, Ino)>>,
    pub target: Option<Vec<u8>>,
}

/// One inode that other clients changed, in a `Pulled` answer. `node` is the inode as it is now,
/// None when it is gone. `data` says which bytes of a file a cache must drop. `hidden` for one that is
/// gone because the disk keeps out of it now: no write to it counts any more.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub struct Changed {
    pub ino: Ino,
    pub node: Option<Node>,
    pub data: Overwrite,
    pub hidden: bool,
}

/// The bytes of a file that other clients wrote or cut away.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub enum Overwrite {
    Nothing,
    /// `(offset, length)` of each write.
    Ranges(Vec<(u64, u64)>),
    All,
}

/// A change to a disk. Ops in one commit apply in order, all or nothing.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub enum Op {
    /// Makes a new file, directory or symlink. `ino` is one of the numbers set aside for the mount
    /// (`Numbers`), or at or above `next_ino`. With 0 the server picks it and says which in
    /// `Committed`.
    Create {
        parent: Ino,
        name: Vec<u8>,
        ino: Ino,
        kind: Kind,
        mode: u32,
        uid: u32,
        gid: u32,
        target: Option<Vec<u8>>,
        mtime_ns: i64,
    },
    /// Adds a hard link to an existing file.
    Link {
        parent: Ino,
        name: Vec<u8>,
        ino: Ino,
    },
    /// Moves an entry, replacing whatever is at the destination.
    Rename {
        parent: Ino,
        name: Vec<u8>,
        new_parent: Ino,
        new_name: Vec<u8>,
    },
    /// `size` truncates or extends with zeros.
    SetAttr {
        ino: Ino,
        mode: Option<u32>,
        uid: Option<u32>,
        gid: Option<u32>,
        size: Option<u64>,
        atime_ns: Option<i64>,
        mtime_ns: Option<i64>,
    },
    /// A mount read the inode at `atime_ns` (relatime): moves its atime forward and leaves its
    /// ctime alone. A gone inode is skipped.
    Accessed { ino: Ino, atime_ns: i64 },
    /// Removes an entry. The inode goes away when its last link does.
    Unlink { parent: Ino, name: Vec<u8> },
    Write {
        ino: Ino,
        offset: u64,
        #[serde(with = "serde_bytes")]
        data: Vec<u8>,
    },
    /// Writes `data` at the end of the file as the server has it when it applies the op, after
    /// the ops before it in the same commit: O_APPEND across mounts. Logged as a `Write` at that
    /// offset.
    Append {
        ino: Ino,
        #[serde(with = "serde_bytes")]
        data: Vec<u8>,
    },
    /// Swaps the inodes two existing entries name: `renameat2` with `RENAME_EXCHANGE`.
    Exchange {
        parent: Ino,
        name: Vec<u8>,
        new_parent: Ino,
        new_name: Vec<u8>,
    },
    /// Sets an extended attribute. `flags` are setxattr's: `XATTR_CREATE` refuses one that
    /// exists, `XATTR_REPLACE` one that does not.
    SetXattr {
        ino: Ino,
        name: Vec<u8>,
        #[serde(with = "serde_bytes")]
        value: Vec<u8>,
        flags: u32,
    },
    /// Removes an extended attribute; ENODATA when there is none of that name.
    RemoveXattr { ino: Ino, name: Vec<u8> },
    /// Asks for a range of inode numbers for what the mount makes before the server hears of it:
    /// `inos` in `Committed`. The server never gives a number out twice, whatever it loses.
    Numbers,
}

/// How a mount with a token that may write asks to write. `Auto` shares the disk with other
/// writers through leases and delegations. `ReadOnly` joins as a reader: `--read-only`, and a
/// mount that lost its lease with changes dropped. `Exclusive` holds the whole disk alone
/// while connected and within the grace after: other writable mounts join read-only, API
/// writes are refused, and it is refused while another mount writes. `Force` is `Exclusive`
/// that first takes the disk from every other writer, as an operator's release does.
#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub enum WriteMode {
    Auto,
    ReadOnly,
    Exclusive,
    Force,
}

#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub enum Request {
    /// Comes in a `Greeting`, as do `Watch`, `Reader` and `RevokeSelf`. `client_id` is stable across reconnects of one mount. A writer
    /// that is new to the disk waits here until the holder of the whole lease has shared it.
    /// `resume_at` is sent by a client that reconnects while it holds the whole lease, or the
    /// delegations in `delegated`: the seq its copy of the disk stands at. It gets back what it
    /// held when the server still knows it as that writer or nobody else changed the disk since,
    /// and `Lease::ReadOnly` otherwise. `mode` is how it asks to write. `rules` are the ones its
    /// `Welcome` or latest `Pulled` told: a mount that worked ahead by others gets nothing back.
    /// `run` is the one of its latest `Welcome`, 0 when it starts.
    Hello {
        token: String,
        client_id: String,
        /// What `Welcome` said when the mount started, None then. Refused with `DISK_REPLACED`
        /// when the disk of this id is another one now.
        identity: Option<String>,
        resume_at: Option<u64>,
        delegated: Vec<Ino>,
        mode: WriteMode,
        rules: Vec<String>,
        run: Ino,
    },
    /// Full metadata of the disk.
    Tree,
    Read {
        ino: Ino,
        offset: u64,
        len: u32,
    },
    /// With `durable` the answer waits until the commit survives a server crash. `id` counts up
    /// from 1 per `client_id`; the server answers an `id` it already applied without applying it.
    /// `seen` is the seq the client's tree stands at: a commit made before the client took in
    /// the latest restore is refused with `ESTALE`.
    Commit {
        id: u64,
        seen: u64,
        ops: Vec<Op>,
        durable: bool,
    },
    /// Asks what other clients changed after seq `since` and which lease the caller has now.
    /// A mount sends it when a `Notify` says so, and a writer at least once a second: it is
    /// how the server sees that a writer is alive. With `release` the caller gives up the whole
    /// lease first, after it has committed everything it kept back. `flushed` is the latest
    /// flush the caller answered: everything it had before it was asked is committed.
    /// `released` gives up delegations, after everything made inside them is committed.
    /// `holding` lists the removed files the caller's kernel still holds open or mapped: the
    /// server keeps them readable until no mount holds them. `rules` are the ones the caller keeps
    /// to: nobody works ahead of the server while a writer has yet to say the ones in force.
    Pull {
        since: u64,
        release: bool,
        flushed: u64,
        released: Vec<Ino>,
        holding: Vec<Ino>,
        rules: Vec<String>,
    },
    Bye,
    /// Opens a notification connection instead of `Hello`, with the same token and client id
    /// as the mount's own connection. The server answers with a `Notify` at once and again
    /// whenever the mount should pull. It never counts as a sign of life of a writer.
    Watch {
        token: String,
        client_id: String,
    },
    /// The nodes of `inos` as they are now, in order: a directory with its entries when its
    /// flag is set. A mount fetches its root with it when it starts, and everything it holds
    /// when it has to load again.
    Nodes {
        inos: Vec<(Ino, bool)>,
    },
    /// One page of directory `dir`: its entries in name order after `after`, each with its
    /// node, directories without their entries. A mount lists a directory when it first uses it.
    List {
        dir: Ino,
        after: Option<Vec<u8>>,
    },
    /// What the disk holds and the most it may hold, for `statfs`.
    Usage,
    /// Sent instead of `Hello`: revokes the session (`sub`) of `token` and nothing else, so
    /// whoever holds a mount token can end its own session without the admin secret. The
    /// answer is `Revoked`, also when the session was revoked already.
    RevokeSelf {
        token: String,
    },
    /// Sent instead of `Hello` by one of a mount's extra connections (`--connections`): it
    /// answers `Read` only, joins no lease and holds no removed files. Answered with `Welcome`.
    Reader {
        token: String,
        client_id: String,
        identity: Option<String>,
    },
    /// The extended attributes of an inode, answered with `Xattrs`.
    Xattrs {
        ino: Ino,
    },
    /// Sets, changes or (`F_UNLCK`) drops the lock of `owner` of this mount on `lock.start` to
    /// `lock.end` of `ino`, as fcntl and flock do; with `test` only asks what is in the way.
    /// Answered with `Lock`. Locks of all the disk's mounts exclude each other.
    Lock {
        ino: Ino,
        owner: u64,
        lock: FileLock,
        test: bool,
    },
    /// A durable commit with its own `id` that renames `name` in `parent` over `new_name` in
    /// `new_parent`, only while that entry is still inode `ino` with ctime `ctime_ns`: no write,
    /// rename or delete of anyone came since. Refused with ECANCELED otherwise. Answered with
    /// `Committed`.
    Replace {
        id: u64,
        seen: u64,
        parent: Ino,
        name: Vec<u8>,
        new_parent: Ino,
        new_name: Vec<u8>,
        ino: Ino,
        ctime_ns: i64,
    },
    /// The node of `ino`, answered with `Nodes`, once every other writer committed what it held
    /// when this was first asked. Until then the answer is `Flushing`, and the caller asks again
    /// with its number as `flush` (0 the first time). A mount that may not write is answered at
    /// once.
    Version {
        ino: Ino,
        flush: u64,
    },
    /// A commit like `Commit` that takes each change alone, for a mount one of whose changes was
    /// refused for good: what cannot be taken is left out, and named in the answer. `was` holds for
    /// each change what it was made on. `short` are the files that miss bytes refused before: they
    /// take no more and no other file's place until they are emptied. At most `MAX_EACH_OPS` changes.
    /// Answered with `CommittedEach`.
    CommitEach {
        id: u64,
        seen: u64,
        ops: Vec<Op>,
        was: Vec<Was>,
        short: Vec<Ino>,
    },
}

/// In `CommittedEach`, for a change that the server got before: the answer to it was lost, and it may
/// have been refused.
pub const UNKNOWN: i32 = libc::ECONNRESET;

/// `run` is the time that the disk is open now, known by the first inode number of it. `seq` is where
/// the disk stood when the first run after the one in `Hello` began, `u64::MAX` when that one is not
/// over: a mount that heard of a later seq knows by it that commits were lost with a machine.
#[derive(Clone, Copy, Debug, Default, Deserialize, PartialEq, Eq, Serialize)]
pub struct Opened {
    pub run: Ino,
    pub seq: u64,
}

/// What a change in a `CommitEach` was made on, as the mount had it. It is taken only while the one or
/// two names in it still lead to `first` and `second`, 0 for none. When it takes a name away from a
/// file, `heir` is the file that has to hold afterwards what that one held: itself when it has other
/// names, or else the one that was made where it stood before it was moved aside, 0 for none. The
/// change is taken only when the heir is there and misses no bytes.
#[derive(Clone, Copy, Debug, Default, Deserialize, PartialEq, Eq, Serialize)]
pub struct Was {
    pub first: Ino,
    pub second: Ino,
    pub heir: Ino,
}

/// A byte range lock: `start` to `end` inclusive, `typ` `F_RDLCK`, `F_WRLCK` or `F_UNLCK`, and
/// the pid that holds it (0 for one on another mount).
#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub struct FileLock {
    pub start: u64,
    pub end: u64,
    pub typ: i32,
    pub pid: u32,
}

#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub enum Response {
    /// `last_commit` is the highest commit id the server applied for this `client_id`, 0 for none.
    /// `identity` tells the disk from every other that has or had its id. `usage`, `frozen` and
    /// `rules` are as in `Pulled`.
    Welcome {
        disk: String,
        identity: String,
        lease: Lease,
        next_ino: Ino,
        head_seq: u64,
        last_commit: u64,
        opened: Opened,
        usage: Usage,
        frozen: bool,
        rules: Vec<String>,
    },
    /// `head_seq` is the seq the nodes were read at. A client whose tree stood before the
    /// `restored` one takes the nodes in as a restore.
    Tree {
        head_seq: u64,
        restored: Option<Restored>,
        nodes: Vec<Node>,
    },
    /// Shorter than asked at end of file. Holes read as zeros.
    Data {
        #[serde(with = "serde_bytes")]
        data: Vec<u8>,
    },
    /// `created` holds the inode numbers the server picked for `Create` ops sent with `ino` 0,
    /// in order. It is empty when the commit was a resend that had been applied before.
    /// `delegated` lists the new directories the caller now changes alone, and `inos` is a
    /// range `[first, end)` of inode numbers it may give what it makes inside them. `lost` lists
    /// files whose data in this commit was dropped because another writer replaced them on a
    /// condition while this one was away: the caller says so to whoever wrote it.
    Committed {
        seq: u64,
        created: Vec<Ino>,
        delegated: Vec<Ino>,
        inos: Option<(Ino, Ino)>,
        lost: Vec<Ino>,
    },
    /// `changes` is None when `since` is too far back: the client then asks for `Tree`.
    /// `recall` tells the holder of the whole lease that someone else wants to write.
    /// `Lease::ReadOnly` to a client that had a write lease means it lost it. `flush` asks a
    /// writer to commit everything it holds and then pull with that number as `flushed`: a
    /// snapshot waits for it. `recalled` lists delegations of the caller that someone else
    /// waits for: it commits what it made inside them and releases them. `held` lists the files
    /// another writer is replacing on a condition: until a later answer leaves one out, and for
    /// at most `HOLD`, the caller answers no write to it, before it ships for `flush`. `usage` is
    /// what the disk holds at `head_seq`, so a mount can refuse a write that would not fit. While
    /// the disk is `frozen` (immutable) nobody has a lease; a writer joins again once it is not.
    /// `rules` are patterns of directories nothing may be made at or below (`exclude_patterns`), from
    /// the mount's root: one that works ahead refuses such a change itself.
    Pulled {
        head_seq: u64,
        lease: Lease,
        recall: bool,
        changes: Option<Vec<Changed>>,
        flush: Option<u64>,
        recalled: Vec<Ino>,
        held: Vec<Ino>,
        usage: Usage,
        frozen: bool,
        rules: Vec<String>,
    },
    /// `code` is a Linux errno. `EKEYEXPIRED` may come unasked: the token of the connection
    /// expired, and the server closes it.
    Error {
        code: i32,
        message: String,
    },
    /// On a notification connection: the disk stands at `head_seq`, and with `wanted` the
    /// server waits for this mount, because its whole lease or a delegation is recalled or a
    /// snapshot asked it to flush. A mount whose tree stands before `head_seq`, or that is wanted, pulls now.
    Notify {
        head_seq: u64,
        wanted: bool,
    },
    /// `head_seq` is the seq the nodes were read at, None stands for an inode that is gone.
    Nodes {
        head_seq: u64,
        restored: Option<Restored>,
        nodes: Vec<Option<Node>>,
    },
    /// One page of a listing, read at `head_seq`. `dir` is the directory's attributes then:
    /// every change of its entries gives it a new ctime, so pages that carry the same `dir`
    /// list it as it was at one seq. `next` is where the next page starts, None on the last.
    Listed {
        head_seq: u64,
        restored: Option<Restored>,
        dir: Attr,
        entries: Vec<(Vec<u8>, Node)>,
        next: Option<Vec<u8>>,
    },
    Usage(Usage),
    /// The session a `RevokeSelf` revoked.
    Revoked {
        sub: String,
    },
    /// Every extended attribute of an inode, by name.
    Xattrs {
        xattrs: Vec<(Vec<u8>, Vec<u8>)>,
    },
    /// The lock in the way of a `Lock`, None when there is none: the lock was taken, or a test
    /// found nothing. `head_seq` is the disk's seq when it was answered: a mount that took a
    /// lock reads nothing older than that.
    Lock {
        head_seq: u64,
        conflict: Option<FileLock>,
    },
    /// Other writers have not committed what they held yet: ask `Version` again with `flush`.
    Flushing {
        flush: u64,
    },
    /// The answer to `CommitEach`: the changes that were left out by their place in it, each with a
    /// Linux errno, and every file that misses bytes now. `lost` is as in `Committed`.
    CommittedEach {
        seq: u64,
        refused: Vec<(u32, i32)>,
        short: Vec<Ino>,
        lost: Vec<Ino>,
    },
}

/// The sum of all file sizes and the number of inodes of a disk, with its limits when it has.
#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub struct Usage {
    pub bytes: u64,
    pub inodes: u64,
    pub max_bytes: Option<u64>,
    pub max_inodes: Option<u64>,
}

/// The latest restore of a disk: its seq, and its commit time, which is the ctime it gave every
/// inode it changed.
#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub struct Restored {
    pub seq: u64,
    pub time_ns: i64,
}

/// Who a token is for. The mount port takes only `Mount`; `Files` tokens are core's own and
/// never reach the file system. A token without a known audience does not parse, so it is refused.
#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Audience {
    Mount,
    Files,
}

/// What a token grants. Core mints tokens; the server only verifies them. `exp` is in Unix seconds,
/// `iat_ms` in milliseconds: a disk refuses tokens issued before its revocation or its birth, and a
/// second is too long to tell them apart. A token also carries the standard `iat` in seconds, which
/// nothing here reads. `sub` names the session
/// the token is for (Broods sends the sandbox id): a disk can revoke one session's tokens, and
/// a session's writers are its own, apart from any other session's. `root` confines the token
/// to a directory of the disk, a path such as `/users/42`: the mount sees it as its root and
/// the server refuses anything outside it. A token with `once` mounts once: the first mount
/// that uses it takes its session (`sub`, which it needs), and only that mount's connections
/// use it again. `anywhere` lets the token mount from outside the disk's address allowlist, for
/// a sandbox whose address its provider picks.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub struct Claims {
    pub aud: Audience,
    pub disk: String,
    pub exp: u64,
    pub iat_ms: u64,
    pub write: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub sub: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub root: Option<String>,
    #[serde(default, skip_serializing_if = "is_false")]
    pub once: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    pub anywhere: bool,
}

/// The revision of what goes over a mount's connections. It counts up with every change of a request
/// or an answer: client and server talk only when both have the same. 1 is everything before
/// `Greeting`.
pub const PROTOCOL: u32 = 3;
/// How a `Greeting` starts. No request of revision 1 starts so.
pub const GREETING: u32 = u32::from_le_bytes(*b"file");
/// What a server of revision 1 answers to a `Greeting`, with EPROTO.
pub const BAD_FRAME: &str = "bad frame";

/// The first frame of every connection, around the request that opens it. Its first two fields stay
/// as they are in every revision, so each side can tell the other which one it speaks.
#[derive(Serialize)]
pub struct Greeting<'a> {
    pub mark: u32,
    pub protocol: u32,
    pub request: &'a Request,
    pub version: &'a str,
}

impl Greeting<'_> {
    pub fn new(request: &Request) -> Greeting<'_> {
        Greeting {
            mark: GREETING,
            protocol: PROTOCOL,
            request: request,
            version: VERSION,
        }
    }
}

/// This build's version, for `Greeting`.
pub const VERSION: &str = env!("CARGO_PKG_VERSION");
/// The commit this build is of, as whoever built it said in `FILE_SYSTEM_COMMIT`.
const COMMIT: Option<&str> = option_env!("FILE_SYSTEM_COMMIT");

/// This build for people: its version and the start of its commit. Builds from source before a release
/// have the version of that release, so only the commit tells them apart.
pub fn build() -> String {
    let commit = COMMIT.filter(|commit| !commit.is_empty());
    let commit = commit.map_or("unknown", |commit| commit.get(..9).unwrap_or(commit));

    format!("{VERSION} ({commit})")
}

/// The answer to a `Hello` with a good token for a disk that is in the trash.
pub const DISK_TRASHED: i32 = libc::ENOMEDIUM;
/// The answer to a `Hello` with a good token for a disk that has yet to list its bucket for the first
/// time: what it shows is not what the bucket has.
pub const DISK_LISTING: i32 = libc::EINPROGRESS;
/// Answers to a `Hello` with a good token that no later one changes: its disk is not in the
/// store, nor in the trash, or its session is revoked.
pub const DISK_GONE: i32 = libc::EIDRM;
pub const REVOKED_FOR_GOOD: i32 = libc::EKEYREVOKED;
/// The answer to a mount that comes back to a disk that was deleted and made again: the disk
/// of this id is not the one it had.
pub const DISK_REPLACED: i32 = libc::EREMCHG;

/// The longest session id a token may carry.
pub const MAX_SUB_BYTES: usize = 128;

/// True for a session id a token may carry: 1 to 128 of `A-Z a-z 0-9 . _ -`.
pub fn is_sub(sub: &str) -> bool {
    !sub.is_empty()
        && sub.len() <= MAX_SUB_BYTES
        && sub
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'.' | b'_' | b'-'))
}

/// The shortest secret a server takes for tokens or the admin API.
pub const MIN_SECRET_BYTES: usize = 32;

/// The id of a token secret: the first 8 bytes of SHA-256 over `file-system-kid:` and the secret,
/// in hex. A minter computes it from the secret, so a server holding two secrets knows which
/// one signed a token without trying both.
pub fn kid(secret: &[u8]) -> String {
    let digest = sha2::Digest::finalize(sha2::Digest::chain_update(
        sha2::Digest::chain_update(<Sha256 as sha2::Digest>::new(), b"file-system-kid:"),
        secret,
    ));

    digest[..8]
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect()
}

/// Token format: `v2.<kid>.<base64url(json claims)>.<base64url(hmac-sha256(secret, "v2." + kid
/// + "." + claims part))>`, `kid` from `kid(secret)`.
pub fn mint_token(secret: &[u8], claims: &Claims) -> String {
    let mut said = serde_json::to_value(claims).unwrap();
    said["iat"] = (claims.iat_ms / 1000).into();
    let body = format!(
        "v2.{}.{}",
        kid(secret),
        URL_SAFE_NO_PAD.encode(said.to_string())
    );
    let mut mac = Hmac::<Sha256>::new_from_slice(secret).unwrap();
    mac.update(body.as_bytes());

    format!(
        "{body}.{}",
        URL_SAFE_NO_PAD.encode(mac.finalize().into_bytes())
    )
}

/// The claims of a token without checking its signature or expiry. A mount reads `exp` with
/// this; only the server, which holds the secret, may trust them.
pub fn read_claims(token: &str) -> anyhow::Result<Claims> {
    let (_, encoded, _) = token_parts(token)?;

    Ok(serde_json::from_slice(&URL_SAFE_NO_PAD.decode(encoded)?)?)
}

/// True when `part`, the JSON of a token, has `crit` (RFC 7515, 4.1.11): names in it that a server has to
/// know or refuse the token. This one knows none, so it refuses every token with a `crit`.
pub fn has_crit(part: &[u8]) -> bool {
    serde_json::from_slice::<serde_json::Map<String, serde_json::Value>>(part)
        .is_ok_and(|fields| fields.contains_key("crit"))
}

/// A token's key id, claims part and signature part, and the body the signature covers.
fn token_parts(token: &str) -> anyhow::Result<(&str, &str, &str)> {
    let rest = token.strip_prefix("v2.").context("unknown token version")?;
    let (kid, rest) = rest.split_once('.').context("malformed token")?;
    let (claims, signature) = rest.split_once('.').context("malformed token")?;

    Ok((kid, claims, signature))
}

/// `major.minor.patch` as numbers; None for anything else.
pub fn parse_version(text: &str) -> Option<[u64; 3]> {
    let mut parts = text
        .trim()
        .splitn(3, '.')
        .map(|part| part.parse::<u64>().ok());
    let version = [parts.next()??, parts.next()??, parts.next()??];

    Some(version)
}

/// Reads one frame of a `T` that may carry an `E` after it, as a newer peer sends.
pub fn read_frame_and<T, E>(reader: &mut impl Read) -> anyhow::Result<(T, Option<E>)>
where
    T: for<'de> Deserialize<'de>,
    E: for<'de> Deserialize<'de>,
{
    let mut length = [0u8; 4];
    reader.read_exact(&mut length)?;
    let length = u32::from_le_bytes(length) as usize;
    if length > MAX_FRAME_BYTES {
        bail!("frame of {length} bytes is over the limit");
    }
    let mut payload = vec![0u8; length];
    reader.read_exact(&mut payload)?;
    if let Ok((first, extra)) = bincode::deserialize::<(T, E)>(&payload) {
        return Ok((first, Some(extra)));
    }

    Ok((bincode::deserialize(&payload).context("bad frame")?, None))
}

pub fn read_frame<T: for<'de> Deserialize<'de>>(reader: &mut impl Read) -> anyhow::Result<T> {
    let mut length = [0u8; 4];
    reader.read_exact(&mut length)?;
    let length = u32::from_le_bytes(length) as usize;
    if length > MAX_FRAME_BYTES {
        bail!("frame of {length} bytes is over the limit");
    }
    let mut payload = vec![0u8; length];
    reader.read_exact(&mut payload)?;

    bincode::deserialize(&payload).context("bad frame")
}

/// Reads one `Response` frame. The bytes of a `Data` answer go straight into their own
/// buffer instead of through a copy of the whole frame.
pub fn read_response(reader: &mut impl Read) -> anyhow::Result<Response> {
    let mut length = [0u8; 4];
    reader.read_exact(&mut length)?;
    let length = u32::from_le_bytes(length) as usize;
    if length > MAX_FRAME_BYTES {
        bail!("frame of {length} bytes is over the limit");
    }
    let header = data_header(0);
    let mut start = vec![0u8; header.len().min(length)];
    reader.read_exact(&mut start)?;
    if start.len() == header.len() && start[..4] == header[..4] {
        let len = u64::from_le_bytes(start[4..].try_into()?) as usize;
        ensure!(len == length - header.len(), "bad frame");
        let mut data = Vec::with_capacity(len);
        reader.take(len as u64).read_to_end(&mut data)?;
        ensure!(data.len() == len, "frame cut short");
        return Ok(Response::Data { data: data });
    }
    let mut payload = start;
    payload.resize(length, 0);
    reader.read_exact(&mut payload[header.len().min(length)..])?;

    bincode::deserialize(&payload).context("bad frame")
}

/// The bincode bytes before the data of a `Response::Data` of `len` bytes.
pub fn data_header(len: usize) -> Vec<u8> {
    let mut header = bincode::serialize(&Response::Data { data: Vec::new() }).unwrap_or_default();
    let at = header.len().saturating_sub(8);
    header[at..].copy_from_slice(&(len as u64).to_le_bytes());

    header
}

/// `file-system token <disk> <ttl-seconds> [ro] [root=<dir>] [sub=<session>] [once] [anywhere]`
/// prints a mount token, for tests and scripts.
pub fn token_main(args: &[String]) -> anyhow::Result<()> {
    let [disk, ttl, rest @ ..] = args else {
        bail!(
            "usage: FILE_SYSTEM_TOKEN_SECRET=<secret> file-system token <disk> <ttl-seconds> [ro] \
             [root=<dir>] [sub=<session>] [once] [anywhere]"
        );
    };
    let secret =
        std::env::var("FILE_SYSTEM_TOKEN_SECRET").context("FILE_SYSTEM_TOKEN_SECRET is not set")?;
    if secret.len() < MIN_SECRET_BYTES {
        bail!("FILE_SYSTEM_TOKEN_SECRET is shorter than {MIN_SECRET_BYTES} bytes");
    }
    let now = unix_now();
    let claims = Claims {
        aud: Audience::Mount,
        disk: disk.clone(),
        exp: now + ttl.parse::<u64>()?,
        iat_ms: unix_now_ms(),
        write: !rest.iter().any(|arg| arg == "ro"),
        sub: rest
            .iter()
            .find_map(|arg| arg.strip_prefix("sub="))
            .map(str::to_string),
        root: rest
            .iter()
            .find_map(|arg| arg.strip_prefix("root="))
            .map(str::to_string),
        once: rest.iter().any(|arg| arg == "once"),
        anywhere: rest.iter().any(|arg| arg == "anywhere"),
    };
    println!("{}", mint_token(secret.as_bytes(), &claims));

    Ok(())
}

fn is_false(value: &bool) -> bool {
    !*value
}

pub fn unix_now() -> u64 {
    unix_now_ms() / 1000
}

pub fn unix_now_ms() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|elapsed| elapsed.as_millis() as u64)
        .unwrap_or(0)
}

/// How far ahead of the server's clock a token's `iat_ms` may be. One further ahead would outlive a
/// revocation of what was issued before now.
pub const MAX_IAT_AHEAD_SECS: u64 = 60;

/// The claims of a token signed with one of `secrets` (the current and the previous one),
/// picked by its key id, not expired, not issued in the future and without a `crit`, which stands
/// among the claims as these tokens have no header.
pub fn verify_token(secrets: &[&[u8]], token: &str) -> anyhow::Result<Claims> {
    let (kid_part, claims_part, signature) = token_parts(token)?;
    let secret = secrets
        .iter()
        .find(|secret| kid(secret) == kid_part)
        .context("token signed with an unknown key")?;
    let mut mac = Hmac::<Sha256>::new_from_slice(secret).unwrap();
    mac.update(format!("v2.{kid_part}.{claims_part}").as_bytes());
    mac.verify_slice(
        &URL_SAFE_NO_PAD
            .decode(signature)
            .context("malformed token")?,
    )
    .ok()
    .context("bad token signature")?;
    if has_crit(&URL_SAFE_NO_PAD.decode(claims_part)?) {
        bail!("token with a crit that this server does not know");
    }
    let claims = read_claims(token)?;
    if claims.exp < unix_now() {
        bail!("token expired");
    }
    if claims.iat_ms > unix_now_ms().saturating_add(MAX_IAT_AHEAD_SECS * 1000) {
        bail!("token issued in the future");
    }

    Ok(claims)
}

/// Sends a frame in one write, so a peer that has closed resets the connection only after the
/// whole frame was sent, and what it said before closing can still be read.
pub fn write_frame<T: Serialize>(writer: &mut impl Write, message: &T) -> anyhow::Result<()> {
    let mut frame = Vec::with_capacity(4 + bincode::serialized_size(message)? as usize);
    frame.extend_from_slice(&[0u8; 4]);
    bincode::serialize_into(&mut frame, message)?;
    let length = frame.len() - 4;
    if length > MAX_FRAME_BYTES {
        bail!("frame of {length} bytes is over the limit");
    }
    frame[..4].copy_from_slice(&(length as u32).to_le_bytes());
    writer.write_all(&frame)?;
    writer.flush()?;

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn read_response_takes_data_frames_as_written() {
        let answers = [
            Response::Data {
                data: vec![5u8; 70_000],
            },
            Response::Data { data: Vec::new() },
            Response::Notify {
                head_seq: 3,
                wanted: true,
            },
        ];
        for answer in answers {
            let mut frame = Vec::new();
            write_frame(&mut frame, &answer).unwrap();
            assert_eq!(read_response(&mut frame.as_slice()).unwrap(), answer);
        }
    }

    #[test]
    fn token_round_trip_and_tamper() {
        let claims = Claims {
            aud: Audience::Mount,
            disk: "d1".to_string(),
            exp: unix_now() + 60,
            iat_ms: unix_now_ms(),
            write: true,
            sub: None,
            root: None,
            once: false,
            anywhere: false,
        };
        let token = mint_token(b"secret", &claims);
        assert!(
            token.starts_with(&format!("v2.{}.", kid(b"secret"))),
            "{token}"
        );
        assert_eq!(verify_token(&[b"secret"], &token).unwrap(), claims);
        assert_eq!(
            verify_token(&[b"newer", b"secret"], &token).unwrap(),
            claims
        );
        assert_eq!(read_claims(&token).unwrap(), claims);
        assert!(verify_token(&[b"other"], &token).is_err());
        let relabeled = token.replacen(&kid(b"secret"), &kid(b"other"), 1);
        assert!(verify_token(&[b"other", b"secret"], &relabeled).is_err());
        let issued_in = |secs: u64| {
            let ahead = Claims {
                iat_ms: unix_now_ms() + secs * 1000,
                exp: unix_now() + secs + 60,
                ..claims.clone()
            };

            verify_token(&[b"secret"], &mint_token(b"secret", &ahead))
        };
        assert!(issued_in(30).is_ok());
        assert!(issued_in(MAX_IAT_AHEAD_SECS + 30).is_err());
        let expired = mint_token(b"secret", &Claims { exp: 1, ..claims });
        assert!(verify_token(&[b"secret"], &expired).is_err());
    }

    #[test]
    fn a_token_without_a_known_audience_or_iat_ms_or_with_a_crit_is_refused() {
        let sign = |json: &str| {
            let body = format!("v2.{}.{}", kid(b"secret"), URL_SAFE_NO_PAD.encode(json));
            let mut mac = Hmac::<Sha256>::new_from_slice(b"secret").unwrap();
            mac.update(body.as_bytes());

            format!(
                "{body}.{}",
                URL_SAFE_NO_PAD.encode(mac.finalize().into_bytes())
            )
        };
        let exp = unix_now() + 60;
        let files_with = |more: &str| {
            format!(
                r#"{{"aud":"files","disk":"d1","exp":{exp},"iat_ms":1000,"write":true,{more}}}"#
            )
        };
        let files = sign(&files_with(r#""iat":1"#));
        assert_eq!(
            verify_token(&[b"secret"], &files).unwrap().aud,
            Audience::Files
        );
        for json in [
            format!(r#"{{"disk":"d1","exp":{exp},"iat_ms":1000,"write":true}}"#),
            format!(r#"{{"aud":"other","disk":"d1","exp":{exp},"iat_ms":1000,"write":true}}"#),
            format!(r#"{{"aud":"mount","disk":"d1","exp":{exp},"iat":1,"write":true}}"#),
            files_with(r#""crit":["path"],"path":"/a""#),
            files_with(r#""crit":[]"#),
            files_with(r#""crit":null"#),
        ] {
            assert!(verify_token(&[b"secret"], &sign(&json)).is_err(), "{json}");
        }
    }
}
