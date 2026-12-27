//! Mount client connections: the frames of `proto.rs` over TCP or TLS. One `Hello`, then one
//! response per request until `Bye`, the connection drops or the token expires. A connection
//! that opens with `Watch` instead only gets `Notify` frames, until it drops or the token expires.
//!
//! Requests are decoded into `Incoming`, which has the wire layout of `proto::Request` but
//! borrows write data from the frame, so the bytes of a commit go from the socket buffer to the
//! log without another copy.

use super::admin::components;
use super::budget::{Pace, Pool, Room};
use super::disk::{
    Access, Change, Connected, Disk, INO_POOL, Io, Mount, Revocation, answer_entries, unsettled,
};
use super::each::{self, Taken};
use super::locks::Held;
use super::table::{Body, Inode, LogOp, Refusal};
use super::{Limits, Server, is_disk_id};
use crate::identity::Credential;
use crate::proto::{
    Audience, BAD_FRAME, Changed, Claims, DISK_GONE, DISK_REPLACED, DISK_TRASHED, FileLock,
    GREETING, Ino, Kind, Lease, MAX_COMMIT_BYTES, MAX_EACH_OPS, MAX_FRAME_BYTES, MAX_READ_BYTES,
    Node, Op, PROTOCOL, REVOKED_FOR_GOOD, ROOT_INO, Response, VERSION, Was, WriteMode, data_header,
    is_sub, parse_version, unix_now, verify_token,
};
use crate::server::identity;
use crate::server::plain::KEYLESS;
use crate::server::table::Table;
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use std::io;
use std::net::IpAddr;
use std::sync::Arc;
use std::sync::PoisonError;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, SystemTime, UNIX_EPOCH};
use tokio::io::{AsyncRead, AsyncReadExt, AsyncWrite, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};
use tokio::sync::watch;
use tokio::task::block_in_place;
use tokio::time::Instant;
use tokio_rustls::TlsAcceptor;

const ACCEPT_RETRY: Duration = Duration::from_millis(100);
/// How `Incoming::Commit` starts: its variant, then id, seen and the number of ops.
const COMMIT: u32 = 3;
const COMMIT_EACH: u32 = 16;
const COMMIT_START: usize = 28;
const HELLO_BYTES: usize = 64 << 10;
const HELLO_TIMEOUT: Duration = Duration::from_secs(10);
/// Entries in one page of a listing: a name is at most 255 bytes, so a page stays a few MiB.
const LIST_PAGE: usize = 10_000;
const MAX_CLIENT_ID_BYTES: usize = 128;
/// Inodes one `Nodes` request may ask for.
const MAX_NODES: usize = 50_000;
/// The largest frame a client may send after Hello, and the most one may take once decoded
/// (`decoded_bytes`): a full commit and room for its ops. The client keeps a commit to about
/// 16 MiB of data and 20,000 ops (client/shared.rs), which take 46 MiB at most.
pub(super) const MAX_REQUEST_BYTES: usize = MAX_COMMIT_BYTES + (1 << 20);
/// A frame at least this large is a commit on its way: while its bytes arrive, a recalled
/// holder of the whole lease counts as shipping. Pulls and reads are far smaller.
const SHIPPING_FRAME_BYTES: usize = 64 << 10;
/// How long after its token expires or is revoked a connection may still send requests.
pub const TOKEN_GRACE: Duration = Duration::from_secs(5);
/// What a node or an entry takes in an answer, about, in memory and as it is sent.
const NODE_BYTES: usize = 256;
/// What an op of a commit takes once decoded, on top of its bytes on the wire.
const OP_BYTES: usize = 512;
/// How long a client may take none of what it is sent before its connection ends.
const STUCK_AFTER: Duration = Duration::from_secs(30);
/// How often a mount whose frame waits for room is noted as alive.
const STALL_POLL: Duration = Duration::from_secs(1);
/// How long a frame the client did not ask for may take to send: a `Notify`, or the last frame
/// to a client whose token expired. A client that stops reading cannot keep the connection.
const UNASKED_WRITE_TIMEOUT: Duration = Duration::from_secs(5);
/// How often a notification connection gets a `Notify` while nothing happens, so the mount
/// sees a dead connection within its read timeout.
const WATCH_HEARTBEAT: Duration = Duration::from_secs(20);

/// `proto::Request` as it is read off the wire. Variants and fields must stay in the order of
/// `proto::Request`; the `mirrors_the_wire_format` test fails when they drift.
#[derive(Deserialize)]
enum Incoming<'a> {
    Hello {
        token: String,
        client_id: String,
        identity: Option<String>,
        resume_at: Option<u64>,
        delegated: Vec<Ino>,
        mode: WriteMode,
        rules: Vec<String>,
        run: Ino,
    },
    Tree,
    Read {
        ino: Ino,
        offset: u64,
        len: u32,
    },
    Commit {
        id: u64,
        seen: u64,
        #[serde(borrow)]
        ops: Vec<IncomingOp<'a>>,
        durable: bool,
    },
    Pull {
        since: u64,
        release: bool,
        flushed: u64,
        released: Vec<Ino>,
        holding: Vec<Ino>,
        rules: Vec<String>,
    },
    Bye,
    Watch {
        token: String,
        client_id: String,
    },
    Nodes {
        inos: Vec<(Ino, bool)>,
    },
    List {
        dir: Ino,
        after: Option<Vec<u8>>,
    },
    Usage,
    RevokeSelf {
        token: String,
    },
    Reader {
        token: String,
        client_id: String,
        identity: Option<String>,
    },
    Xattrs {
        ino: Ino,
    },
    Lock {
        ino: Ino,
        owner: u64,
        lock: FileLock,
        test: bool,
    },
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
    Version {
        ino: Ino,
        flush: u64,
    },
    CommitEach {
        id: u64,
        seen: u64,
        #[serde(borrow)]
        ops: Vec<IncomingOp<'a>>,
        was: Vec<Was>,
        short: Vec<Ino>,
    },
}

/// `proto::Op` as it is read off the wire, in the same order, with borrowed write data.
#[derive(Clone, Deserialize)]
pub(super) enum IncomingOp<'a> {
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
    Link {
        parent: Ino,
        name: Vec<u8>,
        ino: Ino,
    },
    Rename {
        parent: Ino,
        name: Vec<u8>,
        new_parent: Ino,
        new_name: Vec<u8>,
    },
    SetAttr {
        ino: Ino,
        mode: Option<u32>,
        uid: Option<u32>,
        gid: Option<u32>,
        size: Option<u64>,
        atime_ns: Option<i64>,
        mtime_ns: Option<i64>,
    },
    Accessed {
        ino: Ino,
        atime_ns: i64,
    },
    Unlink {
        parent: Ino,
        name: Vec<u8>,
    },
    Write {
        ino: Ino,
        offset: u64,
        #[serde(with = "serde_bytes")]
        data: &'a [u8],
    },
    Append {
        ino: Ino,
        #[serde(with = "serde_bytes")]
        data: &'a [u8],
    },
    Exchange {
        parent: Ino,
        name: Vec<u8>,
        new_parent: Ino,
        new_name: Vec<u8>,
    },
    SetXattr {
        ino: Ino,
        name: Vec<u8>,
        #[serde(with = "serde_bytes")]
        value: &'a [u8],
        flags: u32,
    },
    RemoveXattr {
        ino: Ino,
        name: Vec<u8>,
    },
    Numbers,
}

/// A client that said a valid `Hello`. `lease` is what its `Welcome` said; `claims` and
/// `write` come from its token, and `client_id` is the name it has on the disk (`client_key`).
/// The connection ends at `ends_at`, `TOKEN_GRACE` after the token expires or the disk
/// revokes it.
struct Session {
    /// This connection's place among the disk's connections.
    _slot: Connected,
    claims: Claims,
    clean: bool,
    client_id: String,
    connection: u64,
    disk: Arc<Disk>,
    ends_at: Instant,
    io: Arc<Io>,
    lease: Lease,
    /// What the mount is told with its `Welcome` besides the lease.
    note: Option<String>,
    /// An extra connection of a mount that only reads (`Request::Reader`).
    reader: bool,
    /// The directory the token confines the mount to (`Claims::root`), which the mount sees as
    /// its root inode. None for the whole disk.
    root: Option<Ino>,
    /// The run of the disk that the mount last heard of (`Opened`).
    run: Ino,
    write: bool,
}

impl Session {
    /// Keeps of a `Pulled` what the token's root reaches, in the mount's numbers. A change that
    /// says an inode is gone stays: it names nothing.
    fn confine_pulled(&self, pulled: Response) -> Response {
        let Some(root) = self.root else {
            return pulled;
        };
        let Response::Pulled {
            head_seq,
            lease,
            recall,
            changes,
            flush,
            recalled,
            held,
            usage,
            frozen,
            rules,
        } = pulled
        else {
            return pulled;
        };
        let table = self.disk.head().0;
        let changes = changes.map(|changes| {
            let kept = changes
                .into_iter()
                .filter(|change| change.node.is_none() || table.inside(change.ino, root));

            kept.map(|change| Changed {
                ino: self.outbound(change.ino),
                node: change.node.map(|node| self.node_out(node)),
                data: change.data,
                hidden: change.hidden,
            })
            .collect()
        });

        Response::Pulled {
            head_seq: head_seq,
            lease: lease,
            recall: recall,
            changes: changes,
            flush: flush,
            recalled: recalled.into_iter().map(|ino| self.outbound(ino)).collect(),
            held: held
                .into_iter()
                .filter(|ino| table.inside(*ino, root))
                .collect(),
            usage: usage,
            frozen: frozen,
            rules: rules,
        }
    }

    /// The inode the mount means by `ino`: its root inode is the token's root.
    fn inbound(&self, ino: Ino) -> Ino {
        inbound(self.root, ino)
    }

    /// A node as the mount numbers it.
    fn node_out(&self, mut node: Node) -> Node {
        node.attr.ino = self.outbound(node.attr.ino);
        if let Some(entries) = &mut node.entries {
            for (_, ino) in entries.iter_mut() {
                *ino = self.outbound(*ino);
            }
        }

        node
    }

    /// The number the mount knows `ino` by: the token's root is its root inode.
    fn outbound(&self, ino: Ino) -> Ino {
        match self.root {
            Some(root) if ino == root => ROOT_INO,
            _ => ino,
        }
    }

    /// True when the token may reach `ino`: always without a root, else when it is inside.
    fn reaches(&self, table: &Table, ino: Ino) -> bool {
        self.root.is_none_or(|root| table.inside(ino, root))
    }

    /// About what the answer to `request` takes until it is sent. Nothing for those that are small
    /// and for a pull, which carries what the server and the mount wait for each other with.
    fn answer_bytes(&self, request: &Incoming<'_>) -> usize {
        let table = || self.disk.head().0;
        let entries = |table: &Table, dir: Ino| {
            let entries = table.dir(self.inbound(dir));
            entries.map_or(0, |entries| entries.len())
        };
        let nodes = match request {
            Incoming::Read { ino, offset, len } => {
                let size = table().attr(self.inbound(*ino)).map(|attr| attr.size);
                let left = size.map_or(u64::MAX, |size| size.saturating_sub(*offset));
                return left.min((*len).into()) as usize;
            }
            Incoming::Tree => table().inodes.len(),
            Incoming::List { dir, .. } => entries(&table(), *dir).min(LIST_PAGE),
            Incoming::Nodes { inos } => {
                let table = table();
                let listed = inos.iter().filter(|(_, listed)| *listed);
                let listed: usize = listed.map(|(dir, _)| entries(&table, *dir)).sum();
                inos.len() + listed.min(answer_entries())
            }
            _ => 0,
        };

        nodes * NODE_BYTES
    }

    /// Waits for room in `pool` for `bytes`. The mount cannot say anything meanwhile, so `alive` is
    /// called and no deadline of its writer runs.
    async fn room(&self, pool: &Pool, bytes: usize, alive: impl Fn()) -> Option<Room> {
        let taking = pool.take(&self.disk.id, bytes);
        tokio::pin!(taking);
        loop {
            tokio::select! {
                room = &mut taking => return room,
                _ = tokio::time::sleep(STALL_POLL) => {
                    alive();
                    if self.write {
                        self.disk.stalled(&self.client_id, self.connection);
                    }
                }
            }
        }
    }

    /// Tells the disk that this writer is alive, and with `shipping` that it is sending a commit.
    fn touch(&self, shipping: bool) {
        if self.write {
            self.disk.touch(&self.client_id, self.connection, shipping);
        }
    }
}

impl Drop for Session {
    /// Gives up the place among the mounts and the writers however the connection ended.
    fn drop(&mut self) {
        if !self.reader {
            self.disk
                .leave(&self.client_id, self.connection, self.clean, self.write);
        }
    }
}

/// Accepts mount clients forever.
pub async fn serve(
    server: Arc<Server>,
    listener: TcpListener,
    tls: Option<TlsAcceptor>,
) -> anyhow::Result<()> {
    loop {
        let (stream, peer) = match listener.accept().await {
            Ok(accepted) => accepted,
            Err(error) => {
                eprintln!("file-system: accept failed: {error}");
                tokio::time::sleep(ACCEPT_RETRY).await;
                continue;
            }
        };
        let most = server.limits.max_handshakes_per_ip;
        let Some(admission) = Admission::enter(&server, peer.ip(), most) else {
            continue;
        };
        let (server, tls) = (server.clone(), tls.clone());
        tokio::spawn(async move {
            let _ = stream.set_nodelay(true);
            cut_stuck(&stream, &server.limits);
            match tls {
                Some(acceptor) => {
                    if let Ok(Ok(stream)) =
                        tokio::time::timeout(HELLO_TIMEOUT, acceptor.accept(stream)).await
                    {
                        talk(&server, stream, admission).await;
                    }
                }
                None => talk(&server, stream, admission).await,
            }
        });
    }
}

/// Connections that have not finished Hello: how many in all and from each peer address.
#[derive(Default)]
pub struct Handshakes {
    total: usize,
    by_peer: HashMap<IpAddr, usize>,
}

/// A connection's place among the server's connections, and among the handshakes until its
/// Hello is answered, or on the S3 and admin ports its first request is in. A connection over a
/// limit is dropped before anything is read from it.
pub(super) struct Admission {
    /// Counts up as connections come in, before anything about them can take time.
    connection: u64,
    handshaking: bool,
    peer: IpAddr,
    server: Arc<Server>,
}

impl Admission {
    /// None when the server is at one of its limits, or `peer` holds `most` handshakes.
    pub(super) fn enter(server: &Arc<Server>, peer: IpAddr, most: usize) -> Option<Admission> {
        let limits = &server.limits;
        if server.connections.fetch_add(1, Ordering::SeqCst) >= limits.max_connections {
            server.connections.fetch_sub(1, Ordering::SeqCst);
            return None;
        }
        let mut handshakes = server
            .handshakes
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        let from_peer = handshakes.by_peer.get(&peer).copied().unwrap_or(0);
        if handshakes.total >= limits.max_handshakes || from_peer >= most {
            drop(handshakes);
            server.connections.fetch_sub(1, Ordering::SeqCst);
            return None;
        }
        handshakes.total += 1;
        handshakes.by_peer.insert(peer, from_peer + 1);

        Some(Admission {
            connection: server.next_connection.fetch_add(1, Ordering::Relaxed),
            handshaking: true,
            peer: peer,
            server: server.clone(),
        })
    }

    /// The Hello is answered: the connection no longer counts as a handshake.
    pub(super) fn greeted(&mut self) {
        if !std::mem::take(&mut self.handshaking) {
            return;
        }
        let mut handshakes = self
            .server
            .handshakes
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        handshakes.total -= 1;
        let left = handshakes.by_peer.get(&self.peer).copied().unwrap_or(1) - 1;
        match left {
            0 => handshakes.by_peer.remove(&self.peer),
            left => handshakes.by_peer.insert(self.peer, left),
        };
    }
}

impl Drop for Admission {
    fn drop(&mut self) {
        self.greeted();
        self.server.connections.fetch_sub(1, Ordering::SeqCst);
    }
}

/// Has the kernel end a connection whose peer takes nothing of what it is sent for `STUCK_AFTER`, or
/// for `--idle-secs` when that is less, so no answer is held for a client that stopped reading.
pub(super) fn cut_stuck(stream: &TcpStream, limits: &Limits) {
    #[cfg(target_os = "linux")]
    {
        use std::os::fd::AsRawFd;
        let millis = limits.idle.min(STUCK_AFTER).as_millis() as libc::c_uint;
        let (name, size) = (libc::TCP_USER_TIMEOUT, size_of_val(&millis));
        // SAFETY: the kernel reads `size` bytes of `millis`, for a socket `stream` keeps open.
        unsafe {
            let value = (&raw const millis).cast();
            libc::setsockopt(
                stream.as_raw_fd(),
                libc::IPPROTO_TCP,
                name,
                value,
                size as u32,
            );
        }
    }
    #[cfg(not(target_os = "linux"))]
    let _ = (stream, limits);
}

/// Checks the token and client id of a new connection from `peer` and finds the disk it names.
/// Only a mount token issued after the disk's latest revocation, that lives no longer than
/// `--max-token-life`, from an address the disk allows, gets in; a one-use token only for the
/// mount that used it first. On a disk nobody may change the token is read-only. `identity` is the disk
/// a mount that comes back had.
async fn admit(
    server: &Server,
    token: &str,
    client_id: &str,
    peer: IpAddr,
    identity: Option<&str>,
) -> Result<(Arc<Disk>, Claims), Refusal> {
    let (disk, mut claims) = verify(server, token, client_id).await?;
    if identity.is_some_and(|identity| identity != disk.birth.identity) {
        return Err(Refusal::new(
            DISK_REPLACED,
            "the disk was deleted and made again: this is another disk",
        ));
    }
    // A workload identity is not for one disk, so it may be older than the disk.
    if crate::identity::parse(token).is_none() {
        not_older(&claims, &disk)?;
    }
    if revoked(&disk.revocations(), &claims) {
        let ended = claims.sub.as_ref();
        let ended = ended.is_some_and(|sub| disk.revocations().borrow().subs.contains(sub));
        // A session stays revoked; a revocation of the disk's tokens so far ends with a new one.
        let code = if ended {
            REVOKED_FOR_GOOD
        } else {
            libc::EACCES
        };
        return Err(Refusal::new(code, "mount token was revoked"));
    }
    let access = disk.access().borrow().clone();
    if !access.admits(peer, claims.anywhere) {
        return Err(Refusal::new(
            libc::EACCES,
            "the disk does not allow mounts from this address",
        ));
    }
    disk.ready()?;
    if claims.once {
        let sub = claims
            .sub
            .as_deref()
            .ok_or_else(|| Refusal::new(libc::EINVAL, "a one-use token needs a session (sub)"))?;
        disk.consume(sub, client_id, claims.exp).await?;
    }
    claims.write &= !access.immutable && !disk.keyless();

    Ok((disk, claims))
}

/// Refuses a mount token that was for an earlier disk of this id.
fn not_older(claims: &Claims, disk: &Disk) -> Result<(), Refusal> {
    match claims.iat_ms < disk.birth.tokens_from {
        true => Err(Refusal::new(
            libc::EACCES,
            "the mount token is from before this disk was made",
        )),
        false => Ok(()),
    }
}

/// True for a client id a mount may say: 1 to `MAX_CLIENT_ID_BYTES` of `A-Z a-z 0-9 . _ -`.
fn is_client_id(client_id: &str) -> bool {
    !client_id.is_empty()
        && client_id.len() <= MAX_CLIENT_ID_BYTES
        && client_id
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'.' | b'_' | b'-'))
}

/// True when the disk no longer lets a connection from `peer` with `claims` in: it ends now.
fn shut_out(access: &watch::Receiver<Arc<Access>>, claims: &Claims, peer: IpAddr) -> bool {
    !access.borrow().admits(peer, claims.anywhere)
}

/// Answers `RevokeSelf`: revokes the session of a valid mount token, its own and no other.
/// Returns the session.
async fn revoke_self(server: &Server, token: &str) -> Result<String, Refusal> {
    let (disk, claims) = verify(server, token, "revoke-self").await?;
    let sub = claims
        .sub
        .as_deref()
        .ok_or_else(|| Refusal::new(libc::EINVAL, "the token names no session"))?;
    not_older(&claims, &disk)?;
    disk.revoke(None, Some(sub)).await?;

    Ok(sub.to_string())
}

/// Checks a mount token and a client id, and finds the disk the token names, whatever the
/// disk revoked.
async fn verify(
    server: &Server,
    token: &str,
    client_id: &str,
) -> Result<(Arc<Disk>, Claims), Refusal> {
    if let Some(credential) = crate::identity::parse(token) {
        return verify_identity(server, credential, client_id).await;
    }
    let secrets: Vec<&[u8]> = server
        .token_secrets
        .iter()
        .map(|secret| secret.as_slice())
        .collect();
    let claims = verify_token(&secrets, token)
        .ok()
        .filter(|claims| claims.aud == Audience::Mount)
        .ok_or_else(|| Refusal::new(libc::EACCES, "mount token was refused"))?;
    if claims.exp.saturating_sub(claims.iat_ms / 1000) > server.shared.max_token_life {
        return Err(Refusal::new(
            libc::EACCES,
            "mount token lives longer than this server allows (--max-token-life)",
        ));
    }
    let bad_sub = claims.sub.as_deref().is_some_and(|sub| !is_sub(sub));
    if !is_disk_id(&claims.disk) || !is_client_id(client_id) || bad_sub {
        return Err(Refusal::new(
            libc::EINVAL,
            "bad disk id, client id or session",
        ));
    }
    let Some(disk) = server.disk(&claims.disk).await? else {
        // Looked for once more, as an undelete may have come between the two looks.
        let trashed = server.trash_of(&claims.disk);
        return Err(match trashed {
            Some(kept) if kept.purging => Refusal::new(
                DISK_TRASHED,
                "the workspace was deleted and is being purged",
            ),
            Some(_) => Refusal::new(
                DISK_TRASHED,
                "the workspace was deleted and is in the trash",
            ),
            None if server.open_disk(&claims.disk).await?.is_none() => {
                Refusal::new(DISK_GONE, "no such disk")
            }
            None => Refusal::new(libc::EAGAIN, "the disk was just undeleted, try again"),
        });
    };

    Ok((disk, claims))
}

/// Checks a workload identity against the principals its disk trusts and turns it into the
/// claims of a mount token that lives no longer than `--max-token-life`.
async fn verify_identity(
    server: &Server,
    credential: Credential,
    client_id: &str,
) -> Result<(Arc<Disk>, Claims), Refusal> {
    let disk_id = match &credential {
        Credential::Oidc { disk, .. } | Credential::Aws { disk, .. } => disk.clone(),
    };
    if !is_disk_id(&disk_id) || !is_client_id(client_id) {
        return Err(Refusal::new(libc::EINVAL, "bad disk id or client id"));
    }
    let disk = server
        .known_disk(&disk_id)
        .await?
        .ok_or_else(|| Refusal::new(libc::ENOENT, "no such disk"))?;
    let principals = disk.access().borrow().principals.clone();
    let now = unix_now();
    let mut claims = match &credential {
        Credential::Oidc { jwt, .. } => identity::admit_oidc(&principals, &disk_id, jwt, now)?,
        Credential::Aws { request, .. } => {
            identity::admit_aws(&principals, &server.sts, &disk_id, request, now).await?
        }
    };
    claims.exp = claims
        .exp
        .min(now.saturating_add(server.shared.max_token_life));

    Ok((disk, claims))
}

/// Answers one request of a session.
async fn answer(session: &Session, request: Incoming<'_>) -> Result<Response, Refusal> {
    match request {
        Incoming::Bye
        | Incoming::Hello { .. }
        | Incoming::Watch { .. }
        | Incoming::RevokeSelf { .. }
        | Incoming::Reader { .. } => Err(Refusal::new(libc::EPROTO, "unexpected frame")),
        _ if session.reader && !matches!(request, Incoming::Read { .. }) => {
            Err(Refusal::new(libc::EPROTO, "a reader connection only reads"))
        }
        Incoming::Commit { id: 0, .. }
        | Incoming::CommitEach { id: 0, .. }
        | Incoming::Replace { id: 0, .. } => {
            Err(Refusal::new(libc::EINVAL, "commit ids start at 1"))
        }
        Incoming::Commit { .. } | Incoming::CommitEach { .. } | Incoming::Replace { .. }
            if !session.write =>
        {
            Err(Refusal::new(libc::EROFS, "this mount is read-only"))
        }
        Incoming::Commit {
            id,
            seen,
            ops,
            durable,
        } => {
            let origin = Some((session.client_id.as_str(), id));
            let mut lost = Vec::new();
            let committed = block_in_place(|| {
                session
                    .disk
                    .commit(durable, origin, Some(seen), |leases, table| {
                        if !leases.writes(&session.client_id, session.connection) {
                            return Err(lost_place());
                        }
                        let whole = leases.whole() == Some(session.client_id.as_str());
                        let mut ops = ops;
                        if let Some(root) = session.root {
                            confine(root, table, &mut ops)?;
                        }
                        lost = edited_away(&ops, |ino| {
                            !table.inodes.contains_key(&ino)
                                && leases.edited_without(ino, &session.client_id, seen)
                        });
                        let (ops, data) = log_ops(ops, table, !whole);

                        Ok(Change::Ops(ops, data))
                    })
            })?;

            let out = |inos: Vec<Ino>| inos.into_iter().map(|ino| session.outbound(ino)).collect();

            Ok(Response::Committed {
                seq: committed.seq,
                created: out(committed.created),
                delegated: out(committed.delegated),
                inos: committed.inos,
                lost: lost,
            })
        }
        Incoming::CommitEach { ops, was, .. }
            if ops.len() > MAX_EACH_OPS || ops.len() != was.len() =>
        {
            Err(Refusal::new(
                libc::EINVAL,
                "too many changes to take one by one, or not what each was made on",
            ))
        }
        Incoming::CommitEach {
            id,
            seen,
            ops,
            was,
            short,
        } => {
            if super::standing_fault("refuse-each") {
                return Err(Refusal::new(libc::EINVAL, "refused for a test"));
            }
            let origin = (session.client_id.as_str(), id);
            let root = session.root;
            let short = short.into_iter().map(|ino| inbound(root, ino)).collect();
            let mut taken = Taken::default();
            let mut lost = Vec::new();
            let committed = block_in_place(|| {
                session
                    .disk
                    .commit_each(origin, seen, |leases, table, room| {
                        if !leases.writes(&session.client_id, session.connection) {
                            return Err(lost_place());
                        }
                        if room.resent {
                            taken = each::taken_before(&ops, short);
                            return Ok(Change::Ops(Vec::new(), Vec::new()));
                        }
                        let shared = leases.whole() != Some(session.client_id.as_str());
                        lost = edited_away(&ops, |ino| {
                            let ino = inbound(root, ino);
                            !table.inodes.contains_key(&ino)
                                && leases.edited_without(ino, &session.client_id, seen)
                        });
                        taken = each::take(ops, &was, short, table, room, (root, shared));
                        let (ops, data) = log_ops(std::mem::take(&mut taken.ops), table, shared);

                        Ok(Change::Ops(ops, data))
                    })
            })?;
            let short = taken.short.into_iter();

            Ok(Response::CommittedEach {
                seq: committed.seq,
                refused: taken.refused,
                short: short.map(|ino| session.outbound(ino)).collect(),
                lost: lost,
            })
        }
        Incoming::Pull {
            since,
            release,
            flushed,
            released,
            holding,
            rules,
        } => Ok(block_in_place(|| {
            let (client_id, connection) = (&session.client_id, session.connection);
            let disk = &session.disk;
            let into = |inos: Vec<Ino>| -> Vec<Ino> {
                inos.into_iter().map(|ino| session.inbound(ino)).collect()
            };
            let (released, holding) = (into(released), into(holding));
            let pulled = disk.pull(
                (client_id, connection),
                since,
                release,
                flushed,
                (&released, &holding),
                (session.root, &rules),
            );

            session.confine_pulled(pulled)
        })),
        Incoming::Read { len, .. } if len > MAX_READ_BYTES => {
            Err(Refusal::new(libc::E2BIG, "read is larger than the limit"))
        }
        Incoming::Read { ino, offset, len } => {
            let ino = session.inbound(ino);
            if session.root.is_some() && !session.reaches(&session.disk.head().0, ino) {
                return Err(outside());
            }

            Ok(Response::Data {
                data: session.disk.read(ino, offset, len as u64).await?,
            })
        }
        Incoming::Tree => {
            let (table, head_seq, restored) = session.disk.tree();

            let nodes = block_in_place(|| table.nodes());
            let nodes = nodes
                .into_iter()
                .filter(|node| session.reaches(&table, node.attr.ino))
                .map(|node| session.node_out(node))
                .collect();

            Ok(Response::Tree {
                head_seq: head_seq,
                restored: restored,
                nodes: nodes,
            })
        }
        Incoming::Nodes { inos } if inos.len() > MAX_NODES => {
            Err(Refusal::new(libc::E2BIG, "too many inodes in one request"))
        }
        Incoming::Nodes { inos } => {
            let inos: Vec<(Ino, bool)> = inos
                .into_iter()
                .map(|(ino, entries)| (session.inbound(ino), entries))
                .collect();
            let listed = inos.iter().filter(|(_, entries)| *entries);
            let disk = &session.disk;
            disk.note_listed(&session.client_id, listed.map(|(ino, _)| *ino));
            let (table, head_seq, restored) = disk.tree();
            let mut budget = answer_entries();
            let nodes = block_in_place(|| {
                let nodes = inos.iter();

                nodes
                    .map(|(ino, entries)| match session.reaches(&table, *ino) {
                        true => table.node(*ino, entries.then_some(&mut budget)),
                        false => None,
                    })
                    .map(|node| node.map(|node| session.node_out(node)))
                    .collect()
            });

            Ok(Response::Nodes {
                head_seq: head_seq,
                restored: restored,
                nodes: nodes,
            })
        }
        Incoming::List { dir, after } => {
            let dir = session.inbound(dir);
            let disk = &session.disk;
            let (table, head_seq, restored) = disk.tree();
            if !session.reaches(&table, dir) {
                return Err(outside());
            }
            disk.note_listed(&session.client_id, std::iter::once(dir));
            let page = block_in_place(|| table.page(dir, after.as_deref(), LIST_PAGE))?;
            let mut attr = page.dir;
            attr.ino = session.outbound(attr.ino);
            let entries = page.entries.into_iter();

            Ok(Response::Listed {
                head_seq: head_seq,
                restored: restored,
                dir: attr,
                entries: entries
                    .map(|(name, node)| (name, session.node_out(node)))
                    .collect(),
                next: page.next,
            })
        }
        Incoming::Xattrs { ino } => {
            let ino = session.inbound(ino);
            let (table, ..) = session.disk.tree();
            let xattrs = match session.reaches(&table, ino) {
                true => table.xattrs(ino),
                false => None,
            };
            let xattrs = xattrs.ok_or_else(|| Refusal::new(libc::ENOENT, "no such inode"))?;

            Ok(Response::Xattrs { xattrs: xattrs })
        }
        Incoming::Lock {
            ino,
            owner,
            lock,
            test,
        } => {
            if ![libc::F_RDLCK, libc::F_WRLCK, libc::F_UNLCK].contains(&lock.typ) {
                return Err(Refusal::new(libc::EINVAL, "unknown lock type"));
            }
            if lock.typ == libc::F_WRLCK && !test && !session.write {
                return Err(Refusal::new(
                    libc::EROFS,
                    "a read-only mount takes no write locks",
                ));
            }
            let ino = session.inbound(ino);
            let (table, ..) = session.disk.tree();
            if !session.reaches(&table, ino) || table.attr(ino).is_none() {
                return Err(Refusal::new(libc::ENOENT, "no such inode"));
            }
            let held = Held {
                client: session.client_id.clone(),
                owner: owner,
                start: lock.start,
                end: lock.end.max(lock.start),
                typ: lock.typ,
                pid: lock.pid,
            };
            let (head_seq, conflict) = session.disk.file_lock(ino, held, test)?;
            let client = &session.client_id;
            let conflict = conflict.map(|held| FileLock {
                start: held.start,
                end: held.end,
                typ: held.typ,
                pid: if held.client == *client { held.pid } else { 0 },
            });

            Ok(Response::Lock {
                head_seq: head_seq,
                conflict: conflict,
            })
        }
        Incoming::Replace {
            id,
            seen,
            parent,
            name,
            new_parent,
            new_name,
            ino,
            ctime_ns,
        } => {
            let (disk, holder) = (&session.disk, Some(session.client_id.as_str()));
            let origin = Some((session.client_id.as_str(), id));
            let dir = session.inbound(new_parent);
            let unchanged = |table: &Table| match table.dir(dir)?.get(&new_name) == Some(&ino)
                && table
                    .inodes
                    .get(&ino)
                    .is_some_and(|inode| inode.ctime_ns == ctime_ns)
            {
                true => Ok(()),
                false => Err(Refusal::new(
                    libc::ECANCELED,
                    "the file changed since that version",
                )),
            };
            if !session.reaches(&disk.head().0, dir) {
                return Err(outside());
            }
            if let Err(refusal) = unchanged(&disk.head().0) {
                disk.unhold(ino, holder);
                return Err(refusal);
            }
            let client = &session.client_id;
            let hold = || disk.hold(ino, holder);
            disk.settle_soon(
                client,
                hold,
                |held| matches!(held, Err(refusal) if refusal.code == libc::EAGAIN),
            )
            .await?;
            let committed = block_in_place(|| {
                session
                    .disk
                    .commit(true, origin, Some(seen), |leases, table| {
                        if !leases.writes(&session.client_id, session.connection) {
                            return Err(lost_place());
                        }
                        let mut ops = [IncomingOp::Rename {
                            parent: parent,
                            name: name,
                            new_parent: new_parent,
                            new_name: new_name.clone(),
                        }];
                        if let Some(root) = session.root {
                            confine(root, table, &mut ops)?;
                        }
                        unchanged(table)?;
                        if !leases.settled(ino, holder, std::time::Instant::now()) {
                            return Err(unsettled());
                        }
                        let (ops, data) = log_ops(ops.into(), table, false);

                        Ok(Change::Ops(ops, data))
                    })
            });
            if !matches!(&committed, Err(refusal) if refusal.code == libc::EAGAIN) {
                disk.unhold(ino, holder);
            }
            let committed = committed?;

            Ok(Response::Committed {
                seq: committed.seq,
                created: Vec::new(),
                delegated: Vec::new(),
                inos: None,
                lost: Vec::new(),
            })
        }
        Incoming::Version { ino, flush } => {
            let ino = session.inbound(ino);
            let disk = &session.disk;
            if session.write && session.reaches(&disk.head().0, ino) {
                let client = &session.client_id;
                let asked = AtomicU64::new(flush);
                let settle = || {
                    let waiting = disk.settle_others(asked.load(Ordering::Relaxed), client)?;
                    asked.store(waiting.unwrap_or_default(), Ordering::Relaxed);
                    Ok(waiting)
                };
                let settled =
                    disk.settle_soon(client, settle, |waiting| matches!(waiting, Ok(Some(_))));
                if let Some(flush) = settled.await? {
                    return Ok(Response::Flushing { flush: flush });
                }
            }
            let (table, head_seq, restored) = disk.tree();
            let node = match session.reaches(&table, ino) {
                true => table.node(ino, None),
                false => None,
            };

            Ok(Response::Nodes {
                head_seq: head_seq,
                restored: restored,
                nodes: vec![node.map(|node| session.node_out(node))],
            })
        }
        Incoming::Usage => Ok(Response::Usage(session.disk.usage())),
    }
}

fn decode<'a>(frame: &'a [u8]) -> io::Result<Incoming<'a>> {
    bincode::deserialize(frame).map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error))
}

/// What a frame of `length` bytes takes once decoded, from its first `COMMIT_START` bytes: the
/// number of its ops says it for a commit, and anything else is lists of numbers.
fn decoded_bytes(length: usize, start: &[u8]) -> usize {
    match bincode::deserialize::<(u32, u64, u64, u64)>(start) {
        Ok((COMMIT | COMMIT_EACH, _, _, ops)) => (ops as usize)
            .saturating_mul(OP_BYTES)
            .saturating_add(length),
        _ => 2 * length,
    }
}

/// The files `ops` write data to that `edited` says another writer replaced meanwhile. Not those they
/// make.
fn edited_away(ops: &[IncomingOp<'_>], edited: impl Fn(Ino) -> bool) -> Vec<Ino> {
    let written = ops.iter().filter_map(|op| match op {
        IncomingOp::Write { ino, .. } | IncomingOp::Append { ino, .. } => Some(*ino),
        _ => None,
    });
    let mut written: HashSet<Ino> = written.collect();
    for op in ops {
        if let IncomingOp::Create { ino, .. } = op {
            written.remove(ino);
        }
    }

    written.into_iter().filter(|ino| edited(*ino)).collect()
}

/// Tells a client that its token expired and closes the connection, as far as the client lets
/// that happen within `UNASKED_WRITE_TIMEOUT`.
async fn expire(stream: &mut (impl AsyncWrite + Unpin)) {
    let expired = refused(Refusal::new(libc::EKEYEXPIRED, "the mount token expired"));
    let goodbye = async {
        write_frame(stream, &expired).await?;
        stream.shutdown().await
    };
    let _ = tokio::time::timeout(UNASKED_WRITE_TIMEOUT, goodbye).await;
}

/// Checks the `Hello` of a new connection and hands out its lease. A new writer waits here
/// while the holder of the whole lease shares it. A read-only connection is known by its client
/// id under `ro:`, so its pulls and goodbye never touch the removed files a writer holds. A
/// `Reader` connection only reads: it is no mount of its own and joins no lease.
async fn greet(
    server: &Server,
    hello: Incoming<'_>,
    version: Option<&str>,
    (peer, connection): (IpAddr, u64),
) -> Result<Session, Refusal> {
    check_version(server, version)?;
    let (token, client_id, identity, resume_at, delegated, mode, rules, run) = match hello {
        Incoming::Hello {
            token,
            client_id,
            identity,
            resume_at,
            delegated,
            mode,
            rules,
            run,
        } => (
            token, client_id, identity, resume_at, delegated, mode, rules, run,
        ),
        Incoming::Reader {
            token,
            client_id,
            identity,
        } => {
            let from = (peer, connection);
            return greet_reader(server, &token, &client_id, from, identity.as_deref()).await;
        }
        _ => return Err(Refusal::new(libc::EPROTO, "the first frame must be Hello")),
    };
    let (disk, mut claims) = admit(server, &token, &client_id, peer, identity.as_deref()).await?;
    claims.write &= mode != WriteMode::ReadOnly;
    let root = confined_root(&disk, &claims)?;
    let delegated: Vec<Ino> = delegated.iter().map(|ino| inbound(root, *ino)).collect();
    let client_id = client_key(&claims, &client_id);
    let io = Arc::new(Io::default());
    let mount = Mount {
        address: peer.to_string(),
        client: match claims.write {
            true => client_id.clone(),
            false => format!("ro:{client_id}"),
        },
        connected_at: unix_now(),
        io: io.clone(),
        sub: claims.sub.clone(),
        write: claims.write,
    };
    let slot = disk
        .connect(
            server.limits.max_disk_connections,
            Some((connection, mount)),
        )
        .ok_or_else(|| Refusal::new(libc::EBUSY, "the disk has too many connections"))?;
    let (lease, client_id) = match claims.write {
        true => {
            let lease = disk
                .join(
                    &client_id,
                    connection,
                    resume_at,
                    &delegated,
                    mode,
                    (root, &rules),
                )
                .await?;
            (lease, client_id)
        }
        false => (Lease::ReadOnly, format!("ro:{client_id}")),
    };
    disk.arrive(&client_id);
    let note = match disk.keyless() {
        true if mode != WriteMode::ReadOnly => Some(KEYLESS.to_string()),
        _ => (claims.write && lease == Lease::ReadOnly && disk.exclusive().is_some()).then(|| {
            "another mount holds this disk exclusively: this mount is read-only".to_string()
        }),
    };

    Ok(Session {
        _slot: slot,
        clean: false,
        note: note,
        io: io,
        client_id: client_id,
        connection: connection,
        disk: disk,
        ends_at: token_deadline(claims.exp),
        lease: lease,
        reader: false,
        root: root,
        run: run,
        write: claims.write,
        claims: claims,
    })
}

/// Admits an extra connection that only reads for a mount (`Request::Reader`).
async fn greet_reader(
    server: &Server,
    token: &str,
    client_id: &str,
    (peer, connection): (IpAddr, u64),
    identity: Option<&str>,
) -> Result<Session, Refusal> {
    let (disk, claims) = admit(server, token, client_id, peer, identity).await?;
    let root = confined_root(&disk, &claims)?;
    let slot = disk
        .connect(server.limits.max_disk_connections, None)
        .ok_or_else(|| Refusal::new(libc::EBUSY, "the disk has too many connections"))?;

    Ok(Session {
        note: None,
        _slot: slot,
        clean: false,
        io: Arc::new(Io::default()),
        client_id: format!("read:{}", client_key(&claims, client_id)),
        connection: connection,
        disk: disk,
        ends_at: token_deadline(claims.exp),
        lease: Lease::ReadOnly,
        reader: true,
        root: root,
        run: 0,
        write: false,
        claims: claims,
    })
}

/// Refuses a client older than `--min-client-version`, or one that does not say its version
/// while the server asks for one.
fn check_version(server: &Server, version: Option<&str>) -> Result<(), Refusal> {
    let Some(min) = server.client_versions.min else {
        return Ok(());
    };
    if version
        .and_then(parse_version)
        .is_some_and(|version| version >= min)
    {
        return Ok(());
    }
    let [major, minor, patch] = min;

    Err(Refusal::new(
        libc::EPROTO,
        &format!(
            "this version of the file-system client ({}) is no longer supported: upgrade to \
             {major}.{minor}.{patch} or newer",
            version.unwrap_or("unknown")
        ),
    ))
}

/// The request in the first frame of a connection, `proto::Greeting`, and its version behind it.
/// Refuses a client of another protocol revision. One from before there were any is told that its
/// session is revoked, the only word it takes for an end: it would answer its programs ok for ever.
fn greeting(frame: &[u8]) -> Result<&[u8], Refusal> {
    let word = |at: usize| Some(u32::from_le_bytes(*frame.get(at..)?.first_chunk()?));
    let (theirs, known) = match (word(0), word(4)) {
        (Some(GREETING), Some(PROTOCOL)) => return Ok(&frame[8..]),
        (Some(GREETING), Some(theirs)) => (theirs, true),
        (Some(variant), _) if variant <= COMMIT_EACH => (1, false),
        _ => return Err(Refusal::new(libc::EPROTO, BAD_FRAME)),
    };
    let todo = match theirs < PROTOCOL {
        true => format!("unmount and mount again with file-system {VERSION}"),
        false => "upgrade the server".to_string(),
    };

    Err(Refusal::new(
        if known {
            libc::EPROTO
        } else {
            REVOKED_FOR_GOOD
        },
        &format!(
            "this mount speaks protocol {theirs} and the server, file-system {VERSION}, protocol {PROTOCOL}: {todo}"
        ),
    ))
}

/// The version a mount sent after the request in its `Greeting`.
fn client_version(frame: &[u8]) -> Option<String> {
    bincode::deserialize::<(Incoming, String)>(frame)
        .ok()
        .map(|(_, version)| version)
}

/// The warning a client older than `--warn-client-version` gets with its `Welcome`.
fn deprecated(server: &Server, version: Option<&str>) -> Option<String> {
    let warn = server.client_versions.warn?;
    if version
        .and_then(parse_version)
        .is_some_and(|version| version >= warn)
    {
        return None;
    }
    let [major, minor, patch] = warn;

    Some(format!(
        "this version of the file-system client ({}) is deprecated and will stop mounting: upgrade \
         to {major}.{minor}.{patch} or newer",
        version.unwrap_or("unknown")
    ))
}

/// Maps the inodes of a confined session's ops to the disk's and refuses the commit when one
/// reaches outside `root`: a directory changed must be inside, and so must a file written,
/// linked or changed. An inode made earlier in the commit, or one that does not exist, which
/// the commit then cannot change, passes. `..` at the root names the root itself, on the mount.
pub(super) fn confine(root: Ino, table: &Table, ops: &mut [IncomingOp<'_>]) -> Result<(), Refusal> {
    let mut made = HashSet::new();
    for op in ops.iter_mut() {
        let named: Vec<&mut Ino> = match op {
            IncomingOp::Create { parent, .. } | IncomingOp::Unlink { parent, .. } => vec![parent],
            IncomingOp::Link { parent, ino, .. } => vec![parent, ino],
            IncomingOp::Rename {
                parent, new_parent, ..
            }
            | IncomingOp::Exchange {
                parent, new_parent, ..
            } => vec![parent, new_parent],
            IncomingOp::SetAttr { ino, .. }
            | IncomingOp::Accessed { ino, .. }
            | IncomingOp::Write { ino, .. }
            | IncomingOp::Append { ino, .. }
            | IncomingOp::SetXattr { ino, .. }
            | IncomingOp::RemoveXattr { ino, .. } => vec![ino],
            IncomingOp::Numbers => Vec::new(),
        };
        for ino in named {
            *ino = inbound(Some(root), *ino);
            let reached =
                !table.inodes.contains_key(ino) || made.contains(ino) || table.inside(*ino, root);
            if !reached {
                return Err(Refusal::new(libc::EACCES, "outside the token's root"));
            }
        }
        if let IncomingOp::Create { ino, .. } = op
            && *ino != 0
        {
            made.insert(*ino);
        }
    }

    Ok(())
}

/// The directory a token is confined to, from `Claims::root`: None for the whole disk. The
/// path must name a directory; `.`, `..` and empty names are refused.
fn confined_root(disk: &Disk, claims: &Claims) -> Result<Option<Ino>, Refusal> {
    let Some(path) = &claims.root else {
        return Ok(None);
    };
    if !path.starts_with('/') {
        return Err(Refusal::new(
            libc::EINVAL,
            "a token's root is an absolute path",
        ));
    }
    let names = components(path)?;
    if names.is_empty() {
        return Ok(None);
    }
    let table = disk.head().0;
    let root = table.resolve(&names)?;
    table.dir(root)?;

    Ok(Some(root))
}

/// The inode a mount confined to `root` means by `ino`: its root inode is `root`.
pub(super) fn inbound(root: Option<Ino>, ino: Ino) -> Ino {
    match root {
        Some(root) if ino == ROOT_INO => root,
        _ => ino,
    }
}

/// What a mount that is no longer among the writers gets for a commit.
fn lost_place() -> Refusal {
    Refusal::new(libc::ESTALE, "this connection lost its write lease")
}

/// What a confined session gets for anything outside its root: as if it did not exist.
fn outside() -> Refusal {
    Refusal::new(libc::ENOENT, "outside the token's root")
}

/// Turns wire ops into log ops and the list of their write data, in order. `shared` is the
/// table when the commit comes from a shared writer: data and file times it kept back for an
/// inode that another client has deleted meanwhile are dropped, not refused. An inode the
/// commit itself makes, inside a delegation, is not gone.
pub(super) fn log_ops<'a>(
    ops: Vec<IncomingOp<'a>>,
    table: &Table,
    shared: bool,
) -> (Vec<LogOp>, Vec<&'a [u8]>) {
    let shared = shared.then_some(table);
    let mut data = Vec::new();
    let mut total = 0u64;
    let mut sizes: HashMap<Ino, u64> = HashMap::new();
    let size_of = |sizes: &mut HashMap<Ino, u64>, ino: Ino| -> u64 {
        *sizes
            .entry(ino)
            .or_insert_with(|| match table.inodes.get(&ino) {
                Some(Inode {
                    body: Body::File { size, .. },
                    ..
                }) => *size,
                _ => 0,
            })
    };
    let made: HashSet<Ino> = ops
        .iter()
        .filter_map(|op| match op {
            IncomingOp::Create { ino, .. } if shared.is_some() => Some(*ino),
            _ => None,
        })
        .collect();
    let gone = |ino: &Ino| {
        shared.is_some_and(|table| !table.inodes.contains_key(ino) && !made.contains(ino))
    };
    let ops = ops
        .into_iter()
        .filter(|op| match op {
            IncomingOp::Write { ino, .. }
            | IncomingOp::Append { ino, .. }
            | IncomingOp::Accessed { ino, .. } => !gone(ino),
            IncomingOp::SetAttr {
                ino,
                mode: None,
                uid: None,
                gid: None,
                size: None,
                ..
            } => !gone(ino),
            _ => true,
        })
        .map(|op| match op {
            IncomingOp::Create {
                parent,
                name,
                ino,
                kind,
                mode,
                uid,
                gid,
                target,
                mtime_ns,
            } => LogOp::Change(Op::Create {
                parent: parent,
                name: name,
                ino: ino,
                kind: kind,
                mode: mode,
                uid: uid,
                gid: gid,
                target: target,
                mtime_ns: mtime_ns,
            }),
            IncomingOp::Link { parent, name, ino } => LogOp::Change(Op::Link {
                parent: parent,
                name: name,
                ino: ino,
            }),
            IncomingOp::Rename {
                parent,
                name,
                new_parent,
                new_name,
            } => LogOp::Change(Op::Rename {
                parent: parent,
                name: name,
                new_parent: new_parent,
                new_name: new_name,
            }),
            IncomingOp::Exchange {
                parent,
                name,
                new_parent,
                new_name,
            } => LogOp::Change(Op::Exchange {
                parent: parent,
                name: name,
                new_parent: new_parent,
                new_name: new_name,
            }),
            IncomingOp::SetXattr {
                ino,
                name,
                value,
                flags,
            } => LogOp::Change(Op::SetXattr {
                ino: ino,
                name: name,
                value: value.to_vec(),
                flags: flags,
            }),
            IncomingOp::RemoveXattr { ino, name } => LogOp::Change(Op::RemoveXattr {
                ino: ino,
                name: name,
            }),
            IncomingOp::Numbers => LogOp::Reserve {
                first: 0,
                count: INO_POOL,
            },
            IncomingOp::SetAttr {
                ino,
                mode,
                uid,
                gid,
                size,
                atime_ns,
                mtime_ns,
            } => {
                if let Some(size) = size {
                    sizes.insert(ino, size);
                }
                LogOp::Change(Op::SetAttr {
                    ino: ino,
                    mode: mode,
                    uid: uid,
                    gid: gid,
                    size: size,
                    atime_ns: atime_ns,
                    mtime_ns: mtime_ns,
                })
            }
            IncomingOp::Accessed { ino, atime_ns } => LogOp::Change(Op::Accessed {
                ino: ino,
                atime_ns: atime_ns,
            }),
            IncomingOp::Unlink { parent, name } => LogOp::Change(Op::Unlink {
                parent: parent,
                name: name,
            }),
            IncomingOp::Write {
                ino,
                offset,
                data: bytes,
            } => {
                let end = offset.saturating_add(bytes.len() as u64);
                let size = size_of(&mut sizes, ino).max(end);
                sizes.insert(ino, size);
                let op = LogOp::Write {
                    ino: ino,
                    offset: offset,
                    data_offset: total,
                    len: bytes.len() as u64,
                };
                total += bytes.len() as u64;
                data.push(bytes);
                op
            }
            IncomingOp::Append { ino, data: bytes } => {
                let offset = size_of(&mut sizes, ino);
                sizes.insert(ino, offset.saturating_add(bytes.len() as u64));
                let op = LogOp::Write {
                    ino: ino,
                    offset: offset,
                    data_offset: total,
                    len: bytes.len() as u64,
                };
                total += bytes.len() as u64;
                data.push(bytes);
                op
            }
        })
        .collect();

    (ops, data)
}

/// Reads on until `frame` holds its first `length` bytes, for as long as they keep `pace`. `alive`
/// is called whenever bytes arrive, so a slow large frame is not silence.
async fn read_frame(
    stream: &mut (impl AsyncRead + Unpin),
    length: usize,
    frame: &mut Vec<u8>,
    pace: &mut Pace,
    alive: impl Fn(),
) -> io::Result<()> {
    frame.reserve_exact(length.saturating_sub(frame.len()));
    while frame.len() < length {
        let left = (length - frame.len()) as u64;
        let mut rest = (&mut *stream).take(left);
        let read = pace.wait(rest.read_buf(frame)).await;
        match read.ok_or(io::ErrorKind::TimedOut)?? {
            0 => return Err(io::ErrorKind::UnexpectedEof.into()),
            read => pace.brought(read),
        }
        alive();
    }

    Ok(())
}

/// Reads the length of the next frame, at most `limit`. None when the peer closed between frames.
async fn read_length(
    stream: &mut (impl AsyncRead + Unpin),
    limit: usize,
) -> io::Result<Option<usize>> {
    let mut length = [0u8; 4];
    match stream.read_exact(&mut length).await {
        Err(error) if error.kind() == io::ErrorKind::UnexpectedEof => return Ok(None),
        other => other?,
    };
    let length = u32::from_le_bytes(length) as usize;
    if length > limit {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "frame is over the limit",
        ));
    }

    Ok(Some(length))
}

fn refused(refusal: Refusal) -> Response {
    Response::Error {
        code: refusal.code,
        message: refusal.message,
    }
}

/// Runs one connection from `Hello` to the end. The buffer of a small frame is reused; that of a
/// large one goes with its room in the server's budget.
async fn talk(
    server: &Server,
    mut stream: impl AsyncRead + AsyncWrite + Unpin,
    mut admission: Admission,
) {
    let mut frame = Vec::new();
    let hello = async {
        let length = read_length(&mut stream, HELLO_BYTES).await?;
        let length = length.ok_or(io::ErrorKind::UnexpectedEof)?;
        let mut pace = Pace::new(HELLO_TIMEOUT);
        read_frame(&mut stream, length, &mut frame, &mut pace, || {}).await
    };
    let Ok(Ok(())) = tokio::time::timeout(HELLO_TIMEOUT, hello).await else {
        return;
    };
    let hello = match greeting(&frame) {
        Ok(hello) => hello,
        Err(refusal) => {
            admission.greeted();
            let _ = write_frame(&mut stream, &refused(refusal)).await;
            return;
        }
    };
    let greeted = match decode(hello) {
        Ok(Incoming::Watch { token, client_id }) => {
            return watch(server, stream, &token, &client_id, admission).await;
        }
        Ok(Incoming::RevokeSelf { token }) => {
            let revoked = revoke_self(server, &token).await;
            admission.greeted();
            let answer = revoked.map_or_else(refused, |sub| Response::Revoked { sub: sub });
            let _ = write_frame(&mut stream, &answer).await;
            return;
        }
        Ok(request) => {
            greet(
                server,
                request,
                client_version(hello).as_deref(),
                (admission.peer, admission.connection),
            )
            .await
        }
        Err(_) => Err(Refusal::new(libc::EPROTO, BAD_FRAME)),
    };
    admission.greeted();
    let mut session = match greeted {
        Ok(session) => session,
        Err(refusal) => {
            let _ = write_frame(&mut stream, &refused(refusal)).await;
            return;
        }
    };
    let (table, head_seq) = session.disk.head();
    let welcome = Response::Welcome {
        disk: session.disk.id.clone(),
        identity: session.disk.birth.identity.clone(),
        lease: session.lease,
        next_ino: table.next_ino,
        head_seq: head_seq,
        last_commit: session.disk.last_commit(&session.client_id),
        opened: session.disk.opened(session.run),
        usage: session.disk.usage(),
        frozen: session.disk.immutable(),
        rules: session.disk.rules(&table, session.root),
    };
    let warnings = [
        session.note.clone(),
        deprecated(server, client_version(hello).as_deref()),
    ];
    let warnings: Vec<String> = warnings.into_iter().flatten().collect();
    let warning = (!warnings.is_empty()).then(|| warnings.join("; "));
    let mut alive = match warning {
        Some(warning) => write_frame(&mut stream, &(&welcome, warning)).await.is_ok(),
        None => write_frame(&mut stream, &welcome).await.is_ok(),
    };
    let mut revocations = session.disk.revocations();
    let mut access = session.disk.access();
    let peer = admission.peer;
    let mut ends_at = session.ends_at;
    let idle = server.limits.idle;
    while alive {
        let heard = std::sync::Mutex::new(Instant::now());
        let read = {
            let hear = || *heard.lock().unwrap_or_else(PoisonError::into_inner) = Instant::now();
            let reading = async {
                let Some(length) = read_length(&mut stream, MAX_REQUEST_BYTES).await? else {
                    return Ok::<_, io::Error>(None);
                };
                hear();
                frame.clear();
                let mut pace = Pace::new(idle);
                let start = length.min(COMMIT_START);
                read_frame(&mut stream, start, &mut frame, &mut pace, hear).await?;
                let decoded = decoded_bytes(length, &frame);
                if decoded > MAX_REQUEST_BYTES {
                    let why = "it takes too much memory once decoded";
                    return Err(io::Error::new(io::ErrorKind::InvalidData, why));
                }
                let room = session.room(&server.budget.mounts, decoded, hear).await;
                let alive = || {
                    hear();
                    session.touch(length >= SHIPPING_FRAME_BYTES)
                };
                read_frame(&mut stream, length, &mut frame, &mut pace, alive).await?;

                Ok(Some(room))
            };
            tokio::pin!(reading);
            loop {
                if revoked(&revocations, &session.claims) {
                    ends_at = ends_at.min(Instant::now() + TOKEN_GRACE);
                }
                if shut_out(&access, &session.claims, peer) {
                    ends_at = ends_at.min(Instant::now());
                }
                let quiet_until = *heard.lock().unwrap_or_else(PoisonError::into_inner) + idle;
                tokio::select! {
                    read = &mut reading => break Some(read),
                    _ = tokio::time::sleep_until(ends_at) => break None,
                    Ok(()) = revocations.changed() => {}
                    Ok(()) = access.changed() => {}
                    _ = tokio::time::sleep_until(quiet_until) => {
                        let since = *heard.lock().unwrap_or_else(PoisonError::into_inner);
                        if Instant::now() >= since + idle {
                            break Some(Err(io::ErrorKind::TimedOut.into()));
                        }
                    }
                }
            }
        };
        let Some(read) = read.filter(|_| Instant::now() < ends_at) else {
            expire(&mut stream).await;
            break;
        };
        let read = read.and_then(|open| match open {
            Some(room) => Ok(Some((decode(&frame)?, room))),
            None => Ok(None),
        });
        let (response, _sending) = match read {
            Ok(Some((Incoming::Bye, _))) => {
                session.clean = true;
                break;
            }
            Ok(None) => break,
            Ok(Some((request, room))) => {
                let io = &session.io;
                io.requests.fetch_add(1, Ordering::Relaxed);
                io.bytes_in
                    .fetch_add(frame.len() as u64 + 4, Ordering::Relaxed);
                let commit = matches!(
                    request,
                    Incoming::Commit { .. }
                        | Incoming::CommitEach { .. }
                        | Incoming::Replace { .. }
                );
                let asked = Instant::now();
                let sends = session.answer_bytes(&request);
                let sending = session.room(&server.budget.answers, sends, || {});
                let sending = tokio::time::timeout_at(ends_at, sending).await;
                let ended = asked.elapsed() > TOKEN_GRACE
                    && (revoked(&revocations, &session.claims)
                        || shut_out(&access, &session.claims, peer));
                let Some(sending) = sending.ok().filter(|_| !ended) else {
                    expire(&mut stream).await;
                    break;
                };
                let response = answer(&session, request).await.unwrap_or_else(refused);
                if commit
                    && matches!(
                        response,
                        Response::Committed { .. } | Response::CommittedEach { .. }
                    )
                {
                    io.commits.fetch_add(1, Ordering::Relaxed);
                }
                // What it says may be of a disk made since under the same id.
                if session.disk.deleted() {
                    expire(&mut stream).await;
                    break;
                }
                session.touch(false);
                if room.is_some() {
                    frame = Vec::new();
                }
                (response, sending)
            }
            Err(error) if error.kind() == io::ErrorKind::InvalidData => {
                let _ = write_frame(
                    &mut stream,
                    &refused(Refusal::new(libc::EPROTO, &format!("bad frame: {error}"))),
                )
                .await;
                break;
            }
            Err(_) => break,
        };
        alive = match write_response(&mut stream, &response).await {
            Err(error) if error.kind() == io::ErrorKind::InvalidData => write_frame(
                &mut stream,
                &refused(Refusal::new(libc::EFBIG, "answer is larger than a frame")),
            )
            .await
            .is_ok(),
            other => other
                .inspect(|sent| {
                    session
                        .io
                        .bytes_out
                        .fetch_add(*sent as u64, Ordering::Relaxed);
                })
                .is_ok(),
        };
    }
}

/// True when the disk revoked tokens issued when this one was, or its session.
fn revoked(revocations: &watch::Receiver<Arc<Revocation>>, claims: &Claims) -> bool {
    revocations
        .borrow()
        .refuses(claims.iat_ms, claims.sub.as_deref())
}

/// The name a connection of `client_id` is known by on its disk: the session and the client
/// id, so no token takes over another session's writer, resend state or removed files. Neither
/// holds a `/` or `:`, so the name says where one ends; without a session it is the client id.
fn client_key(claims: &Claims, client_id: &str) -> String {
    match claims.sub.as_deref() {
        Some(sub) => format!("{sub}/{client_id}"),
        None => client_id.to_string(),
    }
}

/// When a connection whose token expires at `exp`, in Unix seconds, has to end.
fn token_deadline(exp: u64) -> Instant {
    let left = (UNIX_EPOCH + Duration::from_secs(exp))
        .duration_since(SystemTime::now())
        .unwrap_or_default();

    Instant::now() + left + TOKEN_GRACE
}

/// Runs a notification connection: a `Notify` at once and every `WATCH_HEARTBEAT`, and one
/// whenever the disk wakes its watchers with news for this mount: a recall, a flush, or a
/// commit of someone else. It ends when the client closes it, the disk stops or the token
/// expires or is revoked. It never touches the lease table, so it is no sign of life of a
/// writer. A read-only token watches as `ro:<client id>`, as its mount connection is known,
/// so it never learns what the server wants of a writer.
async fn watch(
    server: &Server,
    mut stream: impl AsyncRead + AsyncWrite + Unpin,
    token: &str,
    client_id: &str,
    mut admission: Admission,
) {
    let peer = admission.peer;
    let admitted = admit(server, token, client_id, peer, None).await;
    admission.greeted();
    let slot = admitted.and_then(|(disk, claims)| {
        let slot = disk
            .connect(server.limits.max_disk_connections, None)
            .ok_or_else(|| Refusal::new(libc::EBUSY, "the disk has too many connections"))?;
        Ok((disk, claims, slot))
    });
    let (disk, claims, _slot) = match slot {
        Ok(admitted) => admitted,
        Err(refusal) => {
            let _ = write_frame(&mut stream, &refused(refusal)).await;
            return;
        }
    };
    let mut ends_at = token_deadline(claims.exp);
    let mut revocations = disk.revocations();
    let mut access = disk.access();
    let mut moved = disk.watch();
    let client_id = match claims.write {
        true => client_key(&claims, client_id),
        false => format!("ro:{}", client_key(&claims, client_id)),
    };
    let mut byte = [0u8; 1];
    let mut since = None;
    let mut beat_at = Instant::now();
    while !disk.stopped() {
        let (head_seq, notice) = disk.notice(&client_id, since);
        if let Some(notice) = notice {
            let sent = write_frame(&mut stream, &notice);
            if !matches!(
                tokio::time::timeout(UNASKED_WRITE_TIMEOUT, sent).await,
                Ok(Ok(_))
            ) {
                return;
            }
            beat_at = Instant::now() + WATCH_HEARTBEAT;
        }
        since = Some(head_seq);
        if revoked(&revocations, &claims) {
            ends_at = ends_at.min(Instant::now() + TOKEN_GRACE);
        }
        if shut_out(&access, &claims, peer) {
            ends_at = ends_at.min(Instant::now());
        }
        tokio::select! {
            changed = moved.changed() => {
                if changed.is_err() {
                    return;
                }
            }
            _ = tokio::time::sleep_until(beat_at) => since = None,
            _ = tokio::time::sleep_until(ends_at) => {
                expire(&mut stream).await;
                return;
            }
            Ok(()) = revocations.changed() => {}
            Ok(()) = access.changed() => {}
            _ = stream.read(&mut byte) => return,
        }
    }
}

/// Sends one frame and returns its length.
/// Sends an answer. The bytes of a `Data` answer go out as they are, after its header, not
/// through a copy of the whole frame.
async fn write_response(
    stream: &mut (impl AsyncWrite + Unpin),
    response: &Response,
) -> io::Result<usize> {
    let Response::Data { data } = response else {
        return write_frame(stream, response).await;
    };
    let header = data_header(data.len());
    let length = header.len() + data.len();
    if length > MAX_FRAME_BYTES {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "frame is over the limit",
        ));
    }
    stream.write_all(&(length as u32).to_le_bytes()).await?;
    stream.write_all(&header).await?;
    stream.write_all(data).await?;
    stream.flush().await?;

    Ok(length + 4)
}

async fn write_frame<T: Serialize>(
    stream: &mut (impl AsyncWrite + Unpin),
    message: &T,
) -> io::Result<usize> {
    let invalid = |error| io::Error::new(io::ErrorKind::InvalidData, error);
    let size = bincode::serialized_size(message).map_err(invalid)?;
    let mut frame = Vec::with_capacity(4 + size as usize);
    frame.extend_from_slice(&[0u8; 4]);
    bincode::serialize_into(&mut frame, message).map_err(invalid)?;
    let length = frame.len() - 4;
    if length > MAX_FRAME_BYTES {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "frame is over the limit",
        ));
    }
    frame[..4].copy_from_slice(&(length as u32).to_le_bytes());
    stream.write_all(&frame).await?;
    stream.flush().await?;

    Ok(frame.len())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proto::Request;
    use crate::server::table::Owner;

    /// One of every `Op`. The match makes a new variant a compile error here, so it gets added
    /// to `IncomingOp` too.
    fn every_op() -> Vec<Op> {
        let ops = vec![
            Op::Create {
                parent: 1,
                name: b"n".to_vec(),
                ino: 9,
                kind: Kind::Symlink,
                mode: 0o644,
                uid: 3,
                gid: 4,
                target: Some(b"t".to_vec()),
                mtime_ns: 5,
            },
            Op::Link {
                parent: 1,
                name: b"l".to_vec(),
                ino: 9,
            },
            Op::Rename {
                parent: 1,
                name: b"a".to_vec(),
                new_parent: 2,
                new_name: b"b".to_vec(),
            },
            Op::SetAttr {
                ino: 9,
                mode: Some(1),
                uid: None,
                gid: Some(2),
                size: Some(3),
                atime_ns: Some(6),
                mtime_ns: Some(4),
            },
            Op::Accessed {
                ino: 9,
                atime_ns: 8,
            },
            Op::Unlink {
                parent: 1,
                name: b"u".to_vec(),
            },
            Op::Write {
                ino: 9,
                offset: 7,
                data: b"first".to_vec(),
            },
            Op::Write {
                ino: 9,
                offset: 70,
                data: b"second!".to_vec(),
            },
            Op::Append {
                ino: 9,
                data: b"tail".to_vec(),
            },
            Op::Exchange {
                parent: 1,
                name: b"x".to_vec(),
                new_parent: 2,
                new_name: b"y".to_vec(),
            },
            Op::SetXattr {
                ino: 9,
                name: b"user.k".to_vec(),
                value: b"v".to_vec(),
                flags: 1,
            },
            Op::RemoveXattr {
                ino: 9,
                name: b"user.k".to_vec(),
            },
            Op::Numbers,
        ];
        for op in &ops {
            match op {
                Op::Create { .. }
                | Op::Link { .. }
                | Op::Rename { .. }
                | Op::SetAttr { .. }
                | Op::Accessed { .. }
                | Op::Unlink { .. }
                | Op::Write { .. }
                | Op::Append { .. }
                | Op::Exchange { .. }
                | Op::SetXattr { .. }
                | Op::RemoveXattr { .. }
                | Op::Numbers => {}
            }
        }

        ops
    }

    #[test]
    fn a_commit_says_how_many_ops_it_has_at_its_start() {
        let ops = every_op();
        let count = ops.len();
        let commit = Request::Commit {
            id: 1,
            seen: 2,
            ops: ops,
            durable: false,
        };
        let frame = bincode::serialize(&commit).unwrap();
        let decoded = decoded_bytes(frame.len(), &frame[..COMMIT_START]);
        assert_eq!(decoded, frame.len() + count * OP_BYTES);
        assert!(size_of::<IncomingOp>() + size_of::<LogOp>() <= OP_BYTES);
    }

    #[test]
    fn mirrors_the_wire_format() {
        let ops = every_op();
        let frame = bincode::serialize(&Request::Commit {
            id: 12,
            seen: 34,
            ops: ops.clone(),
            durable: true,
        })
        .unwrap();
        let Incoming::Commit {
            id: 12,
            seen: 34,
            ops: decoded,
            durable: true,
        } = decode(&frame).unwrap()
        else {
            panic!("not a commit")
        };
        let owner = Owner {
            mode: 0o755,
            uid: 0,
            gid: 0,
        };
        let (log, data) = log_ops(decoded, &Table::fresh("d", owner, 0), false);
        assert_eq!(data, vec![&b"first"[..], b"second!", b"tail"]);
        assert_eq!(
            log[..6],
            ops[..6]
                .iter()
                .cloned()
                .map(LogOp::Change)
                .collect::<Vec<_>>()
        );
        assert_eq!(
            log[6],
            LogOp::Write {
                ino: 9,
                offset: 7,
                data_offset: 0,
                len: 5
            }
        );
        assert_eq!(
            log[7],
            LogOp::Write {
                ino: 9,
                offset: 70,
                data_offset: 5,
                len: 7
            }
        );
        assert_eq!(
            log[8],
            LogOp::Write {
                ino: 9,
                offset: 77,
                data_offset: 12,
                len: 4
            },
            "an append lands at the end the ops before it left"
        );

        let hello = bincode::serialize(&Request::Hello {
            token: "t".to_string(),
            client_id: "c".to_string(),
            identity: Some("i".to_string()),
            resume_at: Some(9),
            delegated: vec![3, 4],
            mode: WriteMode::Auto,
            rules: Vec::new(),
            run: 0,
        })
        .unwrap();
        assert!(matches!(
            decode(&hello).unwrap(),
            Incoming::Hello { token, client_id, identity: Some(identity), resume_at: Some(9), delegated, mode: WriteMode::Auto, rules, run: 0 }
                if token == "t" && client_id == "c" && identity == "i" && delegated == [3, 4] && rules.is_empty()
        ));
        let pull = bincode::serialize(&Request::Pull {
            since: 7,
            release: true,
            flushed: 8,
            released: vec![5],
            holding: vec![6],
            rules: vec!["*/".to_string()],
        })
        .unwrap();
        assert!(matches!(
            decode(&pull).unwrap(),
            Incoming::Pull {
                since: 7,
                release: true,
                flushed: 8,
                released,
                holding,
                rules,
            } if released == [5] && holding == [6] && rules == ["*/"]
        ));
        let read = bincode::serialize(&Request::Read {
            ino: 4,
            offset: 5,
            len: 6,
        })
        .unwrap();
        assert!(matches!(
            decode(&read).unwrap(),
            Incoming::Read {
                ino: 4,
                offset: 5,
                len: 6
            }
        ));
        assert!(matches!(
            decode(&bincode::serialize(&Request::Tree).unwrap()).unwrap(),
            Incoming::Tree
        ));
        assert!(matches!(
            decode(&bincode::serialize(&Request::Bye).unwrap()).unwrap(),
            Incoming::Bye
        ));
        let watch = bincode::serialize(&Request::Watch {
            token: "t".to_string(),
            client_id: "c".to_string(),
        })
        .unwrap();
        assert!(matches!(
            decode(&watch).unwrap(),
            Incoming::Watch { token, client_id } if token == "t" && client_id == "c"
        ));
        let nodes = bincode::serialize(&Request::Nodes {
            inos: vec![(3, true)],
        })
        .unwrap();
        assert!(matches!(
            decode(&nodes).unwrap(),
            Incoming::Nodes { inos } if inos == [(3, true)]
        ));
        let list = bincode::serialize(&Request::List {
            dir: 4,
            after: Some(b"a".to_vec()),
        })
        .unwrap();
        assert!(matches!(
            decode(&list).unwrap(),
            Incoming::List { dir: 4, after } if after.as_deref() == Some(b"a".as_slice())
        ));
        assert!(matches!(
            decode(&bincode::serialize(&Request::Usage).unwrap()).unwrap(),
            Incoming::Usage
        ));
        let revoke = bincode::serialize(&Request::RevokeSelf {
            token: "t".to_string(),
        })
        .unwrap();
        assert!(matches!(
            decode(&revoke).unwrap(),
            Incoming::RevokeSelf { token } if token == "t"
        ));
        let reader = bincode::serialize(&Request::Reader {
            token: "t".to_string(),
            client_id: "c".to_string(),
            identity: Some("i".to_string()),
        })
        .unwrap();
        assert!(matches!(
            decode(&reader).unwrap(),
            Incoming::Reader { token, client_id, identity: Some(identity) } if token == "t" && client_id == "c" && identity == "i"
        ));
        let lock = FileLock {
            start: 1,
            end: 2,
            typ: 1,
            pid: 3,
        };
        let locked = bincode::serialize(&Request::Lock {
            ino: 7,
            owner: 8,
            lock: lock,
            test: true,
        })
        .unwrap();
        assert!(matches!(
            decode(&locked).unwrap(),
            Incoming::Lock { ino: 7, owner: 8, lock: found, test: true } if found == lock
        ));
        let replace = bincode::serialize(&Request::Replace {
            id: 1,
            seen: 2,
            parent: 3,
            name: b"a".to_vec(),
            new_parent: 4,
            new_name: b"b".to_vec(),
            ino: 5,
            ctime_ns: 6,
        })
        .unwrap();
        assert!(matches!(
            decode(&replace).unwrap(),
            Incoming::Replace { id: 1, seen: 2, parent: 3, name, new_parent: 4, new_name, ino: 5, ctime_ns: 6 }
                if name == b"a" && new_name == b"b"
        ));
        let each = bincode::serialize(&Request::CommitEach {
            id: 1,
            seen: 2,
            ops: vec![Op::Unlink {
                parent: 3,
                name: b"a".to_vec(),
            }],
            was: vec![Was {
                first: 4,
                second: 0,
                heir: 5,
            }],
            short: vec![5],
        })
        .unwrap();
        assert_eq!(each[..4], COMMIT_EACH.to_le_bytes());
        assert!(matches!(
            decode(&each).unwrap(),
            Incoming::CommitEach { id: 1, seen: 2, ops, was, short }
                if ops.len() == 1 && was[0].first == 4 && was[0].heir == 5 && short == [5]
        ));
        let version = bincode::serialize(&Request::Version { ino: 7, flush: 8 }).unwrap();
        assert!(matches!(
            decode(&version).unwrap(),
            Incoming::Version { ino: 7, flush: 8 }
        ));
        let xattrs = bincode::serialize(&Request::Xattrs { ino: 7 }).unwrap();
        assert!(matches!(
            decode(&xattrs).unwrap(),
            Incoming::Xattrs { ino: 7 }
        ));
        for request in [
            Request::Hello {
                token: String::new(),
                client_id: String::new(),
                identity: Some("i".to_string()),
                resume_at: None,
                delegated: Vec::new(),
                mode: WriteMode::Auto,
                rules: Vec::new(),
                run: 0,
            },
            Request::Tree,
            Request::Bye,
        ] {
            match request {
                Request::Hello { .. }
                | Request::Tree
                | Request::Read { .. }
                | Request::Commit { .. }
                | Request::Pull { .. }
                | Request::Bye
                | Request::Watch { .. }
                | Request::Nodes { .. }
                | Request::List { .. }
                | Request::Usage
                | Request::RevokeSelf { .. }
                | Request::Reader { .. }
                | Request::Xattrs { .. }
                | Request::Lock { .. }
                | Request::Replace { .. }
                | Request::Version { .. }
                | Request::CommitEach { .. } => {}
            }
        }
    }
}
