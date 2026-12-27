//! The admin HTTP API: disks, snapshots, branches and files, as JSON, behind the
//! `FILE_SYSTEM_ADMIN_SECRET` bearer. Paths are resolved through the inode table only.

use super::archive;
use super::budget::{self, Growing, Pace, SMALL_BYTES};
use super::conn::{Admission, cut_stuck};
use super::disk::{self, Change, Committed, Disk, FileView, Standing};
use super::grep;
use super::identity::{Jwks, Principal, Trust};
use super::import;
use super::patch;
use super::plain::{self, Credentials, Plain};
use super::table::{self, LogOp, Owner, Refusal, Table};
use super::{Server, is_disk_id};
use crate::proto::{Attr, DISK_LISTING, Ino, Kind, MAX_COMMIT_BYTES, Op, ROOT_INO, unix_now_ms};
use axum::body::{Body, BodyDataStream, Bytes};
use axum::extract::{
    self, DefaultBodyLimit, FromRequest, FromRequestParts, MatchedPath, Path, RawPathParams,
    Request, State,
};
use axum::http::header::{
    ACCEPT_RANGES, AUTHORIZATION, CONTENT_LENGTH, CONTENT_RANGE, CONTENT_TYPE, EXPECT, RANGE,
    RETRY_AFTER, TRANSFER_ENCODING,
};
use axum::http::request::Parts;
use axum::http::{HeaderMap, HeaderValue, Method, StatusCode};
use axum::middleware::Next;
use axum::response::{IntoResponse, Response};
use axum::routing::{get, post, put};
use axum::serve::ListenerExt;
use axum::{Json, Router};
use base64::Engine;
use base64::engine::general_purpose::URL_SAFE_NO_PAD;
use futures_util::{Stream, StreamExt};
use ipnet::IpNet;
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};
use serde_json::json;
use std::collections::BTreeSet;
use std::io;
use std::net::{IpAddr, SocketAddr};
use std::ops::Bound;
use std::pin::Pin;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, PoisonError};
use std::task::{Context, Poll};
use std::time::{Duration, SystemTime, UNIX_EPOCH};
use subtle::ConstantTimeEq;
use tokio::io::{AsyncRead, AsyncWrite, ReadBuf};
use tokio::net::{TcpListener, TcpStream};
use tokio::sync::{RwLock, RwLockReadGuard, RwLockWriteGuard, mpsc};
use tokio::task::block_in_place;
use tokio_rustls::TlsAcceptor;
use tokio_rustls::server::TlsStream;

const BEING_PURGED: &str = "the disk is being purged: its id is free again soon";
const CHECKPOINTS_REFUSED: &str = "checkpoints are not available on a workspace in your own bucket";
const DEFAULT_ROOT_MODE: u32 = 0o755;
/// Entries in one page of a recursive listing when the caller names no `limit`, and at most.
const DEFAULT_TREE_PAGE: usize = 1_000;
const MAX_TREE_PAGE: usize = 10_000;
/// The most entries a recursive delete removes in one commit.
const DELETE_BATCH: usize = 10_000;
/// Of the bits a new file may have when the caller names no mode, it gets those its disk's root
/// has: whoever may write in the root may write the file.
const DEFAULT_FILE_MODE: u32 = 0o666;
/// How long the `pause-delete` test hook holds a delete after it started, to let a mount try.
const FAULT_PAUSE: Duration = Duration::from_secs(2);
/// The `code` of every answer about a disk whose purge began and has not ended.
const PURGING: &str = "purging";
/// How long a purge waits before it asks a store again that did not answer whether it began.
const STORE_POLL: Duration = Duration::from_secs(1);
/// The first Unix millisecond of March 1973. A time in seconds is below it until the year 5138.
const FIRST_MILLIS: u64 = 100_000_000_000;
const HANDSHAKE_TIMEOUT: Duration = Duration::from_secs(10);
const MAX_ALLOWED_IPS: usize = 100;
const MAX_LABEL_BYTES: usize = 255;
const MAX_MODE: u32 = 0o7777;
const MAX_PREFETCH_RANGES: usize = 1000;
/// How many ranges of one prefetch are worked on at once.
const PREFETCH_RANGES_AT_ONCE: usize = 4;
const MAX_SNAPSHOT_NAME_BYTES: usize = 64;
/// The most entries one page of a diff asks for with `max_keys`.
const MAX_DIFF_PAGE: usize = 10_000;
/// The header a patch page answers with when more pages follow: the cursor of the next one.
const NEXT_CURSOR_HEADER: &str = "x-file-system-next-cursor";
const STREAM_CHUNK: u64 = 4 << 20;
/// The header a file read answers with: the file's version, `<inode>-<ctime>`, which changes with
/// every change to its content or metadata and names the file, so a path that comes to name
/// another file has another version. A write passes it back as `if_version`. Opaque to callers.
const VERSION_HEADER: &str = "x-file-system-version";

type Api<T> = Result<T, ApiError>;
type App = State<Arc<Server>>;
/// An entry of a tree listing: its path from the top, and its inode.
type Placed = (Vec<Vec<u8>>, Ino);

/// An error answer: an HTTP status and a JSON body, `{"error": ...}` and sometimes more.
pub(super) struct ApiError {
    status: StatusCode,
    body: serde_json::Value,
}

impl std::fmt::Display for ApiError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} {}", self.status, self.body)
    }
}

/// A change of a disk's settings: `immutable` refuses every change, or lets them in again;
/// `ack` is when durable commits are acknowledged.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct DiskChange {
    immutable: Option<bool>,
    ack: Option<disk::Ack>,
}

/// The workload identities that mount a disk without a token, in place of the ones before.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct PrincipalsRequest {
    principals: Vec<PrincipalRequest>,
}

/// `identity::Principal` as a request has it. The keys of an issuer may hold more than the server reads,
/// as they are passed on the way the issuer serves them.
#[derive(Deserialize)]
#[serde(tag = "type", rename_all = "lowercase", deny_unknown_fields)]
enum PrincipalRequest {
    Oidc {
        issuer: String,
        audience: String,
        subject: String,
        jwks: Jwks,
        #[serde(default)]
        write: bool,
    },
    Aws {
        arn: String,
        #[serde(default)]
        write: bool,
    },
}

impl From<PrincipalRequest> for Principal {
    fn from(request: PrincipalRequest) -> Self {
        match request {
            PrincipalRequest::Oidc {
                issuer,
                audience,
                subject,
                jwks,
                write,
            } => Self {
                trust: Trust::Oidc {
                    issuer: issuer,
                    audience: audience,
                    subject: subject,
                    jwks: jwks,
                },
                write: write,
            },
            PrincipalRequest::Aws { arn, write } => Self {
                trust: Trust::Aws { arn: arn },
                write: write,
            },
        }
    }
}

/// The networks mounts of a disk may come from: CIDRs or single addresses. Empty allows any.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct NetworkRequest {
    allowed_ips: Vec<String>,
}

/// Where a change feed call starts and how many paths it answers at most.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ChangesQuery {
    since: u64,
    limit: Option<usize>,
}

/// What an archive holds: the disk or the path `prefix` on it, as the head or the checkpoint `at`
/// has it.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ArchiveQuery {
    at: Option<String>,
    prefix: Option<String>,
}

/// The directory whose delegation an operator takes back; `force=1` takes its holder's place
/// at once instead of asking it to give the delegation up.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct DelegationQuery {
    path: String,
    force: Option<u8>,
}

/// Flags of a disk delete: `purge=1` deletes it now instead of moving it to the trash. `fence` orders
/// the deletes and undeletes of a disk: one lower than the highest accepted changes nothing. With
/// `made_before`, in Unix milliseconds, a disk made at that time or later is left alone. `if_seq` with
/// `if_identity`, and `files`, are for a purge, see `Terms`.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct DeleteQuery {
    fence: Option<u64>,
    made_before: Option<u64>,
    purge: Option<u8>,
    if_seq: Option<u64>,
    if_identity: Option<String>,
    files: Option<u8>,
}

/// What a delete, a purge or an undelete asks. One with a `fence` lower than the disk's came late, and one
/// with `made_before` is not about a disk made since, whose fence starts at 0 again. A purge with `seen` goes through only while the disk is as it was then and not in the trash, and with `files` the
/// files of a plain disk go from its bucket too.
#[derive(Clone, Default)]
pub(super) struct Terms {
    fence: Option<u64>,
    made_before: Option<u64>,
    seen: Option<disk::Seen>,
    files: bool,
}

/// A POST to a file: `append=1` is required, `create=1` makes a missing file first, with this mode and
/// owner. With `if_version` a write goes through only while the file has that version.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct AppendQuery {
    path: String,
    append: Option<u8>,
    create: Option<u8>,
    mode: Option<u32>,
    uid: Option<u32>,
    gid: Option<u32>,
    if_version: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct BranchRequest {
    new_disk: String,
    from_snapshot: Option<String>,
}

/// The optional body of a disk create. With `plain` the disk keeps its files as plain objects
/// in that bucket instead of in the server's store. With `import` it is a managed disk that
/// starts with the files of that bucket prefix, less the key prefixes in its `exclude`, and
/// copies them in (`import.rs`). `label` names
/// the disk for people; sent again it replaces the one there is. `ack: "store"` acknowledges
/// durable commits once the store holds them, and counts only in the request that makes the disk.
#[derive(Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct CreateRequest {
    plain: Option<PlainRequest>,
    import: Option<PlainRequest>,
    label: Option<String>,
    limits: Option<LimitsRequest>,
    ack: Option<disk::Ack>,
}

/// `disk::DiskLimits` as a request has them.
#[derive(Clone, Copy, Deserialize)]
#[serde(deny_unknown_fields)]
struct LimitsRequest {
    bytes: Option<u64>,
    inodes: Option<u64>,
}

/// A change of what a plain disk excludes: `add` goes in, then `remove` comes out, and the same of
/// its patterns.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ExcludeChange {
    #[serde(default)]
    add: Vec<String>,
    #[serde(default)]
    remove: Vec<String>,
    #[serde(default)]
    add_patterns: Vec<String>,
    #[serde(default)]
    remove_patterns: Vec<String>,
}

/// New keys for a plain disk with the store, region and endpoint they are for, which must be
/// the disk's. A missing store matches no disk.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CredentialsRequest {
    store: Option<String>,
    region: Option<String>,
    endpoint: Option<String>,
    #[serde(flatten)]
    credentials: Credentials,
}

/// A diff between two checkpoints (or `head`). `path` keeps what is at or under it; `cursor`
/// (the last path of the page before) and `max_keys` page through the list; `format=patch`
/// answers a patch for `git apply` instead of JSON.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct DiffQuery {
    from: String,
    to: Option<String>,
    path: Option<String>,
    cursor: Option<String>,
    max_keys: Option<usize>,
    format: Option<String>,
}

/// One directory entry in a file listing.
#[derive(Serialize)]
struct FileInfo {
    name: String,
    ino: u64,
    kind: &'static str,
    mode: u32,
    uid: u32,
    gid: u32,
    size: u64,
    nlink: u32,
    mtime_ns: i64,
    ctime_ns: i64,
}

/// Mode and owner for what a request creates. A missing owner comes from the parent directory.
/// `mode` is for the disk root or the file: a new directory takes its parent's mode.
#[derive(Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct OwnerQuery {
    pub(super) mode: Option<u32>,
    pub(super) uid: Option<u32>,
    pub(super) gid: Option<u32>,
}

/// The directory a request puts an entry in, after the creates for its missing ancestors.
pub(super) struct Parent {
    pub(super) ino: Ino,
    pub(super) owner: Owner,
    is_new: bool,
    next_ino: Ino,
}

/// The new mode of the file at `path`.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ModeQuery {
    path: String,
    mode: Option<u32>,
    if_version: Option<String>,
}

/// A path to read or list, and with `at` the checkpoint to read it from instead of the head.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ReadQuery {
    path: String,
    at: Option<String>,
}

/// Which disks to list, and with `usage=1` with what each holds.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct DisksQuery {
    prefix: Option<String>,
    usage: Option<u8>,
}

/// A directory to list, as `ReadQuery`; `recursive=1` lists all below it, page by page.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ListQuery {
    path: String,
    at: Option<String>,
    recursive: Option<u8>,
    limit: Option<usize>,
    cursor: Option<String>,
}

/// The entry to delete; `recursive=1` deletes a directory with what is in it.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct UnlinkQuery {
    path: String,
    recursive: Option<u8>,
    if_version: Option<String>,
}

/// Where a plain disk's bucket is and the keys to reach it.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct PlainRequest {
    #[serde(flatten)]
    config: plain::Config,
    credentials: Option<Credentials>,
}

/// Up to `MAX_PREFETCH_RANGES` file ranges to bring into the server's read cache.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct PrefetchRequest {
    ranges: Vec<PrefetchRange>,
}

/// Bytes `offset..offset + length` of the file at `path`, to its end without `length`.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct PrefetchRange {
    path: String,
    #[serde(default)]
    offset: u64,
    length: Option<u64>,
}

/// What a prefetch did for one range. `error` is `retry` when some bytes could not be read
/// from the store, `failed` when the path is not a file.
#[derive(Serialize)]
struct Prefetched {
    path: String,
    offset: u64,
    found: bool,
    bytes_requested: u64,
    bytes_warmed: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    error: Option<&'static str>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RenameRequest {
    from: String,
    to: String,
    replace: Option<bool>,
}

/// With `save_as` a restore saves the head as that snapshot first.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RestoreQuery {
    save_as: Option<String>,
}

/// The writer whose leases an operator takes away, by the name `/clients` shows.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ReleaseRequest {
    client: String,
}

/// The fence of an undelete, and with `before` the tokens it ends: those issued at or before that Unix
/// millisecond.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct UndeleteQuery {
    before: Option<u64>,
    fence: Option<u64>,
}

/// Tokens of a disk issued before `before`, in Unix milliseconds, are refused.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RevokeRequest {
    before: Option<u64>,
    sub: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct SnapshotRequest {
    name: String,
}

/// Accepts TCP connections and finishes their TLS handshakes off the accept path, so one slow
/// client cannot hold up the others.
struct TlsListener {
    address: SocketAddr,
    ready: mpsc::Receiver<(Admitted, SocketAddr)>,
}

/// A TLS connection with its place among the server's, a handshake until its first bytes are in.
struct Admitted {
    admission: Admission,
    stream: TlsStream<TcpStream>,
}

/// With `if_version` a write goes through only while the file has that version.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct VersionQuery {
    if_version: Option<String>,
}

/// The file to write whole, and its mode and owner, as `OwnerQuery` has them.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct WriteQuery {
    path: String,
    mode: Option<u32>,
    uid: Option<u32>,
    gid: Option<u32>,
    if_version: Option<String>,
}

/// The JSON body of a request. One with a field that this server does not know is refused: a condition
/// that was dropped would let through what it was there to stop.
struct Given<T>(T);

impl<S: Send + Sync, T: DeserializeOwned> FromRequest<S> for Given<T> {
    type Rejection = ApiError;

    async fn from_request(request: Request, state: &S) -> Api<Self> {
        match Json::from_request(request, state).await {
            Ok(Json(body)) => Ok(Self(body)),
            Err(error) if error.status() == StatusCode::UNPROCESSABLE_ENTITY => {
                Err(refuse(StatusCode::BAD_REQUEST, &error.body_text()))
            }
            Err(error) => Err(refuse(error.status(), &error.body_text())),
        }
    }
}

/// The query of a request, as strict as `Given`. The calls that have one are in `takes_query`.
struct Query<T>(T);

impl<S: Send + Sync, T: DeserializeOwned> FromRequestParts<S> for Query<T> {
    type Rejection = ApiError;

    async fn from_request_parts(parts: &mut Parts, state: &S) -> Api<Self> {
        extract::Query::from_request_parts(parts, state)
            .await
            .map(|extract::Query(query)| Self(query))
            .map_err(|error| refuse(StatusCode::BAD_REQUEST, &error.body_text()))
    }
}

impl From<Refusal> for ApiError {
    fn from(refusal: Refusal) -> Self {
        let status = match refusal.code {
            libc::ENOENT => StatusCode::NOT_FOUND,
            libc::EACCES | libc::EROFS => StatusCode::FORBIDDEN,
            libc::EBUSY | libc::EEXIST | libc::ENOTEMPTY => StatusCode::CONFLICT,
            libc::E2BIG => StatusCode::PAYLOAD_TOO_LARGE,
            DISK_LISTING | libc::EAGAIN | libc::ESTALE | libc::ETIMEDOUT => {
                StatusCode::SERVICE_UNAVAILABLE
            }
            libc::EIO => StatusCode::INTERNAL_SERVER_ERROR,
            libc::EDQUOT | libc::ENOSPC => StatusCode::INSUFFICIENT_STORAGE,
            _ => StatusCode::BAD_REQUEST,
        };

        let mut error = refuse(status, &refusal.message);
        if refusal.code == DISK_LISTING {
            error.body["code"] = json!("listing");
        }

        error
    }
}

impl IntoResponse for ApiError {
    fn into_response(self) -> Response {
        let mut response = (self.status, Json(self.body)).into_response();
        if self.status == StatusCode::SERVICE_UNAVAILABLE {
            let soon = HeaderValue::from_static("1");
            response.headers_mut().insert(RETRY_AFTER, soon);
        }

        response
    }
}

/// Where an archive stream is: the entries left, deepest last, and the file whose bytes are
/// going out.
struct Walk {
    server: Arc<Server>,
    disk: Arc<Disk>,
    table: Table,
    left: Vec<(String, Ino)>,
    file: Option<(FileView, u64)>,
    ended: bool,
}

impl Walk {
    /// The next bytes of the archive: a file's next chunk, else the next entry's header, else
    /// the two zero blocks that end it. None once those went out.
    async fn next(&mut self) -> io::Result<Option<Bytes>> {
        if let Some((view, at)) = self.file.take() {
            let len = (view.size - at).min(STREAM_CHUNK);
            let room = self
                .server
                .budget
                .answers
                .take(&self.disk.id, len as usize)
                .await;
            let mut data = self
                .disk
                .read_view(&view, at, len)
                .await
                .map_err(|refusal| io::Error::other(refusal.message))?;
            data.resize(len as usize, 0);
            match at + len < view.size {
                true => self.file = Some((view, at + len)),
                false => data.resize(data.len() + archive::padding(view.size), 0),
            }
            return Ok(Some(budget::held(data, room)));
        }
        while let Some((path, ino)) = self.left.pop() {
            let Some(attr) = self.table.attr(ino) else {
                continue;
            };
            let mut target = Vec::new();
            match attr.kind {
                Kind::Dir => {
                    let entries = self
                        .table
                        .dir(ino)
                        .map_err(|refusal| io::Error::other(refusal.message))?;
                    let children = entries.iter().rev().map(|(name, child)| {
                        let name = String::from_utf8_lossy(name);
                        match path.is_empty() {
                            true => (name.into_owned(), *child),
                            false => (format!("{path}/{name}"), *child),
                        }
                    });
                    self.left.extend(children);
                    if path.is_empty() {
                        continue;
                    }
                }
                Kind::File if attr.size > 0 => {
                    let view = FileView::of(&self.table, ino)
                        .map_err(|refusal| io::Error::other(refusal.message))?;
                    self.file = Some((view, 0));
                }
                Kind::File => {}
                Kind::Symlink => {
                    target = self
                        .table
                        .node(ino, None)
                        .and_then(|node| node.target)
                        .unwrap_or_default();
                }
                Kind::Fifo => {}
                Kind::Socket | Kind::Whiteout => continue,
            }
            let name = match attr.kind {
                Kind::Dir => format!("{path}/"),
                _ => path,
            };
            let entry = archive::Entry {
                path: &name,
                kind: attr.kind,
                mode: attr.mode,
                uid: attr.uid,
                gid: attr.gid,
                size: if attr.kind == Kind::File {
                    attr.size
                } else {
                    0
                },
                mtime: attr.mtime_ns.div_euclid(1_000_000_000),
                target: &target,
            };
            return Ok(Some(archive::header(&entry).into()));
        }
        if std::mem::replace(&mut self.ended, true) {
            return Ok(None);
        }

        Ok(Some(vec![0u8; 2 * archive::BLOCK].into()))
    }
}

impl AsyncRead for Admitted {
    fn poll_read(
        self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: &mut ReadBuf<'_>,
    ) -> Poll<io::Result<()>> {
        let this = self.get_mut();
        let before = buf.filled().len();
        let read = Pin::new(&mut this.stream).poll_read(cx, buf);
        if buf.filled().len() > before {
            this.admission.greeted();
        }

        read
    }
}

impl AsyncWrite for Admitted {
    fn poll_write(
        self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: &[u8],
    ) -> Poll<io::Result<usize>> {
        Pin::new(&mut self.get_mut().stream).poll_write(cx, buf)
    }

    fn poll_flush(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        Pin::new(&mut self.get_mut().stream).poll_flush(cx)
    }

    fn poll_shutdown(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        Pin::new(&mut self.get_mut().stream).poll_shutdown(cx)
    }
}

impl axum::serve::Listener for TlsListener {
    type Addr = SocketAddr;
    type Io = Admitted;

    async fn accept(&mut self) -> (Self::Io, Self::Addr) {
        match self.ready.recv().await {
            Some(accepted) => accepted,
            None => std::future::pending().await,
        }
    }

    fn local_addr(&self) -> io::Result<Self::Addr> {
        Ok(self.address)
    }
}

/// Serves the admin API forever, over TLS when an acceptor is given.
pub async fn serve(
    server: Arc<Server>,
    listener: TcpListener,
    tls: Option<TlsAcceptor>,
) -> anyhow::Result<()> {
    let app = router(server.clone());
    match tls {
        Some(acceptor) => axum::serve(tls_listener(server, listener, acceptor)?, app).await?,
        None => {
            let limits = server.limits;
            let listener = listener.tap_io(move |stream| cut_stuck(stream, &limits));
            axum::serve(listener, app).await?
        }
    }

    Ok(())
}

/// Reads the body of a request with room in the server's budget, which it holds until the request
/// is answered. A body that says its length has room for it before it is read, another one gets
/// room as it arrives. A sender that is too slow is told so and loses its connection.
async fn admit(
    State(server): App,
    params: RawPathParams,
    request: Request,
    next: Next,
) -> Response {
    let length = body_length(request.headers());
    if length <= SMALL_BYTES {
        return next.run(request).await;
    }
    let disk = params.iter().find(|(name, _)| *name == "id");
    let disk = disk.map_or("", |(_, id)| id);
    let known = (length != usize::MAX).then_some(length.min(MAX_COMMIT_BYTES));
    let sends = sends_unasked(request.headers());
    let (parts, body) = request.into_parts();
    let mut body = body.into_data_stream();
    let mut pace = Pace::new(server.limits.idle);
    let mut room = Growing::default();
    let read = async {
        room.reach(
            &server.budget.http,
            disk,
            known.unwrap_or(0),
            MAX_COMMIT_BYTES,
        )
        .await?;
        let mut data = Vec::with_capacity(known.unwrap_or(0));
        while let Some(bytes) = next_bytes(&mut body, &mut pace).await? {
            let size = data.len() + bytes.len();
            if size > MAX_COMMIT_BYTES {
                return Err(refuse(
                    StatusCode::PAYLOAD_TOO_LARGE,
                    "the body is over 64 MiB",
                ));
            }
            room.reach(&server.budget.http, disk, size, MAX_COMMIT_BYTES)
                .await?;
            data.extend_from_slice(&bytes);
        }

        Ok::<_, ApiError>(data)
    };
    match read.await {
        Ok(data) => next.run(Request::from_parts(parts, data.into())).await,
        Err(refusal) => {
            drop(room);
            if refusal.status == StatusCode::SERVICE_UNAVAILABLE && sends {
                drain(&mut body, &mut pace).await;
            }

            refusal.into_response()
        }
    }
}

/// Whether the client of a request with `headers` may be in the middle of its body when it is refused: all
/// but one that says how long it is and waits to be asked for it.
pub(super) fn sends_unasked(headers: &HeaderMap) -> bool {
    !headers.contains_key(EXPECT) || body_length(headers) == usize::MAX
}

/// Reads and drops the rest of a body that found no room: a client in the middle of sending it
/// would see its connection break and not the answer.
pub(super) async fn drain(body: &mut BodyDataStream, pace: &mut Pace) {
    let mut read = 0;
    while read <= MAX_COMMIT_BYTES
        && let Ok(Some(bytes)) = next_bytes(body, pace).await
    {
        read += bytes.len();
    }
}

/// The next bytes of a body, None at its end.
async fn next_bytes(body: &mut BodyDataStream, pace: &mut Pace) -> Api<Option<Bytes>> {
    let next = pace.wait(body.next()).await;
    let next = next.ok_or_else(|| {
        refuse(
            StatusCode::REQUEST_TIMEOUT,
            "the body arrives too slowly, try again",
        )
    })?;
    let bytes = next.transpose().map_err(|error| {
        let why = format!("the body did not arrive: {error}");
        refuse(StatusCode::BAD_REQUEST, &why)
    })?;
    pace.brought(bytes.as_ref().map_or(0, Bytes::len));

    Ok(bytes)
}

/// Adds the body at the end of a file, in one commit, at the size the file has when the commit
/// is made, so appenders never overwrite each other. A missing file is refused unless `create`
/// is set; then it is made as a PUT makes it. Answers the new size.
async fn append_file(
    State(server): App,
    Path(id): Path<String>,
    Query(query): Query<AppendQuery>,
    body: Bytes,
) -> Api<Json<serde_json::Value>> {
    if query.append != Some(1) {
        return Err(refuse(
            StatusCode::BAD_REQUEST,
            "a POST to a file appends to it: pass append=1",
        ));
    }
    let owner = OwnerQuery {
        mode: query.mode,
        uid: query.uid,
        gid: query.gid,
    };
    check_mode(&owner)?;
    let disk = ready(&server, &id).await?;
    let names = components(&query.path)?;
    let create = query.create == Some(1);
    let size = AtomicU64::new(0);
    let written = Mutex::new(None);
    let committed = commit_if(&disk, &names, &query.if_version, |table| {
        let (ops, end, ino) = append_ops(table, &names, &owner, create, body.len() as u64)?;
        size.store(end, Ordering::Relaxed);
        let unchanged = ops.is_empty().then(|| version(table, &names)).flatten();
        *written.lock().unwrap_or_else(PoisonError::into_inner) = Some((ino, unchanged));
        Ok(Change::Ops(ops, vec![&body[..]]))
    })
    .await?;
    let written = written.into_inner().unwrap_or_else(PoisonError::into_inner);
    let version = match written {
        Some((_, Some(unchanged))) => unchanged,
        Some((ino, None)) => version_of(ino, committed.time_ns),
        None => String::new(),
    };

    Ok(Json(json!({
        "seq": committed.seq,
        "size": size.load(Ordering::Relaxed),
        "version": version,
    })))
}

/// A tar stream of the disk, or of what is at `prefix`, as the head or the checkpoint `at` has
/// it: directories, files with their bytes and symlinks, each with its mode, owner and mtime.
/// Paths in it are relative to the disk's root. The table is taken once, so a live export is
/// the disk at one seq.
async fn archive_disk(
    State(server): App,
    Path(id): Path<String>,
    Query(query): Query<ArchiveQuery>,
) -> Api<Response> {
    let disk = ready(&server, &id).await?;
    let table = read_table(&disk, query.at.as_deref()).await?;
    let names = components(query.prefix.as_deref().unwrap_or("/"))?;
    let top = table.resolve(&names)?;
    let path: Vec<String> = names
        .iter()
        .map(|name| String::from_utf8_lossy(name).into_owned())
        .collect();
    let walk = Walk {
        server: server,
        disk: disk,
        table: table,
        left: vec![(path.join("/"), top)],
        file: None,
        ended: false,
    };
    let blocks = futures_util::stream::try_unfold(walk, |mut walk| async move {
        let next = walk.next().await?;

        Ok::<_, io::Error>(next.map(|bytes| (bytes, walk)))
    });
    let mut response = Response::new(Body::from_stream(blocks));
    response
        .headers_mut()
        .insert(CONTENT_TYPE, HeaderValue::from_static("application/x-tar"));

    Ok(response)
}

async fn authorize(State(server): App, request: Request, next: Next) -> Response {
    let given = request
        .headers()
        .get(AUTHORIZATION)
        .and_then(|value| value.as_bytes().strip_prefix(b"Bearer "));
    if given.is_some_and(|given| bool::from(given.ct_eq(&server.admin_secret))) {
        return next.run(request).await;
    }

    refuse(StatusCode::UNAUTHORIZED, "missing or wrong bearer token").into_response()
}

/// Changes a disk's settings. `immutable: true` first has every writer ship what it holds,
/// then refuses every change, and mounts join again read-only; `false` lets changes in again,
/// for mounts made from then on.
async fn change_disk(
    State(server): App,
    Path(id): Path<String>,
    Given(body): Given<DiskChange>,
) -> Api<Json<disk::Status>> {
    let disk = existing(&server, &id).await?;
    if let Some(immutable) = body.immutable {
        disk.set_immutable(immutable).await?;
    }
    if let Some(ack) = body.ack {
        disk.set_ack(ack).await?;
    }

    Ok(Json(disk.status()))
}

/// Changes the mode bits of a file or directory and nothing else.
async fn chmod_file(
    State(server): App,
    Path(id): Path<String>,
    Query(query): Query<ModeQuery>,
) -> Api<Json<serde_json::Value>> {
    let mode = query.mode.filter(|mode| *mode <= MAX_MODE).ok_or_else(|| {
        refuse(
            StatusCode::BAD_REQUEST,
            "mode is required, in decimal, at most 4095 (07777)",
        )
    })?;
    let disk = ready(&server, &id).await?;
    let names = components(&query.path)?;
    let target = AtomicU64::new(0);
    let committed = commit_if(&disk, &names, &query.if_version, |table| {
        let ino = table.resolve(&names)?;
        target.store(ino, Ordering::Relaxed);
        let chmod = Op::SetAttr {
            ino: ino,
            mode: Some(mode),
            uid: None,
            gid: None,
            size: None,
            atime_ns: None,
            mtime_ns: None,
        };

        Ok(Change::Ops(vec![LogOp::Change(chmod)], Vec::new()))
    })
    .await?;

    Ok(Json(json!({
        "seq": committed.seq,
        "version": version_of(target.load(Ordering::Relaxed), committed.time_ns),
    })))
}

async fn create_branch(
    State(server): App,
    Path(id): Path<String>,
    Given(body): Given<BranchRequest>,
) -> Api<Response> {
    let parent = ready(&server, &id).await?;
    checkpoints(&parent)?;
    check_disk_id(&body.new_disk)?;
    if body.new_disk == id {
        return Err(refuse(StatusCode::CONFLICT, "disk already exists"));
    }
    if body
        .from_snapshot
        .as_deref()
        .is_some_and(|name| !is_snapshot_name(name))
    {
        return Err(refuse(StatusCode::BAD_REQUEST, "bad snapshot name"));
    }
    let (parents, news) = (server.turn(&id), server.turn(&body.new_disk));
    let (_stays, _alone) = both(&id, &parents, &body.new_disk, &news).await;
    if server.trashed(&id) || !server.knows(&id) {
        return Err(refuse(StatusCode::NOT_FOUND, "no such disk"));
    }
    if server.knows(&body.new_disk) {
        return Err(refuse(StatusCode::CONFLICT, "disk already exists"));
    }
    let seq = parent
        .branch(&body.new_disk, body.from_snapshot.as_deref())
        .await?;
    born().await;
    server.learn(&body.new_disk);
    let (opener, new_disk) = (server.clone(), body.new_disk.clone());
    tokio::spawn(async move { opener.disk(&new_disk).await });

    Ok((
        StatusCode::CREATED,
        Json(json!({ "id": body.new_disk, "parent": id, "head_seq": seq })),
    )
        .into_response())
}

/// Makes a disk, or answers the one there is. A body with `plain` makes a plain disk, which
/// imports what its bucket prefix already holds before this answers; asked again for the same
/// bucket, it takes the credentials of the request. Only requests for the same disk wait for
/// each other. The disk is made to the end even when the caller hangs up; asked again
/// meanwhile, the call waits for that.
async fn create_disk(
    State(server): App,
    Path(id): Path<String>,
    Query(owner): Query<OwnerQuery>,
    body: Bytes,
) -> Api<Response> {
    check_disk_id(&id)?;
    check_mode(&owner)?;
    let request: CreateRequest = optional(&body)?;
    check_create(&request)?;
    let turn = server.turn(&id);
    {
        let _stays = turn.read().await;
        if let Some(disk) = settled(&server, &id, &request).await? {
            return Ok(created(&disk).into_response());
        }
    }
    let making = tokio::spawn(async move {
        let _alone = turn.write().await;
        if let Some(disk) = settled(&server, &id, &request).await? {
            return Ok(created(&disk).into_response());
        }

        make_disk(&server, &id, &owner, &request).await
    });

    making.await.map_err(internal)?
}

async fn create_snapshot(
    State(server): App,
    Path(id): Path<String>,
    Given(body): Given<SnapshotRequest>,
) -> Api<Response> {
    let disk = ready(&server, &id).await?;
    checkpoints(&disk)?;
    if !is_snapshot_name(&body.name) {
        return Err(refuse(
            StatusCode::BAD_REQUEST,
            "snapshot names are 1 to 64 of A-Z, a-z, 0-9, ., _ and -, and not head",
        ));
    }
    let seq = disk.snapshot(&body.name).await?;

    Ok((
        StatusCode::CREATED,
        Json(json!({ "name": body.name, "seq": seq })),
    )
        .into_response())
}

/// Moves a disk to the trash: its tokens issued so far are revoked, so live connections end
/// within the token grace, it no longer opens, and it closes once quiet; its data stays until
/// `--trash-days` pass or `undelete` brings it back. `?purge=1` deletes it now instead. Sent again
/// with the same `fence` it answers as it did before.
async fn delete_disk(
    State(server): App,
    Path(id): Path<String>,
    Query(query): Query<DeleteQuery>,
) -> Api<StatusCode> {
    check_disk_id(&id)?;
    check_millis(query.made_before)?;
    let turn = server.turn(&id);
    let half = query.if_seq.is_some() != query.if_identity.is_some();
    let terms = Terms {
        fence: query.fence,
        made_before: query.made_before,
        seen: query
            .if_seq
            .zip(query.if_identity)
            .map(|(seq, identity)| disk::Seen {
                seq: seq,
                identity: identity,
            }),
        files: query.files.is_some_and(|files| files != 0),
    };
    let purges = query.purge.is_some_and(|purge| purge != 0);
    if half || (terms.files && terms.seen.is_none()) || (terms.seen.is_some() && !purges) {
        return Err(refuse(
            StatusCode::BAD_REQUEST,
            "if_seq and if_identity go together, with purge=1, and files=1 goes with both",
        ));
    }
    if purges {
        let purged = tokio::spawn(async move {
            let _alone = turn.write().await;

            purge(&server, &id, terms).await
        });
        purged.await.map_err(internal)??;
        return Ok(StatusCode::NO_CONTENT);
    }
    let _alone = turn.write().await;
    let kept = server.standing(&id).await?;
    fits(&kept, &terms)?;
    if kept.purging {
        return Err(missing(&server, &id));
    }
    let disk = there(&server, &id).await?;
    is_older(&disk, &terms).await?;
    if kept.deleted_at.is_some() && terms.fence.is_none() {
        return Err(missing(&server, &id));
    }
    let now = unix_now_ms();
    if kept.deleted_at.is_none() {
        disk.revoke(Some(now + 1), None).await?;
        if super::fault("crash-before-trash") {
            std::process::abort();
        }
    }
    change_standing(&server, &id, &terms, |kept| Standing {
        deleted_at: kept.deleted_at.or(Some(now)),
        ..kept
    })
    .await?;

    Ok(StatusCode::NO_CONTENT)
}

/// Takes a disk out of the trash. Tokens issued before its delete stay revoked, and with `before`
/// those issued up to then are too. With a `fence` one that is not in the trash is no error: it takes
/// the fence, so that no older delete reaches it any more.
async fn undelete_disk(
    State(server): App,
    Path(id): Path<String>,
    Query(query): Query<UndeleteQuery>,
) -> Api<StatusCode> {
    check_disk_id(&id)?;
    check_millis(query.before)?;
    let turn = server.turn(&id);
    let _alone = turn.write().await;
    let terms = Terms {
        fence: query.fence,
        ..Default::default()
    };
    let kept = server.standing(&id).await?;
    fits(&kept, &terms)?;
    if kept.purging {
        return Err(missing(&server, &id));
    }
    if kept.deleted_at.is_none() && terms.fence.is_none() {
        return Err(refuse(
            StatusCode::NOT_FOUND,
            "the disk is not in the trash",
        ));
    }
    let disk = there(&server, &id).await?;
    if let Some(before) = query.before {
        disk.revoke(Some(before + 1), None).await?;
        if super::fault("crash-before-undelete") {
            std::process::abort();
        }
    }
    change_standing(&server, &id, &terms, |kept| Standing {
        deleted_at: None,
        ..kept
    })
    .await?;

    Ok(StatusCode::NO_CONTENT)
}

/// Deletes disk `id` for good, in the trash or not. Once that began the disk stays closed even when this
/// fails, as part of its data may be gone: a second purge finishes the job, on the terms of the first. The
/// caller holds the disk's turn alone and lets this run to its end.
pub(super) async fn purge(server: &Server, id: &str, terms: Terms) -> Api<()> {
    let kept = server.standing(id).await?;
    is_not_late(&kept, &terms)?;
    let Some(disk) = server.open_disk(id).await? else {
        if !kept.purging {
            return Err(refuse(StatusCode::NOT_FOUND, "no such disk"));
        }
        server.drop_standing(id).await?;
        server.forget(id);

        return Ok(());
    };
    if !kept.purging {
        is_older(&disk, &terms).await?;
    }
    fits(&kept, &terms)?;
    let began = match kept.purging {
        true => Ok(kept.files),
        false => begin_purge(server, &disk, terms).await,
    };
    let files = began.inspect_err(|_| {
        disk.cancel_delete();
        if let Some(plain) = &disk.plain {
            plain.go_on();
        }
    })?;
    if let Some(import) = &disk.import {
        import.halt().await;
    }
    if let Some(plain) = disk.plain.as_ref().filter(|_| files) {
        plain.delete_files(&disk).await?;
    }
    disk.destroy().await?;
    server.forget(id);

    Ok(())
}

/// Writes down that the purge of a disk began, and answers whether its files go too. Refused while a
/// writable mount holds the disk or a branch reads it, and with `changed` when it is not as `terms` says
/// it was seen. From that check on no change is taken, so none is answered that the purge then takes away.
/// After an error nothing began, and the caller lets writers in again.
async fn begin_purge(server: &Server, disk: &Disk, terms: Terms) -> Api<bool> {
    let files = terms.files && disk.plain.is_some();
    if let Some(plain) = disk.plain.as_ref().filter(|_| files) {
        plain.stand_still().await?;
    }
    if let Some(seq) = disk.begin_delete(terms.seen.as_ref())? {
        return Err(ApiError {
            status: StatusCode::CONFLICT,
            body: json!({
                "error": "the disk changed since if_seq, or is another one than if_identity",
                "code": "changed",
                "head_seq": seq,
            }),
        });
    }
    if super::fault("pause-delete") {
        tokio::time::sleep(FAULT_PAUSE).await;
    }
    let branches = disk.children().await?;
    if !branches.is_empty() {
        let named = branches.join(", ");
        return Err(ApiError {
            status: StatusCode::CONFLICT,
            body: json!({
                "error": format!("a branch still reads this disk's data: {named}"),
                "branches": branches,
            }),
        });
    }
    if files && !disk.head().0.uploads.is_empty() {
        return Err(refuse(
            StatusCode::SERVICE_UNAVAILABLE,
            "an upload to the bucket ended without an answer: try again once the bucket is listed",
        ));
    }
    if disk.plain.is_some() && !files {
        disk.flush().await?;
    }
    let names_a_disk = terms.seen.is_some() || terms.made_before.is_some();
    if names_a_disk {
        disk.check_owner().await?;
    }
    let (id, now) = (disk.id.as_str(), unix_now_ms());
    let before = server.standing(id).await?;
    let written = change_standing(server, id, &terms, |kept| Standing {
        deleted_at: kept.deleted_at.or(Some(now)),
        purging: true,
        files: files,
        ..kept
    })
    .await;
    if let Err(error) = written {
        // The store may have it and its answer got lost. No write is taken before that is known.
        if !stand_at_last(server, id, |_| None).await.purging {
            return Err(error);
        }
    }
    if names_a_disk && let Err(lost) = disk.check_owner().await {
        // The other server may have answered writes by now, and nothing is gone yet.
        let back = |kept| Standing {
            deleted_at: before.deleted_at,
            purging: false,
            files: false,
            ..kept
        };
        stand_at_last(server, id, |kept| Some(back(kept))).await;
        return Err(lost.into());
    }

    Ok(files)
}

/// `Server::stand` for a purge that may not end before the store answered.
async fn stand_at_last(
    server: &Server,
    id: &str,
    change: impl Fn(Standing) -> Option<Standing>,
) -> Standing {
    loop {
        match server.stand(id, &change).await {
            Ok(standing) => return standing,
            Err(_) => tokio::time::sleep(STORE_POLL).await,
        }
    }
}

/// Prometheus text: the server's connections, open disks and free data dir space, and per
/// open disk its size, mounts, commits, fsync latency and upload backlog.
async fn metrics(State(server): App) -> Response {
    (
        [(CONTENT_TYPE, "text/plain; version=0.0.4")],
        server.metrics(),
    )
        .into_response()
}

async fn collect_garbage(State(server): App, Path(id): Path<String>) -> Api<Json<disk::Collected>> {
    Ok(Json(existing(&server, &id).await?.collect().await?))
}

async fn delete_snapshot(
    State(server): App,
    Path((id, name)): Path<(String, String)>,
) -> Api<StatusCode> {
    let disk = ready(&server, &id).await?;
    checkpoints(&disk)?;
    if !is_snapshot_name(&name) {
        return Err(refuse(StatusCode::BAD_REQUEST, "bad snapshot name"));
    }
    disk.delete_snapshot(&name).await?;

    Ok(StatusCode::NO_CONTENT)
}

/// Deletes the objects a complete, verified import copied from its bucket. 409 with the
/// verification report when any file does not match.
async fn delete_import_source(
    State(server): App,
    Path(id): Path<String>,
) -> Api<Json<serde_json::Value>> {
    let disk = existing(&server, &id).await?;
    let import = importing(&disk)?;
    match import.delete_source(&server.shared.store).await? {
        Ok(deleted) => Ok(Json(json!({ "deleted": deleted }))),
        Err(report) => Err(ApiError {
            status: StatusCode::CONFLICT,
            body: json!({ "error": "the import does not verify", "report": report }),
        }),
    }
}

/// Removes a file, symlink or empty directory. A directory with entries is refused with 409,
/// unless `recursive=1`: then it goes with everything in it. Up to `DELETE_BATCH` entries go in
/// one commit; a larger tree goes from its leaves up in several, and is gone when this answers.
async fn delete_file(
    State(server): App,
    Path(id): Path<String>,
    Query(query): Query<UnlinkQuery>,
) -> Api<Json<serde_json::Value>> {
    let disk = ready(&server, &id).await?;
    let names = components(&query.path)?;
    if query.recursive == Some(1) {
        if query.if_version.is_some() {
            return Err(refuse(
                StatusCode::BAD_REQUEST,
                "if_version is for one entry, not with recursive",
            ));
        }
        return delete_tree(&disk, &names).await;
    }
    let committed = commit_if(&disk, &names, &query.if_version, |table| {
        let (name, parents) = names
            .split_last()
            .ok_or_else(|| Refusal::new(libc::EINVAL, "the root cannot be deleted"))?;
        let unlink = Op::Unlink {
            parent: table.resolve(parents)?,
            name: name.clone(),
        };

        Ok(Change::Ops(vec![LogOp::Change(unlink)], Vec::new()))
    })
    .await?;

    Ok(Json(json!({ "seq": committed.seq })))
}

/// The paths that differ between two tables, one page of them, as JSON or as a patch. The next
/// page starts after `next_cursor` (in the JSON, or the `x-file-system-next-cursor` header).
async fn diff(
    State(server): App,
    Path(id): Path<String>,
    Query(query): Query<DiffQuery>,
) -> Api<Response> {
    let disk = ready(&server, &id).await?;
    checkpoints(&disk)?;
    let patch = match query.format.as_deref() {
        None | Some("json") => false,
        Some("patch") => true,
        Some(_) => return Err(refuse(StatusCode::BAD_REQUEST, "format is json or patch")),
    };
    let keys = query.max_keys.unwrap_or(table::MAX_DIFF_ENTRIES);
    if keys == 0 || (query.max_keys.is_some() && keys > MAX_DIFF_PAGE) {
        return Err(refuse(StatusCode::BAD_REQUEST, "max_keys is 1 to 10000"));
    }
    let under = match &query.path {
        Some(path) => components(path)?
            .iter()
            .map(|name| format!("/{}", String::from_utf8_lossy(name)))
            .collect(),
        None => String::new(),
    };
    let from = table_at(&disk, &query.from).await?;
    let to = table_at(&disk, query.to.as_deref().unwrap_or("head")).await?;
    let (changes, truncated) = block_in_place(|| table::diff(&from, &to));
    let inside =
        |path: &str| under.is_empty() || path == under || path.starts_with(&format!("{under}/"));
    let mut left = changes.into_iter().filter(|change| {
        let after = query
            .cursor
            .as_ref()
            .is_none_or(|cursor| change.path > *cursor);
        after && (inside(&change.path) || change.from.as_deref().is_some_and(inside))
    });
    let page: Vec<table::Change> = left.by_ref().take(keys).collect();
    let next_cursor = match left.next() {
        Some(_) => page.last().map(|change| change.path.clone()),
        None => None,
    };
    if !patch {
        let answer = json!({ "changes": page, "truncated": truncated, "next_cursor": next_cursor });
        return Ok(Json(answer).into_response());
    }
    let mut text = String::new();
    let in_git = |kind: &str| kind == "file" || kind == "symlink";
    for change in page.iter().filter(|change| in_git(change.kind)) {
        let old_path = change.from.as_ref().unwrap_or(&change.path);
        let old = patch_side(&disk, &from, change.old_ino, old_path).await?;
        let new = patch_side(&disk, &to, change.new_ino, &change.path).await?;
        text.push_str(&patch::file_patch(old.as_ref(), new.as_ref()));
    }
    let mut response = text.into_response();
    let headers = response.headers_mut();
    headers.insert(CONTENT_TYPE, HeaderValue::from_static("text/x-diff"));
    if let Some(cursor) = next_cursor {
        headers.insert(
            NEXT_CURSOR_HEADER,
            HeaderValue::from_str(&cursor).map_err(internal)?,
        );
    }

    Ok(response)
}

async fn get_disk(State(server): App, Path(id): Path<String>) -> Api<Json<disk::Status>> {
    Ok(Json(existing(&server, &id).await?.status()))
}

/// Every disk id that starts with `prefix`, sorted, the labels of those that have one, and the disks in the
/// trash with when each was deleted (they are not in `disks`), and `purging` for one whose purge began, which
/// does not come back. `now` is the server's time before it looked, in Unix milliseconds, for `made_before`.
/// With `usage=1` also what each of them holds, the ones in the trash included, without opening a disk: one
/// that was never measured is not in `usage`.
async fn list_disks(
    State(server): App,
    Query(query): Query<DisksQuery>,
) -> Json<serde_json::Value> {
    let now = unix_now_ms();
    // No disk made once this looked has `now` as its time.
    born().await;
    let prefix = query.prefix.as_deref().unwrap_or_default();
    let mut trash = server.trash();
    trash.retain(|id, _| id.starts_with(prefix));
    let mut labels = server.labels();
    labels.retain(|id, _| id.starts_with(prefix));
    let disks: Vec<String> = server
        .known_ids()
        .into_iter()
        .filter(|id| id.starts_with(prefix) && !trash.contains_key(id))
        .collect();
    let trash: serde_json::Map<String, serde_json::Value> = trash
        .into_iter()
        .filter_map(|(id, standing)| {
            let mut entry = json!({ "deleted_at": standing.deleted_at? / 1000 });
            if standing.purging {
                entry["purging"] = json!(true);
            }

            Some((id, entry))
        })
        .collect();
    let mut answer = json!({ "disks": disks, "labels": labels, "now": now, "trash": trash });
    if query.usage == Some(1) {
        answer["usage"] = json!(server.usages(prefix));
    }

    Json(answer)
}

/// Adds and removes key prefixes and patterns that a plain disk excludes in one change, which never
/// interleaves with another, under the rules of a full replace. Answers the lists in force. It runs to
/// the end even when the caller hangs up: writers would be held back for ever otherwise.
async fn change_exclude(
    State(server): App,
    Path(id): Path<String>,
    Given(body): Given<ExcludeChange>,
) -> Api<Json<serde_json::Value>> {
    plain::check_exclude(&body.add, &body.add_patterns)?;
    let disk = existing(&server, &id).await?;
    if disk.plain.is_none() {
        return Err(refuse(
            StatusCode::CONFLICT,
            "the disk is not in a bucket of its own",
        ));
    }
    let change = |list: &mut Vec<String>, add: Vec<String>, remove: &[String]| {
        let mut changed: BTreeSet<String> = list.drain(..).collect();
        changed.extend(add);
        changed.retain(|entry| !remove.contains(entry));
        list.extend(changed);
    };
    let changing = tokio::spawn(async move {
        disk.change_exclude(|config| {
            change(&mut config.exclude, body.add, &body.remove);
            change(
                &mut config.exclude_patterns,
                body.add_patterns,
                &body.remove_patterns,
            );
        })
        .await
    });
    let config = changing.await.map_err(internal)??;

    Ok(Json(
        json!({ "exclude": config.exclude, "exclude_patterns": config.exclude_patterns }),
    ))
}

/// The mounts connected to a disk now: session, address, when they connected, the lease they
/// work under and what they moved.
/// Searches the files under a directory of the disk, the way `grep::GrepRequest` asks.
async fn grep_disk(
    State(server): App,
    Path(id): Path<String>,
    Given(request): Given<grep::GrepRequest>,
) -> Api<Json<grep::GrepAnswer>> {
    let disk = ready(&server, &id).await?;
    let (table, _) = disk.head();
    let dir = table.resolve(&components(&request.directory)?)?;

    Ok(Json(grep::run(&disk, &table, dir, request).await?))
}

/// Brings file ranges into the server's read cache without a mount, each answered on its own.
async fn prefetch(
    State(server): App,
    Path(id): Path<String>,
    Given(request): Given<PrefetchRequest>,
) -> Api<Json<serde_json::Value>> {
    if request.ranges.len() > MAX_PREFETCH_RANGES {
        return Err(Refusal::new(libc::E2BIG, "at most 1000 ranges").into());
    }
    let disk = ready(&server, &id).await?;
    let (table, _) = disk.head();
    let warm = |range: PrefetchRange| {
        let (disk, table) = (&disk, &table);
        async move {
            let mut done = Prefetched {
                path: range.path.clone(),
                offset: range.offset,
                found: false,
                bytes_requested: 0,
                bytes_warmed: 0,
                error: None,
            };
            let Ok(ino) = components(&range.path).and_then(|names| table.resolve(&names)) else {
                return done;
            };
            done.found = true;
            match disk.prefetch(ino, range.offset, range.length).await {
                Ok((requested, warmed)) => {
                    done.bytes_requested = requested;
                    done.bytes_warmed = warmed;
                    done.error = (warmed < requested).then_some("retry");
                }
                Err(_) => done.error = Some("failed"),
            }

            done
        }
    };
    let ranges = futures_util::stream::iter(request.ranges.into_iter().map(warm));
    let ranges: Vec<Prefetched> = ranges.buffered(PREFETCH_RANGES_AT_ONCE).collect().await;

    Ok(Json(json!({ "ranges": ranges })))
}

/// The networks mounts of the disk may come from; empty allows any.
async fn get_network(State(server): App, Path(id): Path<String>) -> Api<Json<serde_json::Value>> {
    let disk = existing(&server, &id).await?;
    let allowed = disk.access().borrow().allowed_ips.clone();

    Ok(Json(json!({ "allowed_ips": allowed })))
}

async fn get_principals(
    State(server): App,
    Path(id): Path<String>,
) -> Api<Json<serde_json::Value>> {
    let disk = existing(&server, &id).await?;
    let principals = disk.access().borrow().principals.clone();

    Ok(Json(json!({ "principals": principals })))
}

/// The change feed: the paths the commits after `since` created, changed and removed, about
/// `limit` (1 to 10,000, default 1,000) at a time; `to` is where the next call starts. 410
/// with `oldest` when the server no longer keeps commits that far back.
async fn list_changes(
    State(server): App,
    Path(id): Path<String>,
    Query(query): Query<ChangesQuery>,
) -> Api<Json<disk::ChangeFeed>> {
    let limit = query.limit.unwrap_or(1000);
    if !(1..=10_000).contains(&limit) {
        return Err(refuse(StatusCode::BAD_REQUEST, "limit is 1 to 10000"));
    }
    let disk = ready(&server, &id).await?;
    if query.since > disk.head().1 {
        return Err(refuse(StatusCode::BAD_REQUEST, "since is after the head"));
    }
    disk.change_feed(query.since, limit)
        .map(Json)
        .map_err(|oldest| ApiError {
            status: StatusCode::GONE,
            body: json!({
                "error": "the server no longer keeps changes that far back: walk the disk again",
                "oldest": oldest,
            }),
        })
}

async fn list_clients(State(server): App, Path(id): Path<String>) -> Api<Json<serde_json::Value>> {
    let disk = existing(&server, &id).await?;

    Ok(Json(json!({ "clients": disk.clients() })))
}

/// The entries of a directory. With `recursive=1` everything below it instead, a page of at most
/// `limit` at a time: each entry has its `path` on the disk, a directory comes before what is in
/// it, and `next_cursor` is where the next page starts, null on the last. `seq` is the disk's
/// when the page was read; a page read later may show later changes.
async fn list_files(
    State(server): App,
    Path(id): Path<String>,
    Query(query): Query<ListQuery>,
) -> Api<Json<serde_json::Value>> {
    let disk = ready(&server, &id).await?;
    let names = components(&query.path)?;
    if query.recursive != Some(1) {
        let table = read_table(&disk, query.at.as_deref()).await?;
        let entries = table.dir(table.resolve(&names)?)?;
        let files: Vec<FileInfo> = entries
            .iter()
            .filter_map(|(name, ino)| Some(file_info(name, table.attr(*ino)?)))
            .collect();
        return Ok(Json(json!({ "files": files })));
    }
    let limit = query.limit.unwrap_or(DEFAULT_TREE_PAGE);
    if !(1..=MAX_TREE_PAGE).contains(&limit) {
        return Err(refuse(StatusCode::BAD_REQUEST, "limit is 1 to 10000"));
    }
    let after = query.cursor.as_deref().map(read_cursor).transpose()?;
    let seq = disk.head().1;
    let table = read_table(&disk, query.at.as_deref()).await?;
    let top = table.resolve(&names)?;
    let mut found = block_in_place(|| below(&table, top, after.as_deref(), limit + 1))?;
    let more = found.len() > limit;
    found.truncate(limit);
    let next_cursor = found.last().filter(|_| more).map(|(path, _)| cursor(path));
    let files: Vec<serde_json::Value> = found
        .iter()
        .filter_map(|(path, ino)| {
            let mut entry = json!(file_info(path.last()?, table.attr(*ino)?));
            let full: Vec<_> = names
                .iter()
                .chain(path)
                .map(|name| String::from_utf8_lossy(name))
                .collect();
            entry["path"] = json!(format!("/{}", full.join("/")));

            Some(entry)
        })
        .collect();

    Ok(Json(
        json!({ "files": files, "next_cursor": next_cursor, "seq": seq }),
    ))
}

/// Who writes a disk: the holder of the whole lease, every writer and every delegation.
async fn list_leases(State(server): App, Path(id): Path<String>) -> Api<Json<disk::LeaseStatus>> {
    let disk = existing(&server, &id).await?;

    Ok(Json(disk.leases()))
}

/// The directories that mounts change alone, with their holder and path, and the mount that
/// holds the disk exclusively.
async fn list_delegations(
    State(server): App,
    Path(id): Path<String>,
) -> Api<Json<serde_json::Value>> {
    let disk = existing(&server, &id).await?;
    let leases = disk.leases();

    Ok(Json(
        json!({ "delegations": leases.delegations, "exclusive": leases.exclusive }),
    ))
}

async fn list_snapshots(
    State(server): App,
    Path(id): Path<String>,
) -> Api<Json<serde_json::Value>> {
    let disk = ready(&server, &id).await?;
    checkpoints(&disk)?;

    Ok(Json(json!({ "snapshots": disk.snapshots() })))
}

async fn read_file(
    State(server): App,
    Path(id): Path<String>,
    Query(query): Query<ReadQuery>,
    method: Method,
    headers: HeaderMap,
) -> Api<Response> {
    let disk = ready(&server, &id).await?;
    let table = read_table(&disk, query.at.as_deref()).await?;
    let names = components(&query.path)?;
    let view = FileView::of(&table, table.resolve(&names)?)?;
    let version = version(&table, &names).unwrap_or_default();
    let version = HeaderValue::from_str(&version).map_err(internal)?;
    let size = view.size;
    let range = headers
        .get(RANGE)
        .and_then(|value| value.to_str().ok())
        .and_then(|value| byte_range(value, size));
    let (start, end) = match range {
        Some(Some(range)) => range,
        Some(None) => {
            let unsatisfiable = [(CONTENT_RANGE, format!("bytes */{size}"))];
            return Ok((StatusCode::RANGE_NOT_SATISFIABLE, unsatisfiable).into_response());
        }
        None => (0, size),
    };
    let unreachable = |why: &str| {
        let message = format!("bucket: credentials are {why}");
        refuse(StatusCode::BAD_GATEWAY, &message)
    };
    // The first bytes come before the headers, so a bucket that refuses them is not answered 200.
    // A HEAD sends none.
    let sent = if method == Method::HEAD { start } else { end };
    disk.reachable(&view, start, sent).map_err(unreachable)?;
    let first = piece(&server, &disk, &view, start, sent)
        .await
        .map_err(
            |refusal| match disk.plain.as_ref().map(|plain| plain.credentials()) {
                None | Some("valid") => refusal.into(),
                Some(why) => unreachable(why),
            },
        )?;
    let rest = pieces(server, disk, view, start + first.len() as u64, end);
    let first = futures_util::stream::iter([Ok(first)]);
    let mut response = Response::new(Body::from_stream(first.chain(rest)));
    let headers = response.headers_mut();
    headers.insert(ACCEPT_RANGES, "bytes".parse().map_err(internal)?);
    headers.insert(CONTENT_LENGTH, (end - start).into());
    headers.insert(
        CONTENT_TYPE,
        "application/octet-stream".parse().map_err(internal)?,
    );
    headers.insert(VERSION_HEADER, version);
    if range.is_some() {
        *response.status_mut() = StatusCode::PARTIAL_CONTENT;
        response.headers_mut().insert(
            CONTENT_RANGE,
            format!("bytes {start}-{}/{size}", end - 1)
                .parse()
                .map_err(internal)?,
        );
    }

    Ok(response)
}

/// The next bytes of `[at, end)` of a file, at most `STREAM_CHUNK`, with room in the server's budget
/// until they are sent.
async fn piece(
    server: &Server,
    disk: &Disk,
    view: &FileView,
    at: u64,
    end: u64,
) -> Result<Bytes, Refusal> {
    let len = end.saturating_sub(at).min(STREAM_CHUNK);
    let room = server.budget.answers.take(&disk.id, len as usize).await;

    Ok(budget::held(disk.read_view(view, at, len).await?, room))
}

/// Bytes `[start, end)` of a file as a download sends them.
pub(super) fn pieces(
    server: Arc<Server>,
    disk: Arc<Disk>,
    view: FileView,
    start: u64,
    end: u64,
) -> impl Stream<Item = io::Result<Bytes>> + Send + 'static {
    futures_util::stream::try_unfold((disk, view, start), move |(disk, view, at)| {
        let server = server.clone();
        async move {
            if at >= end {
                return Ok(None);
            }
            let sent = piece(&server, &disk, &view, at, end).await;
            let sent = sent.map_err(|refusal| io::Error::other(refusal.message))?;
            let next = at + sent.len() as u64;

            Ok(Some((sent, (disk, view, next))))
        }
    })
}

/// Lists a plain disk's bucket now and brings what changed there in, as the next listing would,
/// and answers the disk's status. 409 for a disk that is not plain.
async fn relist(State(server): App, Path(id): Path<String>) -> Api<Json<disk::Status>> {
    let disk = existing(&server, &id).await?;
    let plain = disk.plain.as_ref().ok_or_else(|| {
        refuse(
            StatusCode::CONFLICT,
            "the disk is not in a bucket of its own",
        )
    })?;
    plain.list(&disk).await.map_err(bad_bucket)?;

    Ok(Json(disk.status()))
}

/// Moves a file or a directory in one commit, the way a mount's rename does: the entry keeps
/// its inode, and a file or an empty directory at `to` is replaced. Missing directories above
/// `to` are created, as an upload creates them. `if_version` is checked against `from`. With
/// `"replace": false` whatever is at `to`, or is above it and no directory, refuses the rename: 409 with
/// `"code": "exists"` and its path. Only a directory still goes onto an empty one. The commit that moves
/// checks that.
async fn rename_file(
    State(server): App,
    Path(id): Path<String>,
    Query(condition): Query<VersionQuery>,
    Given(body): Given<RenameRequest>,
) -> Api<Json<serde_json::Value>> {
    let disk = ready(&server, &id).await?;
    let (from, to) = (components(&body.from)?, components(&body.to)?);
    let moved = AtomicU64::new(0);
    let blocker = Mutex::new(None);
    let committed = commit_if(&disk, &from, &condition.if_version, |table| {
        let (name, parents) = from
            .split_last()
            .ok_or_else(|| Refusal::new(libc::EINVAL, "the root cannot be renamed"))?;
        if let Ok(ino) = table.resolve(&from) {
            moved.store(ino, Ordering::Relaxed);
        }
        let (new_name, new_parents) = to
            .split_last()
            .ok_or_else(|| Refusal::new(libc::EINVAL, "the root cannot be replaced"))?;
        if body.replace == Some(false) && from != to {
            let moves_dir = table.dir(table.resolve(&from)?).is_ok();
            let fits = moves_dir
                && table
                    .resolve(&to)
                    .and_then(|ino| table.dir(ino))
                    .is_ok_and(|entries| entries.is_empty());
            if let Some(path) = in_the_way(table, &to).filter(|_| !fits) {
                *super::lock(&blocker) = Some(path);
                return Err(Refusal::new(libc::EEXIST, "the destination exists"));
            }
        }
        let (mut ops, new_parent) =
            parent_ops(table, new_parents, &OwnerQuery::default(), now_ns())?;
        ops.push(LogOp::Change(Op::Rename {
            parent: table.resolve(parents)?,
            name: name.clone(),
            new_parent: new_parent.ino,
            new_name: new_name.clone(),
        }));

        Ok(Change::Ops(ops, Vec::new()))
    })
    .await;
    let blocker = blocker.into_inner().unwrap_or_else(PoisonError::into_inner);
    let committed = committed.map_err(|mut error| {
        if let Some(path) = blocker {
            error.body["code"] = json!("exists");
            error.body["path"] = json!(path);
        }

        error
    })?;

    Ok(Json(json!({
        "seq": committed.seq,
        "version": version_of(moved.load(Ordering::Relaxed), committed.time_ns),
    })))
}

/// Restores a snapshot. With `save_as` the head is saved as that snapshot first, with nothing
/// committed between the two; a `save_as` that exists is refused before anything happens.
/// Takes the whole lease, the delegations and the place as a writer away from one mount, for
/// a holder that is stuck. 404 when it is not a writer of the disk.
async fn release_leases(
    State(server): App,
    Path(id): Path<String>,
    Given(body): Given<ReleaseRequest>,
) -> Api<Json<serde_json::Value>> {
    let disk = existing(&server, &id).await?;
    if !disk.release(&body.client) {
        return Err(refuse(StatusCode::NOT_FOUND, "no such writer"));
    }

    Ok(Json(json!({ "released": body.client })))
}

/// Takes the delegation on a directory back: its holder ships what it made inside and gives it
/// up, or with `force=1` loses its place at once, as `leases/release` does. 404 when nobody
/// holds a delegation on that directory.
async fn release_delegation(
    State(server): App,
    Path(id): Path<String>,
    Query(query): Query<DelegationQuery>,
) -> Api<StatusCode> {
    let disk = existing(&server, &id).await?;
    let dir = disk.head().0.resolve(&components(&query.path)?)?;
    match disk.release_delegation(dir, query.force == Some(1)).await? {
        true => Ok(StatusCode::NO_CONTENT),
        false => Err(refuse(
            StatusCode::NOT_FOUND,
            "nobody holds a delegation on that directory",
        )),
    }
}

async fn restore_snapshot(
    State(server): App,
    Path((id, name)): Path<(String, String)>,
    Query(query): Query<RestoreQuery>,
) -> Api<Json<serde_json::Value>> {
    let disk = ready(&server, &id).await?;
    checkpoints(&disk)?;
    let mut names = std::iter::once(name.as_str()).chain(query.save_as.as_deref());
    if names.any(|name| !is_snapshot_name(name)) {
        return Err(refuse(StatusCode::BAD_REQUEST, "bad snapshot name"));
    }
    let seq = disk.restore(&name, query.save_as.as_deref()).await?;

    Ok(Json(json!({ "seq": seq, "saved_as": query.save_as })))
}

/// Refuses the disk's tokens issued before `before`, in Unix milliseconds: new connections at once,
/// live ones within the token grace, and after restarts too. With `sub` only that session's, and
/// `sub` alone ends the session for good. Answers the cut in force, which only moves forward.
async fn revoke_tokens(
    State(server): App,
    Path(id): Path<String>,
    Given(body): Given<RevokeRequest>,
) -> Api<Json<serde_json::Value>> {
    if body.before.is_none() && body.sub.is_none() {
        return Err(refuse(StatusCode::BAD_REQUEST, "give before, sub or both"));
    }
    if body
        .sub
        .as_deref()
        .is_some_and(|sub| !crate::proto::is_sub(sub))
    {
        return Err(refuse(
            StatusCode::BAD_REQUEST,
            "a session id is 1 to 128 of A-Z, a-z, 0-9, ., _ and -",
        ));
    }
    check_millis(body.before)?;
    let disk = existing(&server, &id).await?;
    let revocation = disk.revoke(body.before, body.sub.as_deref()).await?;

    let mut answer = json!({ "before": revocation.before });
    if let Some(sub) = body.sub {
        if body.before.is_some() {
            answer["before"] = json!(revocation.sub_before.get(&sub));
        }
        answer["sub"] = json!(sub);
    }

    Ok(Json(answer))
}

fn router(server: Arc<Server>) -> Router {
    let api = Router::new()
        .route("/v1/disks", get(list_disks))
        .route(
            "/v1/disks/{id}",
            put(create_disk)
                .get(get_disk)
                .patch(change_disk)
                .delete(delete_disk),
        )
        .route("/v1/disks/{id}/archive", get(archive_disk))
        .route("/v1/disks/{id}/branches", post(create_branch))
        .route("/v1/disks/{id}/changes", get(list_changes))
        .route("/v1/disks/{id}/clients", get(list_clients))
        .route(
            "/v1/disks/{id}/delegations",
            get(list_delegations).delete(release_delegation),
        )
        .route("/v1/disks/{id}/leases", get(list_leases))
        .route("/v1/disks/{id}/leases/release", post(release_leases))
        .route("/v1/disks/{id}/credentials", put(set_credentials))
        .route("/v1/disks/{id}/diff", get(diff))
        .route("/v1/disks/{id}/exclude", post(change_exclude))
        .route(
            "/v1/disks/{id}/file",
            get(read_file)
                .put(write_file)
                .post(append_file)
                .patch(chmod_file)
                .delete(delete_file),
        )
        .route("/v1/disks/{id}/files", get(list_files))
        .route("/v1/disks/{id}/grep", post(grep_disk))
        .route("/v1/disks/{id}/network", get(get_network).put(set_network))
        .route(
            "/v1/disks/{id}/principals",
            get(get_principals).put(set_principals),
        )
        .route(
            "/v1/disks/{id}/import/delete-source",
            post(delete_import_source),
        )
        .route("/v1/disks/{id}/import/verify", post(verify_import))
        .route("/v1/disks/{id}/prefetch", post(prefetch))
        .route("/v1/disks/{id}/relist", post(relist))
        .route("/v1/disks/{id}/rename", post(rename_file))
        .route("/v1/disks/{id}/revoke", post(revoke_tokens))
        .route("/v1/disks/{id}/s3-keys", post(super::s3::create_key))
        .route(
            "/v1/disks/{id}/s3-keys/{key}",
            axum::routing::delete(super::s3::delete_key),
        )
        .route("/v1/disks/{id}/undelete", post(undelete_disk))
        .route("/metrics", get(metrics))
        .route(
            "/v1/disks/{id}/snapshots",
            post(create_snapshot).get(list_snapshots),
        )
        .route("/v1/disks/{id}/gc", post(collect_garbage))
        .route(
            "/v1/disks/{id}/snapshots/{name}",
            axum::routing::delete(delete_snapshot),
        )
        .route(
            "/v1/disks/{id}/snapshots/{name}/restore",
            post(restore_snapshot),
        )
        .layer(DefaultBodyLimit::max(MAX_COMMIT_BYTES))
        .layer(axum::middleware::from_fn_with_state(server.clone(), admit))
        .layer(axum::middleware::from_fn(no_stray_query))
        .layer(axum::middleware::from_fn_with_state(
            server.clone(),
            authorize,
        ));

    Router::new()
        .route("/healthz", get(|| async { "ok" }))
        .merge(api)
        .with_state(server)
}

/// Refuses a query on a call that has none.
async fn no_stray_query(path: Option<MatchedPath>, request: Request, next: Next) -> Response {
    let query = request.uri().query().unwrap_or_default();
    let name = query.split(['=', '&']).next().unwrap_or_default();
    let takes = path.is_none_or(|path| takes_query(request.method(), path.as_str()));
    if name.is_empty() || takes {
        return next.run(request).await;
    }

    refuse(
        StatusCode::BAD_REQUEST,
        &format!("unknown field `{name}`: this call takes no query"),
    )
    .into_response()
}

/// The calls that take a query. A new one that is not in here refuses it.
fn takes_query(method: &Method, path: &str) -> bool {
    let Some(call) = path.strip_prefix("/v1/disks") else {
        return true;
    };
    match call {
        "/{id}/file" => true,
        "" | "/{id}/archive" | "/{id}/changes" | "/{id}/diff" | "/{id}/files" => {
            [Method::GET, Method::HEAD].contains(method)
        }
        "/{id}" => [Method::PUT, Method::DELETE].contains(method),
        "/{id}/delegations" => method == Method::DELETE,
        "/{id}/rename" | "/{id}/undelete" | "/{id}/snapshots/{name}/restore" => true,
        _ => false,
    }
}

/// Replaces the bucket credentials of a plain disk. The request names the store, region and
/// endpoint they are for, which must be the disk's, so keys never go to another bucket.
async fn set_credentials(
    State(server): App,
    Path(id): Path<String>,
    Given(request): Given<CredentialsRequest>,
) -> Api<StatusCode> {
    // Also for one whose purge deletes its files and waits for keys that work.
    let disk = there(&server, &id).await?;
    let config = match (&disk.plain, &disk.import) {
        (Some(plain), _) => plain.config(),
        (None, Some(import)) => import.source_config(),
        (None, None) => {
            return Err(refuse(
                StatusCode::CONFLICT,
                "the disk is not in a bucket of its own",
            ));
        }
    };
    let same = request.store.as_ref() == Some(&config.store)
        && request.region == config.region
        && request.endpoint == config.endpoint;
    if !same {
        return Err(refuse(StatusCode::CONFLICT, "store mismatch"));
    }
    match (&disk.plain, &disk.import) {
        (Some(plain), _) => plain.set_credentials(&request.credentials),
        (None, Some(import)) => import.set_credentials(&request.credentials),
        (None, None) => Ok(()),
    }
    .map_err(bad_bucket)?;

    Ok(StatusCode::NO_CONTENT)
}

/// Sets the networks mounts of the disk may come from (`10.0.0.0/8`, `2001:db8::/32` or one
/// address), at most `MAX_ALLOWED_IPS`; empty allows any. A token with `anywhere`, as Broods
/// mints for its sandboxes, mounts from any address. A live mount outside the new list ends.
/// Sets the workload identities (OIDC, AWS IAM) that mount the disk without a token.
async fn set_principals(
    State(server): App,
    Path(id): Path<String>,
    Given(body): Given<PrincipalsRequest>,
) -> Api<Json<serde_json::Value>> {
    let principals: Vec<Principal> = body.principals.into_iter().map(Principal::from).collect();
    super::identity::check(&principals).map_err(|error| refuse(StatusCode::BAD_REQUEST, &error))?;
    let disk = existing(&server, &id).await?;
    disk.set_principals(principals.clone()).await?;

    Ok(Json(json!({ "principals": principals })))
}

async fn set_network(
    State(server): App,
    Path(id): Path<String>,
    Given(body): Given<NetworkRequest>,
) -> Api<Json<serde_json::Value>> {
    if body.allowed_ips.len() > MAX_ALLOWED_IPS {
        return Err(refuse(StatusCode::BAD_REQUEST, "at most 100 networks"));
    }
    let allowed = body
        .allowed_ips
        .iter()
        .map(|text| {
            let net = text.parse::<IpNet>();
            net.or_else(|_| text.parse::<IpAddr>().map(IpNet::from))
                .map(|net| net.trunc())
                .map_err(|_| refuse(StatusCode::BAD_REQUEST, &format!("bad network {text}")))
        })
        .collect::<Api<Vec<IpNet>>>()?;
    let disk = existing(&server, &id).await?;
    disk.set_allowed_ips(allowed.clone()).await?;

    Ok(Json(json!({ "allowed_ips": allowed })))
}

/// Checks every file a complete import copied against its checksum and its bucket object.
async fn verify_import(State(server): App, Path(id): Path<String>) -> Api<Json<import::Report>> {
    let disk = ready(&server, &id).await?;
    let report = importing(&disk)?.verify(&server.shared.store).await?;

    Ok(Json(report))
}

/// Writes a whole file. An existing file keeps its inode, and its mode and owner unless the
/// request names them; a new one takes `mode` or the default.
async fn write_file(
    State(server): App,
    Path(id): Path<String>,
    Query(query): Query<WriteQuery>,
    body: Bytes,
) -> Api<Json<serde_json::Value>> {
    let owner = OwnerQuery {
        mode: query.mode,
        uid: query.uid,
        gid: query.gid,
    };
    check_mode(&owner)?;
    let disk = ready(&server, &id).await?;
    let names = components(&query.path)?;
    let target = AtomicU64::new(0);
    let committed = commit_if(&disk, &names, &query.if_version, |table| {
        let (ops, ino) = upload_ops(table, &names, &owner, body.len() as u64)?;
        target.store(ino, Ordering::Relaxed);
        Ok(Change::Ops(ops, vec![&body[..]]))
    })
    .await?;

    Ok(Json(json!({
        "seq": committed.seq,
        "size": body.len(),
        "version": version_of(target.load(Ordering::Relaxed), committed.time_ns),
    })))
}

/// The ops that add `len` bytes at the end of the file at `names`, its size after them, and its
/// inode. A missing file is made first, as `upload_ops` makes it, when `create` is set.
fn append_ops(
    table: &Table,
    names: &[Vec<u8>],
    owner: &OwnerQuery,
    create: bool,
    len: u64,
) -> Result<(Vec<LogOp>, u64, Ino), Refusal> {
    let (mut ops, ino, size) = match file_ops(table, names, owner, now_ns())? {
        (ops, ino, Some(size)) => (ops, ino, size),
        (ops, ino, None) if create => (ops, ino, 0),
        _ => return Err(Refusal::new(libc::ENOENT, "no such file")),
    };
    if len > 0 {
        ops.push(LogOp::Write {
            ino: ino,
            offset: size,
            data_offset: 0,
            len: len,
        });
    }

    Ok((ops, size + len, ino))
}

/// The answer when a plain disk's bucket cannot be reached or set up: 413 when it holds more
/// than a listing takes in, 504 when it was not listed in time, 400 for a config that cannot
/// be right, 502 for the rest. The detail is
/// about the bucket and never holds credentials.
fn bad_bucket(error: anyhow::Error) -> ApiError {
    let status = match error.downcast_ref::<plain::OverCap>() {
        Some(plain::OverCap::Objects(_)) => StatusCode::PAYLOAD_TOO_LARGE,
        Some(plain::OverCap::Time(_)) => StatusCode::GATEWAY_TIMEOUT,
        None if error.is::<plain::BadConfig>() => StatusCode::BAD_REQUEST,
        None => StatusCode::BAD_GATEWAY,
    };

    refuse(status, &format!("bucket: {error:#}"))
}

/// What a create answers: the disk's status without what it revoked.
fn created(disk: &Disk) -> Json<disk::Status> {
    Json(disk::Status {
        revoked: None,
        ..disk.status()
    })
}

/// Holds the turn of a branch's parent, so it stays, and the new disk's alone, in the order of
/// their ids, so that branches of two disks into each other's names never wait in a ring.
async fn both<'a>(
    parent: &str,
    parents: &'a RwLock<()>,
    new: &str,
    news: &'a RwLock<()>,
) -> (RwLockReadGuard<'a, ()>, RwLockWriteGuard<'a, ()>) {
    if parent < new {
        let stays = parents.read().await;
        return (stays, news.write().await);
    }
    let alone = news.write().await;

    (parents.read().await, alone)
}

/// Parses a `Range` header for a file of `size` bytes into `[start, end)`. None means serve the
/// whole file (no usable single range); `Some(None)` means the range cannot be satisfied.
fn byte_range(header: &str, size: u64) -> Option<Option<(u64, u64)>> {
    let (first, last) = header.strip_prefix("bytes=")?.split_once('-')?;
    let range = match (first.is_empty(), last.is_empty()) {
        (true, true) => return None,
        (true, false) => (size.saturating_sub(last.parse().ok()?), size),
        (false, true) => (first.parse().ok()?, size),
        (false, false) => (
            first.parse().ok()?,
            last.parse::<u64>().ok()?.saturating_add(1).min(size),
        ),
    };

    Some((range.0 < range.1).then_some(range))
}

/// Refuses a create whose parts do not go together or are not valid.
fn check_create(request: &CreateRequest) -> Api<()> {
    let buckets = [&request.plain, &request.import];
    for asked in buckets.into_iter().flatten() {
        plain::check_exclude(&asked.config.exclude, &asked.config.exclude_patterns)?;
    }
    if request.import.is_some() && request.plain.is_some() {
        return Err(refuse(
            StatusCode::BAD_REQUEST,
            "a disk is over a plain bucket or an import, not both",
        ));
    }
    if let Some(label) = &request.label {
        check_label(label)?;
    }
    if request.ack == Some(disk::Ack::Store) && request.plain.is_some() {
        return Err(refuse(
            StatusCode::BAD_REQUEST,
            "a plain disk keeps its log in the data dir: ack store is for managed disks",
        ));
    }

    Ok(())
}

/// Refuses a label longer than 255 bytes or holding a control character (NUL included).
fn check_label(label: &str) -> Api<()> {
    if label.len() > MAX_LABEL_BYTES || label.chars().any(char::is_control) {
        return Err(refuse(
            StatusCode::BAD_REQUEST,
            "a label is at most 255 bytes of UTF-8 without control characters",
        ));
    }

    Ok(())
}

/// Refuses a `mode` above 4095 (07777), as a mode change does.
fn check_mode(owner: &OwnerQuery) -> Api<()> {
    match owner.mode {
        Some(mode) if mode > MAX_MODE => Err(refuse(
            StatusCode::BAD_REQUEST,
            "mode is in decimal, at most 4095 (07777)",
        )),
        _ => Ok(()),
    }
}

/// Refuses snapshots, branches, restores and diffs on a plain disk.
fn checkpoints(disk: &Disk) -> Api<()> {
    match disk.plain {
        Some(_) => Err(refuse(StatusCode::CONFLICT, CHECKPOINTS_REFUSED)),
        None => Ok(()),
    }
}

/// `commit_shared` for a write that may be conditional: with `if_version` the change is built
/// only while the entry at `names` has that version, checked under the disk lock once every
/// mount sent what it held. Otherwise the answer is 412 with the version it has now, null when it is gone.
async fn commit_if<'a>(
    disk: &Disk,
    names: &[Vec<u8>],
    if_version: &Option<String>,
    build: impl Fn(&Table) -> Result<Change<'a>, Refusal>,
) -> Api<Committed> {
    let changed: Mutex<Option<Option<String>>> = Mutex::new(None);
    let target = |table: &Table| match if_version {
        Some(wanted) if version(table, names).as_ref() == Some(wanted) => table.resolve(names).ok(),
        _ => None,
    };
    let committed = disk
        .commit_settled(None, target, |table| {
            let current = version(table, names);
            if let Some(wanted) = if_version
                && current.as_ref() != Some(wanted)
            {
                *changed.lock().unwrap_or_else(PoisonError::into_inner) = Some(current);
                return Err(Refusal::new(libc::ECANCELED, "changed"));
            }

            build(table)
        })
        .await;
    let changed = changed.into_inner().unwrap_or_else(PoisonError::into_inner);
    match (committed, changed) {
        (Err(_), Some(current)) => Err(ApiError {
            status: StatusCode::PRECONDITION_FAILED,
            body: json!({ "error": "changed", "version": current }),
        }),
        (committed, _) => Ok(committed?),
    }
}

/// The path of what keeps `names` from being new: the entry there, or the first one above it that is no
/// directory.
fn in_the_way(table: &Table, names: &[Vec<u8>]) -> Option<String> {
    let depth = (1..=names.len()).find(|depth| {
        let found = table.resolve(&names[..*depth]);

        found.is_ok_and(|ino| *depth == names.len() || table.dir(ino).is_err())
    })?;

    Some(format!(
        "/{}",
        String::from_utf8_lossy(&names[..depth].join(&b'/'))
    ))
}

/// Up to `limit` entries below directory `top`, each with its path from there: a directory
/// first, then what is in it, names in byte order. `after` is the path of the entry the page
/// before ended with, which need not be there any more.
fn below(
    table: &Table,
    top: Ino,
    after: Option<&[Vec<u8>]>,
    limit: usize,
) -> Result<Vec<Placed>, Refusal> {
    let mut found = Vec::new();
    // Directories to go through, deepest last: path, inode, and the name to go on after with
    // whether that entry itself is done.
    let mut stack = vec![(Vec::new(), top, None)];
    for (depth, name) in after.unwrap_or_default().iter().enumerate() {
        let Some((path, dir, resume)) = stack.last_mut() else {
            break;
        };
        *resume = Some(name.clone());
        let mut path: Vec<Vec<u8>> = path.clone();
        path.truncate(depth);
        path.push(name.clone());
        match table.dir(*dir)?.get(name) {
            Some(child) if table.dir(*child).is_ok() => stack.push((path, *child, None)),
            _ => break,
        }
    }
    while let Some((path, dir, resume)) = stack.pop() {
        let entries = table.dir(dir)?;
        let from = resume.map_or(Bound::Unbounded, Bound::Excluded);
        let next = entries.range((from, Bound::Unbounded)).next();
        let Some((name, child)) = next else {
            continue;
        };
        if found.len() == limit {
            break;
        }
        let mut at = path.clone();
        at.push(name.clone());
        stack.push((path, dir, Some(name.clone())));
        if table.dir(*child).is_ok() {
            stack.push((at.clone(), *child, None));
        }
        found.push((at, *child));
    }

    Ok(found)
}

/// Splits an API path into names. Empty parts are skipped, so `/a//b/` is `a`, `b`; `.`, `..`
/// and NUL are refused.
pub(super) fn components(path: &str) -> Result<Vec<Vec<u8>>, Refusal> {
    path.split('/')
        .filter(|part| !part.is_empty())
        .map(|part| table::check_name(part.as_bytes()).map(|()| part.as_bytes().to_vec()))
        .collect()
}

/// The 404 for a disk that is not there for a request, with a code for one in the trash.
fn missing(server: &Server, id: &str) -> ApiError {
    match server.trash_of(id) {
        Some(kept) if kept.purging => coded(StatusCode::NOT_FOUND, PURGING, BEING_PURGED),
        Some(_) => coded(StatusCode::NOT_FOUND, "trashed", "the disk is in the trash"),
        None => refuse(StatusCode::NOT_FOUND, "no such disk"),
    }
}

/// The open disk for a request, or the 404 that says it does not exist or is in the trash.
pub(super) async fn existing(server: &Server, id: &str) -> Api<Arc<Disk>> {
    check_disk_id(id)?;

    server.disk(id).await?.ok_or_else(|| missing(server, id))
}

/// `existing` for a call on the files or checkpoints of the disk: refused until it has listed its
/// bucket once.
async fn ready(server: &Server, id: &str) -> Api<Arc<Disk>> {
    let disk = existing(server, id).await?;
    disk.ready()?;

    Ok(disk)
}

/// Where a page of a recursive listing ended, for the next one: opaque to callers.
fn cursor(path: &[Vec<u8>]) -> String {
    URL_SAFE_NO_PAD.encode(path.join(&b'/'))
}

/// Removes the entry at `names` with everything below it, in as many commits as it takes. What
/// others make inside meanwhile goes too. Answers how many entries went.
async fn delete_tree(disk: &Disk, names: &[Vec<u8>]) -> Api<Json<serde_json::Value>> {
    let (name, parents) = names
        .split_last()
        .ok_or_else(|| Refusal::new(libc::EINVAL, "the root cannot be deleted"))?;
    let mut deleted = 0;
    loop {
        let batch = Mutex::new((0, false));
        let committed = disk
            .commit_shared(None, |table| {
                let parent = table.resolve(parents)?;
                let top = *table
                    .dir(parent)?
                    .get(name)
                    .ok_or_else(|| Refusal::new(libc::ENOENT, "no such file or directory"))?;
                let mut entries = Vec::new();
                leaves(table, (parent, name, top), &mut entries);
                let whole = entries
                    .last()
                    .is_some_and(|(dir, last)| *dir == parent && last == name);
                *batch.lock().unwrap_or_else(PoisonError::into_inner) = (entries.len(), whole);
                let unlinks = entries.into_iter().map(|(dir, name)| {
                    LogOp::Change(Op::Unlink {
                        parent: dir,
                        name: name,
                    })
                });

                Ok(Change::Ops(unlinks.collect(), Vec::new()))
            })
            .await?;
        let (count, whole) = batch.into_inner().unwrap_or_else(PoisonError::into_inner);
        deleted += count;
        if whole {
            return Ok(Json(json!({ "seq": committed.seq, "deleted": deleted })));
        }
    }
}

fn file_info(name: &[u8], attr: Attr) -> FileInfo {
    FileInfo {
        name: String::from_utf8_lossy(name).into_owned(),
        ino: attr.ino,
        kind: table::kind_name(attr.kind),
        mode: attr.mode,
        uid: attr.uid,
        gid: attr.gid,
        size: attr.size,
        nlink: attr.nlink,
        mtime_ns: attr.mtime_ns,
        ctime_ns: attr.ctime_ns,
    }
}

/// The ops that make the file at `names` when it is missing, after its missing parent
/// directories, with the file's inode and, when it exists already, its size. A new file takes
/// `owner`'s mode, or the default, and the owner of its parent unless `owner` names one.
fn file_ops(
    table: &Table,
    names: &[Vec<u8>],
    owner: &OwnerQuery,
    now: i64,
) -> Result<(Vec<LogOp>, Ino, Option<u64>), Refusal> {
    let (name, parents) = names
        .split_last()
        .ok_or_else(|| Refusal::new(libc::EISDIR, "the path names the root directory"))?;
    let (mut ops, parent) = parent_ops(table, parents, owner, now)?;
    let found = match parent.is_new {
        true => None,
        false => table.dir(parent.ino)?.get(name).copied(),
    };
    if let Some(ino) = found {
        return Ok((ops, ino, Some(FileView::of(table, ino)?.size)));
    }
    let root = table
        .attr(ROOT_INO)
        .ok_or_else(|| Refusal::new(libc::ENOENT, "the disk has no root"))?;
    ops.push(LogOp::Change(Op::Create {
        parent: parent.ino,
        name: name.clone(),
        ino: parent.next_ino,
        kind: Kind::File,
        mode: owner.mode.unwrap_or(DEFAULT_FILE_MODE & root.mode),
        uid: parent.owner.uid,
        gid: parent.owner.gid,
        target: None,
        mtime_ns: now,
    }));

    Ok((ops, parent.next_ino, None))
}

/// Puts the credentials and the lists of a create in force on a plain disk that is there.
async fn follow(disk: &Disk, plain: &Plain, asked: &PlainRequest) -> Api<()> {
    if let Some(credentials) = &asked.credentials {
        plain.set_credentials(credentials).map_err(bad_bucket)?;
    }
    // A create that names no pattern is of a caller that knows of none: the rule stays.
    let (now, asked) = (plain.config(), &asked.config);
    let patterns = match asked.exclude_patterns.is_empty() {
        true => &now.exclude_patterns,
        false => &asked.exclude_patterns,
    };
    if (&now.exclude, &now.exclude_patterns) != (&asked.exclude, patterns) {
        disk.change_exclude(|config| {
            config.exclude = asked.exclude.clone();
            config.exclude_patterns = patterns.clone();
        })
        .await?;
    }

    Ok(())
}

/// Makes disk `id`, or lists the bucket of one that never got that far. The caller
/// holds its turn alone, and `settled` found no disk that is done.
async fn make_disk(
    server: &Server,
    id: &str,
    owner: &OwnerQuery,
    request: &CreateRequest,
) -> Api<Response> {
    let made_before = server.disk(id).await?.is_some();
    if !made_before {
        if let Some(asked) = &request.plain {
            let keys = asked.credentials.as_ref();
            plain::create(&server.shared, id, &asked.config, keys)
                .await
                .map_err(bad_bucket)?;
        }
        if let Some(asked) = &request.import {
            let keys = asked.credentials.as_ref();
            import::prepare(&server.shared, id, &asked.config, keys)
                .await
                .map_err(bad_bucket)?;
        }
        let root = Owner {
            mode: owner.mode.unwrap_or(DEFAULT_ROOT_MODE),
            uid: owner.uid.unwrap_or(0),
            gid: owner.gid.unwrap_or(0),
        };
        if request.ack == Some(disk::Ack::Store) {
            disk::ack_from_store(server.shared.store.as_ref(), id).await?;
        }
        disk::create(&server.shared, id, root)?;
        if super::fault("crash-after-create") {
            std::process::abort();
        }
        born().await;
        server.learn(id);
    }
    let disk = existing(server, id).await?;
    if let Some(ack) = request.ack.filter(|_| !made_before) {
        disk.set_ack(ack).await?;
    }
    settle(server, &disk, request).await?;
    if let (Some(plain), Some(asked)) = (&disk.plain, &request.plain) {
        if let Some(credentials) = &asked.credentials {
            plain.set_credentials(credentials).map_err(bad_bucket)?;
        }
        plain.list_first(&disk).await.map_err(bad_bucket)?;
    }
    if let (Some(import), Some(asked)) = (&disk.import, &request.import) {
        if let Some(credentials) = &asked.credentials {
            import.set_credentials(credentials).map_err(bad_bucket)?;
        }
        let store = server.shared.store.as_ref();
        import
            .list(&disk, store, &asked.config)
            .await
            .map_err(bad_bucket)?;
    }
    let status = match made_before {
        true => StatusCode::OK,
        false => StatusCode::CREATED,
    };

    Ok((status, created(&disk)).into_response())
}

/// Puts the label and the limits of a create in force. What is in force already is not written again.
async fn settle(server: &Server, disk: &Disk, request: &CreateRequest) -> Api<()> {
    if let Some(label) = &request.label {
        disk.set_label(label).await?;
        server.note_label(&disk.id, Some(label.clone()));
    }
    if let Some(limits) = request.limits {
        let limits = disk::DiskLimits {
            bytes: limits.bytes,
            inodes: limits.inodes,
        };
        disk.set_limits(limits).await?;
    }

    Ok(())
}

/// The disk a create asks for when it is there and done, with what the request sets in force.
/// None when it has yet to be made or to list its bucket for the first time: only a caller
/// that holds the disk's turn alone may do that. 409 for one in the trash or over another
/// bucket, 503 for one that is being purged: its id is free again once that ended.
async fn settled(server: &Server, id: &str, request: &CreateRequest) -> Api<Option<Arc<Disk>>> {
    let conflict = |message: &str| refuse(StatusCode::CONFLICT, message);
    if let Some(kept) = server.trash_of(id) {
        return Err(match kept.purging {
            true => coded(StatusCode::SERVICE_UNAVAILABLE, PURGING, BEING_PURGED),
            false => coded(
                StatusCode::CONFLICT,
                "trashed",
                "the disk is in the trash: undelete it, or delete it with ?purge=1",
            ),
        });
    }
    if !server.knows(id) {
        return Ok(None);
    }
    let Some(disk) = server.disk(id).await? else {
        return Ok(None);
    };
    if let Some(asked) = &request.import {
        let import = disk
            .import
            .as_ref()
            .filter(|import| import.same_source(&asked.config))
            .ok_or_else(|| conflict("disk already exists with another store"))?;
        if !import.listed() {
            return Ok(None);
        }
        if let Some(credentials) = &asked.credentials {
            import.set_credentials(credentials).map_err(bad_bucket)?;
        }
    }
    match (&disk.plain, &request.plain) {
        (_, None) => {}
        (Some(plain), Some(asked)) if same_bucket(&plain.config(), &asked.config) => {
            follow(&disk, plain, asked).await?;
            if plain.unlisted() {
                return Ok(None);
            }
        }
        _ => return Err(conflict("disk already exists with another store")),
    }
    settle(server, &disk, request).await?;

    Ok(Some(disk))
}

fn internal(error: impl std::fmt::Display) -> ApiError {
    disk::storage(error).into()
}

fn is_snapshot_name(name: &str) -> bool {
    let plain = name
        .bytes()
        .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'.' | b'_' | b'-'));

    plain
        && !name.is_empty()
        && name.len() <= MAX_SNAPSHOT_NAME_BYTES
        && !name.starts_with('.')
        && name != "head"
}

pub(super) fn now_ns() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |elapsed| elapsed.as_nanos() as i64)
}

/// The entries at and below `entry` (its directory, name and inode), up to `DELETE_BATCH` of
/// them, in an order they can be removed in: what is in a directory before the directory.
pub(super) fn leaves(table: &Table, entry: (Ino, &[u8], Ino), entries: &mut Vec<(Ino, Vec<u8>)>) {
    let mut stack = vec![(entry.0, entry.1.to_vec(), entry.2, false)];
    while let Some((parent, name, ino, opened)) = stack.pop() {
        if entries.len() == DELETE_BATCH {
            return;
        }
        match table.dir(ino) {
            Ok(children) if !opened && !children.is_empty() => {
                stack.push((parent, name, ino, true));
                let below = children.iter();
                stack.extend(below.map(|(name, child)| (ino, name.clone(), *child, false)));
            }
            _ => entries.push((parent, name)),
        }
    }
}

/// Walks `names` down from the root and returns a create for each directory that is missing,
/// with the last directory. A new directory takes its parent's mode, and its parent's owner
/// unless `owner` names one. `Parent::owner` is what an entry made in that directory takes.
pub(super) fn parent_ops(
    table: &Table,
    names: &[Vec<u8>],
    owner: &OwnerQuery,
    now: i64,
) -> Result<(Vec<LogOp>, Parent), Refusal> {
    let inherited = |ino: Ino| {
        let attr = table
            .attr(ino)
            .ok_or_else(|| Refusal::new(libc::ENOENT, "no such file or directory"))?;

        Ok::<_, Refusal>(Owner {
            mode: attr.mode,
            uid: owner.uid.unwrap_or(attr.uid),
            gid: owner.gid.unwrap_or(attr.gid),
        })
    };
    let mut ops = Vec::new();
    let mut parent = Parent {
        ino: ROOT_INO,
        owner: inherited(ROOT_INO)?,
        is_new: false,
        next_ino: table.next_ino,
    };
    for name in names {
        let found = match parent.is_new {
            true => None,
            false => table.dir(parent.ino)?.get(name).copied(),
        };
        match found {
            Some(ino) => {
                parent.ino = ino;
                parent.owner = inherited(ino)?;
            }
            None => {
                ops.push(LogOp::Change(Op::Create {
                    parent: parent.ino,
                    name: name.clone(),
                    ino: parent.next_ino,
                    kind: Kind::Dir,
                    mode: parent.owner.mode,
                    uid: parent.owner.uid,
                    gid: parent.owner.gid,
                    target: None,
                    mtime_ns: now,
                }));
                parent.ino = parent.next_ino;
                parent.is_new = true;
                parent.next_ino += 1;
            }
        }
    }

    Ok((ops, parent))
}

fn check_disk_id(id: &str) -> Api<()> {
    if !is_disk_id(id) {
        return Err(refuse(
            StatusCode::BAD_REQUEST,
            "disk ids are 1 to 64 of a-z, 0-9 and -",
        ));
    }

    Ok(())
}

/// The import of `disk`, or 409 for a disk made without one.
fn importing(disk: &Disk) -> Api<&Arc<import::Import>> {
    disk.import
        .as_ref()
        .ok_or_else(|| refuse(StatusCode::CONFLICT, "the disk has no import"))
}

/// The path a `cursor` stands for.
fn read_cursor(text: &str) -> Api<Vec<Vec<u8>>> {
    let bytes = URL_SAFE_NO_PAD
        .decode(text)
        .map_err(|_| refuse(StatusCode::BAD_REQUEST, "bad cursor"))?;

    Ok(bytes
        .split(|byte| *byte == b'/')
        .map(<[u8]>::to_vec)
        .collect())
}

/// How long the body of a request with `headers` says it is: without end when it is chunked.
pub(super) fn body_length(headers: &HeaderMap) -> usize {
    let length = headers.get(CONTENT_LENGTH);
    let length = length.and_then(|length| length.to_str().ok()?.parse().ok());

    length.unwrap_or(match headers.contains_key(TRANSFER_ENCODING) {
        true => usize::MAX,
        false => 0,
    })
}

/// Waits until the clock is past the millisecond a disk was made in. So a token for it is stamped with
/// the time as it is, and a disk that has the id after it refuses that token.
async fn born() {
    tokio::time::sleep(Duration::from_millis(1)).await;
}

/// Changes whether disk `id` is in the trash and raises its fence to that of `terms`, in one step. What
/// `fits` asks is checked again here: another server may have written since the caller looked.
async fn change_standing(
    server: &Server,
    id: &str,
    terms: &Terms,
    change: impl Fn(Standing) -> Standing,
) -> Api<()> {
    if super::fault("pause-fence") {
        tokio::time::sleep(FAULT_PAUSE).await;
    }
    let kept = server
        .stand(id, |kept| {
            fits(&kept, terms).ok()?;
            Some(Standing {
                fence: terms.fence.unwrap_or(kept.fence),
                ..change(kept)
            })
        })
        .await?;

    fits(&kept, terms)
}

/// Refuses a time that is not in Unix milliseconds: seconds would revoke nothing.
fn check_millis(time: Option<u64>) -> Api<()> {
    match time.is_some_and(|time| time < FIRST_MILLIS) {
        true => Err(refuse(
            StatusCode::BAD_REQUEST,
            "before and made_before are in Unix milliseconds",
        )),
        false => Ok(()),
    }
}

/// Refuses a fence lower than the disk's, and a purge with `seen` of a disk in the trash, which may come
/// back. One whose purge began does not: that purge is finished, whatever is asked.
fn fits(kept: &Standing, terms: &Terms) -> Api<()> {
    is_not_late(kept, terms)?;
    if terms.seen.is_some() && kept.deleted_at.is_some() && !kept.purging {
        return Err(coded(
            StatusCode::CONFLICT,
            "trashed",
            "the disk is in the trash and may come back: only a purge without if_seq takes it",
        ));
    }

    Ok(())
}

/// Refuses a fence lower than the disk's.
fn is_not_late(kept: &Standing, terms: &Terms) -> Api<()> {
    match terms.fence.is_some_and(|fence| fence < kept.fence) {
        true => Err(ApiError {
            status: StatusCode::CONFLICT,
            body: json!({
                "error": "a later delete or undelete of this disk was accepted",
                "code": "fenced",
                "fence": kept.fence,
            }),
        }),
        false => Ok(()),
    }
}

/// Refuses what is about disks made before `made_before` when `disk` was made in that millisecond or
/// later, or is one that another server took over and may have purged and made again.
async fn is_older(disk: &Disk, terms: &Terms) -> Api<()> {
    let Some(before) = terms.made_before else {
        return Ok(());
    };
    // `tokens_from` is the millisecond after the one it was made in.
    if disk.birth.tokens_from > before {
        return Err(coded(
            StatusCode::CONFLICT,
            "changed",
            "this disk was made at made_before or later",
        ));
    }

    Ok(disk.check_owner().await?)
}

/// The disk `id`, in the trash or not.
async fn there(server: &Server, id: &str) -> Api<Arc<Disk>> {
    let disk = server.open_disk(id).await?;

    disk.ok_or_else(|| refuse(StatusCode::NOT_FOUND, "no such disk"))
}

/// The JSON body of a call that can go without one, whatever the request says that it is.
pub(super) fn optional<T: Default + DeserializeOwned>(body: &[u8]) -> Api<T> {
    match body.is_empty() {
        true => Ok(T::default()),
        false => serde_json::from_slice(body)
            .map_err(|error| refuse(StatusCode::BAD_REQUEST, &format!("bad body: {error}"))),
    }
}

/// `refuse` with a `code` for programs.
fn coded(status: StatusCode, code: &str, message: &str) -> ApiError {
    let mut error = refuse(status, message);
    error.body["code"] = json!(code);

    error
}

fn refuse(status: StatusCode, message: &str) -> ApiError {
    ApiError {
        status: status,
        body: json!({ "error": message }),
    }
}

/// True when two plain configs name the same bucket: store, region and endpoint.
/// One side of a file in a patch, its bytes None when the file is over
/// `patch::MAX_TEXT_BYTES`. None when `ino` is None or a FIFO or a socket, which git has not.
async fn patch_side(
    disk: &Disk,
    table: &Table,
    ino: Option<Ino>,
    path: &str,
) -> Api<Option<patch::Side>> {
    let Some((ino, attr)) = ino.and_then(|ino| Some((ino, table.attr(ino)?))) else {
        return Ok(None);
    };
    if matches!(attr.kind, Kind::Fifo | Kind::Socket | Kind::Whiteout) {
        return Ok(None);
    }
    let symlink = attr.kind == Kind::Symlink;
    let bytes = match attr.kind {
        Kind::Symlink => table.node(ino, None).and_then(|node| node.target),
        _ if attr.size > patch::MAX_TEXT_BYTES => None,
        _ => Some(
            disk.read_view(&FileView::of(table, ino)?, 0, attr.size)
                .await?,
        ),
    };

    Ok(Some(patch::Side {
        path: path.trim_start_matches('/').to_string(),
        mode: patch::git_mode(symlink, attr.mode),
        bytes: bytes,
    }))
}

/// The table a file read looks at: the head, or the checkpoint `at` names (404 when there is
/// no such checkpoint, 409 on a disk in its own bucket).
async fn read_table(disk: &Disk, at: Option<&str>) -> Api<Table> {
    let Some(at) = at else {
        return Ok(disk.head().0);
    };
    checkpoints(disk)?;

    table_at(disk, at).await
}

fn same_bucket(a: &plain::Config, b: &plain::Config) -> bool {
    a.store == b.store && a.region == b.region && a.endpoint == b.endpoint
}

/// The table a diff side names: `head` or a snapshot.
async fn table_at(disk: &Disk, reference: &str) -> Api<Table> {
    if reference == "head" {
        return Ok(disk.head().0);
    }
    if !is_snapshot_name(reference) {
        return Err(refuse(StatusCode::BAD_REQUEST, "bad snapshot name"));
    }

    Ok(disk.snapshot_table(reference).await?.0)
}

/// Takes connections on the admin port under the caps of the mount port, all but the one per
/// peer: its callers are the operator's few hosts, which may open many at once.
fn tls_listener(
    server: Arc<Server>,
    listener: TcpListener,
    acceptor: TlsAcceptor,
) -> io::Result<TlsListener> {
    let address = listener.local_addr()?;
    let (sender, ready) = mpsc::channel(64);
    tokio::spawn(async move {
        loop {
            let Ok((stream, peer)) = listener.accept().await else {
                tokio::time::sleep(Duration::from_millis(100)).await;
                continue;
            };
            let Some(admission) = Admission::enter(&server, peer.ip(), usize::MAX) else {
                continue;
            };
            cut_stuck(&stream, &server.limits);
            let (acceptor, sender) = (acceptor.clone(), sender.clone());
            tokio::spawn(async move {
                if let Ok(Ok(stream)) =
                    tokio::time::timeout(HANDSHAKE_TIMEOUT, acceptor.accept(stream)).await
                {
                    let admitted = Admitted {
                        admission: admission,
                        stream: stream,
                    };
                    let _ = sender.send((admitted, peer)).await;
                }
            });
        }
    });

    Ok(TlsListener {
        address: address,
        ready: ready,
    })
}

/// The ops that write a whole file of `len` bytes at `names`: missing parent directories, then
/// the file, then its bytes. An existing file is emptied first and keeps its inode, which is
/// returned with the ops.
pub(super) fn upload_ops(
    table: &Table,
    names: &[Vec<u8>],
    owner: &OwnerQuery,
    len: u64,
) -> Result<(Vec<LogOp>, Ino), Refusal> {
    let (mut ops, ino, existing) = file_ops(table, names, owner, now_ns())?;
    if existing.is_some() {
        ops.push(LogOp::Change(Op::SetAttr {
            ino: ino,
            mode: owner.mode,
            uid: owner.uid,
            gid: owner.gid,
            size: Some(0),
            atime_ns: None,
            mtime_ns: None,
        }));
    }
    ops.push(LogOp::Write {
        ino: ino,
        offset: 0,
        data_offset: 0,
        len: len,
    });

    Ok((ops, ino))
}

/// The version of the entry at `names`: its inode and its ctime, which every change to the
/// inode moves forward. None when there is no such entry.
fn version(table: &Table, names: &[Vec<u8>]) -> Option<String> {
    let ino = table.resolve(names).ok()?;

    table
        .inodes
        .get(&ino)
        .map(|inode| version_of(ino, inode.ctime_ns))
}

/// A version as callers see it.
pub(super) fn version_of(ino: Ino, ctime_ns: i64) -> String {
    format!("{ino}-{ctime_ns}")
}
