//! `--s3-listen`: an S3-compatible endpoint where every disk is a bucket named by its id, reached
//! with access keys made per disk through the admin API. Writes commit the way the file API's do,
//! so mounts see them at once and quotas, exclude prefixes and read-only keys apply.

use super::admin::{
    ApiError, OwnerQuery, body_length, drain, existing, now_ns, optional, parent_ops, pieces,
    sends_unasked, upload_ops, version_of,
};
use super::budget::{Growing, Pace, SMALL_BYTES};
use super::conn::{Admission, cut_stuck};
use super::disk::{Change, Disk, FileView, KEY_SESSION_PREFIX, Revocation};
use super::table::{LogOp, Refusal, Table, check_name};
use super::{Server, is_disk_id, lock, random_id};
use crate::proto::{Attr, DISK_LISTING, Ino, Kind, Op, ROOT_INO, kid, unix_now, unix_now_ms};
use anyhow::{Context, bail};
use axum::Json;
use axum::body::{Body, Bytes, HttpBody};
use axum::extract::{Path, State};
use axum::http::header::RETRY_AFTER;
use axum::http::{HeaderMap, HeaderValue, StatusCode};
use base64::Engine;
use base64::engine::general_purpose::{STANDARD, URL_SAFE_NO_PAD};
use futures_util::StreamExt;
use hmac::{Hmac, Mac};
use hyper::body::{Frame, Incoming, SizeHint};
use hyper::server::conn::http1;
use hyper::service::service_fn;
use hyper_util::rt::{TokioIo, TokioTimer};
use percent_encoding::{AsciiSet, NON_ALPHANUMERIC, utf8_percent_encode};
use s3s::access::{S3Access, S3AccessContext};
use s3s::auth::{S3Auth, SecretKey};
use s3s::checksum::ChecksumHasher;
use s3s::config::{S3Config, StaticConfigProvider};
use s3s::crypto::{
    Checksum, Crc32, Crc32c, Crc64Nvme, Md5, Sha1, Sha256 as Sha256Sum, Sha512, XxHash3, XxHash64,
    XxHash128,
};
use s3s::dto::{self, ETag, ETagCondition, StreamingBlob, Timestamp};
use s3s::host::{S3Host, VirtualHost};
use s3s::path::S3Path;
use s3s::service::{S3Service, S3ServiceBuilder};
use s3s::validation::NameValidation;
use s3s::{
    HttpError, HttpResponse, S3, S3Error, S3ErrorCode, S3Request, S3Response, S3Result,
    TrailingHeaders, s3_error,
};
use serde::{Deserialize, Serialize};
use serde_json::json;
use sha2::Sha256;
use std::pin::Pin;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, PoisonError};
use std::task::{self, Poll};
use std::time::{Duration, SystemTime, UNIX_EPOCH};
use sync_wrapper::SyncStream;
use tokio::net::TcpListener;
use tokio_rustls::TlsAcceptor;

/// The checksum headers a body may be checked against, as a header or as a trailer.
const CHECKSUMS: [&str; 10] = [
    "x-amz-checksum-crc32",
    "x-amz-checksum-crc32c",
    "x-amz-checksum-crc64nvme",
    "x-amz-checksum-sha1",
    "x-amz-checksum-sha256",
    "x-amz-checksum-sha512",
    "x-amz-checksum-md5",
    "x-amz-checksum-xxhash64",
    "x-amz-checksum-xxhash3",
    "x-amz-checksum-xxhash128",
];
/// Bytes per commit of an object too large for one; a body is read at most this far ahead.
const CHUNK: usize = 16 << 20;
const DIRECTORY_TYPE: &str = "application/x-directory";
const HANDSHAKE_TIMEOUT: Duration = Duration::from_secs(10);
const KEY_INFO: &[u8] = b"file-system-s3-key:";
const MAX_KEYS: usize = 1000;
const MAX_OBJECT_BYTES: u64 = 5 << 30;
const MAX_PART_NUMBER: i32 = 10_000;
const MAX_TTL_SECS: u64 = 365 * 86_400;
const MAX_UPLOAD_BYTES: u64 = 5 << 40;
const MIN_PART_BYTES: u64 = 5 << 20;
/// Operations a read-only key may call. Every other operation counts as a write.
const READS: [&str; 9] = [
    "GetBucketLocation",
    "GetObject",
    "HeadBucket",
    "HeadObject",
    "ListBuckets",
    "ListMultipartUploads",
    "ListObjects",
    "ListObjectsV2",
    "ListParts",
];
/// The directory the endpoint keeps uploads in progress in. It is not listed and keys under it
/// are neither read nor written over S3.
const RESERVED: &[u8] = b".file-system";
/// What a listing with `encoding-type=url` leaves as it is.
const URL_SAFE: &AsciiSet = &NON_ALPHANUMERIC
    .remove(b'-')
    .remove(b'_')
    .remove(b'.')
    .remove(b'~')
    .remove(b'/');

/// An access key as its id spells it: `<disk>.<kid>.<iat_ms>.<exp>.<r|w>.<nonce>`, `exp`
/// in seconds, 0 for none. Its secret is derived from the token secret `kid` names, so the server stores no secret
/// and an id changed by hand has another secret. `s3-<nonce>` is its session on the disk.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AccessKey {
    pub disk: String,
    pub kid: String,
    pub iat_ms: u64,
    pub exp: Option<u64>,
    pub write: bool,
    pub nonce: String,
}

/// Why `admits` refuses a request.
#[derive(Debug, PartialEq, Eq)]
enum Denied {
    OtherDisk,
    Expired,
    Revoked,
    ReadOnly,
}

/// Bucket names are disk ids.
struct DiskIds;

/// `<bucket>.<domain>` is a virtual-hosted request for that bucket; any other host is path-style.
struct Domain(String);

/// The S3 side of the server: object calls, key lookup and access checks over its disks.
#[derive(Clone)]
struct Endpoint {
    server: Arc<Server>,
}

/// An object as Get and Head answer it. `view` is None for a directory marker.
struct Found {
    attr: Attr,
    etag: String,
    view: Option<FileView>,
}

/// The body of a key create. A read-only key only reads; `ttl_secs` bounds its life.
#[derive(Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct KeyRequest {
    read_only: Option<bool>,
    ttl_secs: Option<u64>,
}

/// One listing entry in key order: an object or, with the delimiter, a common prefix.
enum Listed {
    Object(String, Attr),
    Prefix(String),
}

/// What a listing asks for: keys under `prefix` after `after`, grouped at `/` when `grouped`,
/// at most `limit` of them.
struct ListQuery<'a> {
    prefix: &'a str,
    after: &'a str,
    grouped: bool,
    limit: usize,
}

/// A request body, checked at its end against Content-MD5 and the x-amz-checksum-* header or
/// trailer it came with.
struct RequestBody {
    server: Arc<Server>,
    disk: String,
    pace: Pace,
    /// Room for what is held of a body that did not say its length; else `check` took it.
    room: Option<Growing>,
    stream: Option<StreamingBlob>,
    ahead: Vec<u8>,
    ended: bool,
    read: u64,
    limit: u64,
    md5: Option<(Md5, String)>,
    hasher: ChecksumHasher,
    expected: Vec<(&'static str, String)>,
    trailer: Option<TrailingHeaders>,
}

/// A large object while it is written: inode `ino` at `.file-system/tmp/<random>`.
struct Staged {
    names: Vec<Vec<u8>>,
    ino: Ino,
    /// Bytes in it already.
    written: usize,
}

/// Bytes an object is written from, in chunks of at most `CHUNK`. `next` also says whether more
/// follow; `finish` checks what was read once all of it was.
trait Source {
    async fn next(&mut self) -> S3Result<(Vec<u8>, bool)>;

    fn finish(&mut self) -> S3Result<()>;
}

/// What a multipart upload is for, kept as `.file-system/uploads/<id>/key`.
#[derive(Deserialize, Serialize)]
struct UploadRecord {
    key: String,
    mode: Option<u32>,
    uid: Option<u32>,
    gid: Option<u32>,
}

/// Files of a disk read one after another: the parts of an upload, or the source of a copy.
struct Views {
    disk: Arc<Disk>,
    views: Vec<FileView>,
    at: usize,
    offset: u64,
}

impl AccessKey {
    /// The key's id, which `parse` reads back.
    pub fn id(&self) -> String {
        format!(
            "{}.{}.{}.{}.{}.{}",
            self.disk,
            self.kid,
            self.iat_ms,
            self.exp.unwrap_or(0),
            if self.write { "w" } else { "r" },
            self.nonce
        )
    }

    /// Reads a key id. Numbers must be written as `id` writes them, so one key has one id.
    pub fn parse(id: &str) -> Option<AccessKey> {
        let [disk, kid, iat_ms, exp, mode, nonce] = id.split('.').collect::<Vec<_>>()[..] else {
            return None;
        };
        let number = |text: &str| text.parse::<u64>().ok().filter(|n| n.to_string() == text);
        let hex16 = |text: &str| text.len() == 16 && text.bytes().all(|b| b.is_ascii_hexdigit());
        if !is_disk_id(disk) || !hex16(kid) || !hex16(nonce) {
            return None;
        }

        Some(AccessKey {
            disk: disk.to_string(),
            kid: kid.to_string(),
            iat_ms: number(iat_ms)?,
            exp: Some(number(exp)?).filter(|exp| *exp != 0),
            write: match mode {
                "w" => true,
                "r" => false,
                _ => return None,
            },
            nonce: nonce.to_string(),
        })
    }

    /// The session the key's revocation goes by.
    pub fn session(&self) -> String {
        format!("{KEY_SESSION_PREFIX}{}", self.nonce)
    }
}

impl NameValidation for DiskIds {
    fn validate_bucket_name(&self, name: &str) -> bool {
        is_disk_id(name)
    }
}

impl S3Host for Domain {
    fn parse_host_header<'a>(&'a self, host: &'a str) -> S3Result<VirtualHost<'a>> {
        let name = host
            .rsplit_once(':')
            .filter(|(_, port)| port.bytes().all(|b| b.is_ascii_digit()))
            .map_or(host, |(name, _)| name);
        let bucket = name
            .strip_suffix(self.0.as_str())
            .and_then(|rest| rest.strip_suffix('.'))
            .filter(|bucket| !bucket.is_empty());

        Ok(match bucket {
            Some(bucket) => VirtualHost::new(host).with_bucket(bucket),
            None => VirtualHost::new(host),
        })
    }
}

/// The body of a request, of which the rest can still be read once the S3 layer has dropped it.
#[derive(Clone)]
struct SharedBody(Arc<Mutex<Incoming>>);

impl HttpBody for SharedBody {
    type Data = Bytes;
    type Error = hyper::Error;

    fn poll_frame(
        self: Pin<&mut Self>,
        cx: &mut task::Context<'_>,
    ) -> Poll<Option<Result<Frame<Bytes>, hyper::Error>>> {
        Pin::new(&mut *lock(&self.0)).poll_frame(cx)
    }

    fn is_end_stream(&self) -> bool {
        lock(&self.0).is_end_stream()
    }

    fn size_hint(&self) -> SizeHint {
        lock(&self.0).size_hint()
    }
}

#[async_trait::async_trait]
impl S3Access for Endpoint {
    /// Lets a signed request go on, with room in the server's budget for what is held of its body
    /// at once. The room stays with the request until it is answered. An object of unknown length
    /// gets its room as it arrives (`RequestBody`).
    async fn check(&self, cx: &mut S3AccessContext<'_>) -> S3Result<()> {
        let credentials = cx.credentials().ok_or_else(|| {
            s3_error!(AccessDenied, "sign requests with an access key of the disk")
        })?;
        let key = AccessKey::parse(&credentials.access_key)
            .ok_or_else(|| s3_error!(InvalidAccessKeyId))?;
        let bucket = match cx.s3_path() {
            S3Path::Root => None,
            S3Path::Bucket { bucket } | S3Path::Object { bucket, .. } => Some(&**bucket),
        };
        let write = !READS.contains(&cx.s3_op().name());
        let revocation = match self.server.disk(&key.disk).await.map_err(refused)? {
            Some(disk) if key.iat_ms < disk.birth.tokens_from => {
                return Err(s3_error!(
                    AccessDenied,
                    "the key is from before this disk was made"
                ));
            }
            Some(disk) => disk.revocations().borrow().clone(),
            None => return Err(s3_error!(AccessDenied, "the key's disk is gone")),
        };

        admits(&key, bucket, write, unix_now(), &revocation).map_err(denied)?;
        let object = ["PutObject", "UploadPart"].contains(&cx.s3_op().name());
        let held = match body_length(cx.headers()) {
            usize::MAX if object => 0,
            length => length.min(CHUNK + SMALL_BYTES),
        };
        let room = self.server.budget.http.take_soon(&key.disk, held).await;
        cx.extensions_mut()
            .insert(room.map_err(refused)?.map(Arc::new));

        Ok(())
    }
}

#[async_trait::async_trait]
impl S3Auth for Endpoint {
    async fn get_secret_key(&self, access_key: &str) -> S3Result<SecretKey> {
        let key = AccessKey::parse(access_key).ok_or_else(|| s3_error!(InvalidAccessKeyId))?;
        let secret = self
            .server
            .token_secrets
            .iter()
            .find(|secret| kid(secret) == key.kid)
            .ok_or_else(|| {
                s3_error!(
                    InvalidAccessKeyId,
                    "the key was made with a token secret this server no longer holds"
                )
            })?;

        Ok(SecretKey::from(key_secret(secret, access_key)))
    }
}

#[async_trait::async_trait]
impl S3 for Endpoint {
    async fn abort_multipart_upload(
        &self,
        req: S3Request<dto::AbortMultipartUploadInput>,
    ) -> S3Result<S3Response<dto::AbortMultipartUploadOutput>> {
        let input = req.input;
        let disk = self.disk(&input.bucket).await?;
        let id = upload_id(&input.upload_id)?;
        disk.commit_shared(None, |table| {
            Ok(Change::Ops(upload_cleanup(table, id)?, Vec::new()))
        })
        .await
        .map_err(|refusal| no_such_upload(refused(refusal)))?;

        Ok(S3Response::new(dto::AbortMultipartUploadOutput::default()))
    }

    async fn complete_multipart_upload(
        &self,
        req: S3Request<dto::CompleteMultipartUploadInput>,
    ) -> S3Result<S3Response<dto::CompleteMultipartUploadOutput>> {
        let input = req.input;
        let disk = self.disk(&input.bucket).await?;
        let id = upload_id(&input.upload_id)?;
        let (names, _) = served(&input.key)?;
        let parts = input
            .multipart_upload
            .and_then(|upload| upload.parts)
            .unwrap_or_default();
        if parts.is_empty() {
            return Err(s3_error!(MalformedXML, "name at least one part"));
        }
        let (table, _) = disk.head();
        let record = read_upload(&disk, &table, id, &input.key).await?;
        let mut views = Vec::with_capacity(parts.len());
        let mut total = 0u64;
        let mut last = 0;
        for (index, part) in parts.iter().enumerate() {
            let number = part.part_number.unwrap_or(0);
            if number <= last {
                return Err(s3_error!(InvalidPartOrder));
            }
            last = number;
            let path = upload_path(id, number.to_string().as_bytes());
            let ino = table
                .resolve(&path)
                .map_err(|_| s3_error!(InvalidPart, "part {number} was not uploaded"))?;
            let attr = table.attr(ino).ok_or_else(|| s3_error!(InvalidPart))?;
            let etag = version_of(ino, attr.ctime_ns);
            if part.e_tag.as_ref().map(ETag::value) != Some(etag.as_str()) {
                return Err(s3_error!(InvalidPart, "part {number} has another ETag"));
            }
            if index + 1 < parts.len() && attr.size < MIN_PART_BYTES {
                return Err(s3_error!(EntityTooSmall, "part {number} is under 5 MiB"));
            }
            total += attr.size;
            views.push(FileView::of(&table, ino).map_err(refused)?);
        }
        if total > MAX_UPLOAD_BYTES {
            return Err(s3_error!(EntityTooLarge));
        }
        let owner = OwnerQuery {
            mode: record.mode,
            uid: record.uid,
            gid: record.gid,
        };
        let mut source = Views {
            disk: disk.clone(),
            views: views,
            at: 0,
            offset: 0,
        };
        let (_, etag, _) = write_object(&disk, &names, &owner, false, &mut source, |table| {
            upload_cleanup(table, id)
        })
        .await
        .map_err(no_such_upload)?;

        Ok(S3Response::new(dto::CompleteMultipartUploadOutput {
            bucket: Some(input.bucket),
            key: Some(input.key),
            e_tag: Some(ETag::Strong(etag)),
            ..Default::default()
        }))
    }

    async fn copy_object(
        &self,
        req: S3Request<dto::CopyObjectInput>,
    ) -> S3Result<S3Response<dto::CopyObjectOutput>> {
        let owner = owner(&req.headers)?;
        let input = req.input;
        let dto::CopySource::Bucket {
            bucket,
            key,
            version_id,
        } = &input.copy_source
        else {
            return Err(s3_error!(
                NotImplemented,
                "copy from a bucket of this endpoint"
            ));
        };
        if **bucket != input.bucket {
            return Err(s3_error!(AccessDenied, "a copy stays within one disk"));
        }
        let disk = self.disk(&input.bucket).await?;
        let table = table_at(&disk, version_id.as_deref()).await?;
        let found = find(&table, key)?;
        check_etag(
            &found.etag,
            input.copy_source_if_match.as_ref(),
            input.copy_source_if_none_match.as_ref(),
            S3ErrorCode::PreconditionFailed,
        )?;
        let view = found
            .view
            .ok_or_else(|| s3_error!(InvalidRequest, "a directory marker is not copied"))?;
        if view.size > MAX_OBJECT_BYTES {
            return Err(s3_error!(InvalidRequest, "the source is over 5 GiB"));
        }
        let (names, _) = served(&input.key)?;
        let mut source = Views {
            disk: disk.clone(),
            views: vec![view],
            at: 0,
            offset: 0,
        };
        let (_, etag, _) =
            write_object(
                &disk,
                &names,
                &owner,
                false,
                &mut source,
                |_| Ok(Vec::new()),
            )
            .await?;

        Ok(S3Response::new(dto::CopyObjectOutput {
            copy_object_result: Some(dto::CopyObjectResult {
                e_tag: Some(ETag::Strong(etag)),
                last_modified: Some(Timestamp::from(SystemTime::now())),
                ..Default::default()
            }),
            copy_source_version_id: version_id.as_deref().map(str::to_string),
            ..Default::default()
        }))
    }

    async fn create_multipart_upload(
        &self,
        req: S3Request<dto::CreateMultipartUploadInput>,
    ) -> S3Result<S3Response<dto::CreateMultipartUploadOutput>> {
        let owner = owner(&req.headers)?;
        let input = req.input;
        let disk = self.disk(&input.bucket).await?;
        let (_, dir) = served(&input.key)?;
        if dir {
            return Err(s3_error!(
                InvalidArgument,
                "a directory marker is not uploaded in parts"
            ));
        }
        let id = random_id().map_err(internal)?;
        let record = serde_json::to_vec(&UploadRecord {
            key: input.key.clone(),
            mode: owner.mode,
            uid: owner.uid,
            gid: owner.gid,
        })
        .map_err(internal)?;
        let path = upload_path(&id, b"key");
        disk.commit_shared(None, |table| {
            let (ops, _) = upload_ops(table, &path, &OwnerQuery::default(), record.len() as u64)?;
            Ok(Change::Ops(ops, vec![&record[..]]))
        })
        .await
        .map_err(refused)?;

        Ok(S3Response::new(dto::CreateMultipartUploadOutput {
            bucket: Some(input.bucket),
            key: Some(input.key),
            upload_id: Some(id),
            ..Default::default()
        }))
    }

    async fn delete_object(
        &self,
        req: S3Request<dto::DeleteObjectInput>,
    ) -> S3Result<S3Response<dto::DeleteObjectOutput>> {
        let input = req.input;
        let disk = self.disk(&input.bucket).await?;
        let (names, dir) = served(&input.key)?;
        let deleted = match unlink_op(&disk.head().0, &names, dir) {
            Ok(_) => disk
                .commit_shared(None, |table| {
                    Ok(Change::Ops(
                        vec![unlink_op(table, &names, dir)?],
                        Vec::new(),
                    ))
                })
                .await
                .map(|_| ()),
            Err(refusal) => Err(refusal),
        };
        match deleted {
            Err(refusal) if refusal.code == libc::ENOENT => {}
            other => {
                other.map_err(refused)?;
            }
        }

        Ok(S3Response::new(dto::DeleteObjectOutput::default()))
    }

    async fn delete_objects(
        &self,
        req: S3Request<dto::DeleteObjectsInput>,
    ) -> S3Result<S3Response<dto::DeleteObjectsOutput>> {
        let input = req.input;
        let disk = self.disk(&input.bucket).await?;
        let objects = input.delete.objects;
        if objects.len() > MAX_KEYS {
            return Err(s3_error!(MalformedXML, "at most 1000 keys per request"));
        }
        let keys: Vec<(String, Result<(Vec<Vec<u8>>, bool), (String, String)>)> = objects
            .into_iter()
            .map(|object| {
                let names = served(&object.key).map_err(|error| failure(&error));
                (object.key, names)
            })
            .collect();
        let outcomes: Mutex<Vec<Option<(String, String)>>> = Mutex::new(Vec::new());
        let unlinks = |table: &Table| {
            let mut ops = Vec::new();
            let mut found = Vec::new();
            for (_, names) in &keys {
                let outcome = match names {
                    Err(error) => Some(error.clone()),
                    Ok((names, dir)) => match unlink_op(table, names, *dir) {
                        Ok(op) => {
                            ops.push(op);
                            None
                        }
                        Err(refusal) if refusal.code == libc::ENOENT => None,
                        Err(refusal) => Some(failure(&refused(refusal))),
                    },
                };
                found.push(outcome);
            }
            *outcomes.lock().unwrap_or_else(PoisonError::into_inner) = found;
            ops
        };
        if !unlinks(&disk.head().0).is_empty() {
            disk.commit_shared(None, |table| Ok(Change::Ops(unlinks(table), Vec::new())))
                .await
                .map_err(refused)?;
        }
        let outcomes = outcomes
            .into_inner()
            .unwrap_or_else(PoisonError::into_inner);
        let quiet = input.delete.quiet.unwrap_or(false);
        let mut deleted = Vec::new();
        let mut errors = Vec::new();
        for ((key, _), outcome) in keys.into_iter().zip(outcomes) {
            match outcome {
                None if quiet => {}
                None => deleted.push(dto::DeletedObject {
                    key: Some(key),
                    ..Default::default()
                }),
                Some((code, message)) => errors.push(dto::Error {
                    code: Some(code),
                    key: Some(key),
                    message: Some(message),
                    ..Default::default()
                }),
            }
        }

        Ok(S3Response::new(dto::DeleteObjectsOutput {
            deleted: Some(deleted),
            errors: Some(errors),
            ..Default::default()
        }))
    }

    async fn get_bucket_location(
        &self,
        req: S3Request<dto::GetBucketLocationInput>,
    ) -> S3Result<S3Response<dto::GetBucketLocationOutput>> {
        self.disk(&req.input.bucket).await?;

        Ok(S3Response::new(dto::GetBucketLocationOutput::default()))
    }

    async fn get_object(
        &self,
        req: S3Request<dto::GetObjectInput>,
    ) -> S3Result<S3Response<dto::GetObjectOutput>> {
        let input = req.input;
        if input.part_number.is_some() || input.if_modified_since.is_some() {
            return Err(s3_error!(
                NotImplemented,
                "partNumber and If-Modified-Since"
            ));
        }
        if input.if_unmodified_since.is_some() {
            return Err(s3_error!(NotImplemented, "If-Unmodified-Since"));
        }
        let disk = self.disk(&input.bucket).await?;
        let table = table_at(&disk, input.version_id.as_deref()).await?;
        let found = find(&table, &input.key)?;
        check_etag(
            &found.etag,
            input.if_match.as_ref(),
            input.if_none_match.as_ref(),
            S3ErrorCode::NotModified,
        )?;
        let size = found.attr.size;
        let (start, end) = match &input.range {
            Some(range) => {
                let range = range.check(size).map_err(|_| s3_error!(InvalidRange))?;
                (range.start, range.end)
            }
            None => (0, size),
        };
        if let Some(Err(why)) = found.view.as_ref().map(|v| disk.reachable(v, start, end)) {
            return Err(s3_error!(
                ServiceUnavailable,
                "the disk's bucket credentials are {why}"
            ));
        }
        let body = found.view.as_ref().map(|view| {
            let chunks = pieces(self.server.clone(), disk.clone(), view.clone(), start, end);
            StreamingBlob::wrap(SyncStream::new(chunks))
        });

        Ok(S3Response::new(dto::GetObjectOutput {
            accept_ranges: Some("bytes".to_string()),
            body: body,
            cache_control: input.response_cache_control,
            content_disposition: input.response_content_disposition,
            content_encoding: input.response_content_encoding,
            content_language: input.response_content_language,
            content_length: Some((end - start) as i64),
            content_range: input
                .range
                .map(|_| format!("bytes {start}-{}/{size}", end.saturating_sub(1))),
            content_type: Some(
                input
                    .response_content_type
                    .unwrap_or_else(|| content_type(&input.key, &found)),
            ),
            e_tag: Some(ETag::Strong(found.etag)),
            last_modified: Some(modified(&found.attr)),
            version_id: input.version_id,
            ..Default::default()
        }))
    }

    async fn head_bucket(
        &self,
        req: S3Request<dto::HeadBucketInput>,
    ) -> S3Result<S3Response<dto::HeadBucketOutput>> {
        self.disk(&req.input.bucket).await?;

        Ok(S3Response::new(dto::HeadBucketOutput::default()))
    }

    async fn head_object(
        &self,
        req: S3Request<dto::HeadObjectInput>,
    ) -> S3Result<S3Response<dto::HeadObjectOutput>> {
        let input = req.input;
        if input.part_number.is_some()
            || input.if_modified_since.is_some()
            || input.if_unmodified_since.is_some()
        {
            return Err(s3_error!(NotImplemented, "partNumber and date conditions"));
        }
        let disk = self.disk(&input.bucket).await?;
        let table = table_at(&disk, input.version_id.as_deref()).await?;
        let found = find(&table, &input.key)?;
        check_etag(
            &found.etag,
            input.if_match.as_ref(),
            input.if_none_match.as_ref(),
            S3ErrorCode::NotModified,
        )?;

        Ok(S3Response::new(dto::HeadObjectOutput {
            accept_ranges: Some("bytes".to_string()),
            content_length: Some(found.attr.size as i64),
            content_type: Some(
                input
                    .response_content_type
                    .unwrap_or_else(|| content_type(&input.key, &found)),
            ),
            e_tag: Some(ETag::Strong(found.etag.clone())),
            last_modified: Some(modified(&found.attr)),
            version_id: input.version_id,
            ..Default::default()
        }))
    }

    async fn list_buckets(
        &self,
        req: S3Request<dto::ListBucketsInput>,
    ) -> S3Result<S3Response<dto::ListBucketsOutput>> {
        let key = req
            .credentials
            .as_ref()
            .and_then(|credentials| AccessKey::parse(&credentials.access_key))
            .ok_or_else(|| s3_error!(AccessDenied))?;

        let disk = self.disk(&key.disk).await?;
        let created = disk.head().0.attr(ROOT_INO).map(|root| modified(&root));

        Ok(S3Response::new(dto::ListBucketsOutput {
            buckets: Some(vec![dto::Bucket {
                creation_date: created,
                name: Some(key.disk),
                ..Default::default()
            }]),
            ..Default::default()
        }))
    }

    async fn list_multipart_uploads(
        &self,
        req: S3Request<dto::ListMultipartUploadsInput>,
    ) -> S3Result<S3Response<dto::ListMultipartUploadsOutput>> {
        let input = req.input;
        let disk = self.disk(&input.bucket).await?;
        let (table, _) = disk.head();
        let prefix = input.prefix.clone().unwrap_or_default();
        let marker = (
            input.key_marker.clone().unwrap_or_default(),
            input.upload_id_marker.clone().unwrap_or_default(),
        );
        let limit = input
            .max_uploads
            .map_or(MAX_KEYS, |max| max.clamp(0, 1000) as usize);
        let mut uploads = Vec::new();
        let entries = table
            .resolve(&[RESERVED.to_vec(), b"uploads".to_vec()])
            .and_then(|dir| table.dir(dir).cloned())
            .unwrap_or_default();
        for (name, ino) in entries {
            let Ok(id) = String::from_utf8(name) else {
                continue;
            };
            let Ok(record) = read_upload_any(&disk, &table, &id).await else {
                continue;
            };
            let after = (record.key.clone(), id.clone()) > marker;
            if record.key.starts_with(&prefix) && after {
                let initiated = table.attr(ino).map(|attr| modified(&attr));
                uploads.push((record.key, id, initiated));
            }
        }
        uploads.sort_by(|a, b| (&a.0, &a.1).cmp(&(&b.0, &b.1)));
        let truncated = uploads.len() > limit;
        uploads.truncate(limit);
        let next = uploads.last().map(|(key, id, _)| (key.clone(), id.clone()));

        Ok(S3Response::new(dto::ListMultipartUploadsOutput {
            bucket: Some(input.bucket),
            is_truncated: Some(truncated),
            key_marker: input.key_marker,
            max_uploads: Some(limit as i32),
            next_key_marker: next
                .as_ref()
                .filter(|_| truncated)
                .map(|next| next.0.clone()),
            next_upload_id_marker: next.filter(|_| truncated).map(|next| next.1),
            prefix: input.prefix,
            upload_id_marker: input.upload_id_marker,
            uploads: Some(
                uploads
                    .into_iter()
                    .map(|(key, id, initiated)| dto::MultipartUpload {
                        initiated: initiated,
                        key: Some(key),
                        upload_id: Some(id),
                        ..Default::default()
                    })
                    .collect(),
            ),
            ..Default::default()
        }))
    }

    async fn list_objects_v2(
        &self,
        req: S3Request<dto::ListObjectsV2Input>,
    ) -> S3Result<S3Response<dto::ListObjectsV2Output>> {
        let input = req.input;
        let disk = self.disk(&input.bucket).await?;
        let grouped = match input.delimiter.as_deref() {
            None | Some("") => false,
            Some("/") => true,
            Some(_) => return Err(s3_error!(InvalidArgument, "the only delimiter is /")),
        };
        let token = match &input.continuation_token {
            Some(token) => Some(
                URL_SAFE_NO_PAD
                    .decode(token)
                    .ok()
                    .and_then(|key| String::from_utf8(key).ok())
                    .ok_or_else(|| s3_error!(InvalidArgument, "bad continuation token"))?,
            ),
            None => None,
        };
        let max_keys = input
            .max_keys
            .map_or(MAX_KEYS, |max| max.clamp(0, 1000) as usize);
        let prefix = input.prefix.clone().unwrap_or_default();
        let after = token
            .as_deref()
            .or(input.start_after.as_deref())
            .unwrap_or("");
        let (table, _) = disk.head();
        let mut listed = Vec::new();
        if max_keys > 0 {
            let query = ListQuery {
                prefix: &prefix,
                after: after,
                grouped: grouped,
                limit: max_keys + 1,
            };
            walk(&table, ROOT_INO, "", &query, &mut listed).map_err(refused)?;
        }
        let truncated = listed.len() > max_keys;
        listed.truncate(max_keys);
        let next = listed.last().filter(|_| truncated).map(|last| match last {
            Listed::Object(key, _) | Listed::Prefix(key) => URL_SAFE_NO_PAD.encode(key),
        });
        let url = input
            .encoding_type
            .as_ref()
            .is_some_and(|encoding| encoding.as_str() == dto::EncodingType::URL);
        let encode = |text: String| match url {
            true => utf8_percent_encode(&text, URL_SAFE).to_string(),
            false => text,
        };
        let mut contents = Vec::new();
        let mut prefixes = Vec::new();
        let count = listed.len() as i32;
        for entry in listed {
            match entry {
                Listed::Object(key, attr) => contents.push(dto::Object {
                    e_tag: Some(ETag::Strong(version_of(attr.ino, attr.ctime_ns))),
                    key: Some(encode(key)),
                    last_modified: Some(modified(&attr)),
                    size: Some(match attr.kind {
                        Kind::File => attr.size as i64,
                        _ => 0,
                    }),
                    ..Default::default()
                }),
                Listed::Prefix(prefix) => prefixes.push(dto::CommonPrefix {
                    prefix: Some(encode(prefix)),
                }),
            }
        }

        Ok(S3Response::new(dto::ListObjectsV2Output {
            common_prefixes: Some(prefixes),
            contents: Some(contents),
            continuation_token: input.continuation_token,
            delimiter: input.delimiter,
            encoding_type: input.encoding_type,
            is_truncated: Some(truncated),
            key_count: Some(count),
            max_keys: Some(max_keys as i32),
            name: Some(input.bucket),
            next_continuation_token: next,
            prefix: Some(encode(prefix)),
            start_after: input.start_after.map(encode),
            ..Default::default()
        }))
    }

    async fn list_parts(
        &self,
        req: S3Request<dto::ListPartsInput>,
    ) -> S3Result<S3Response<dto::ListPartsOutput>> {
        let input = req.input;
        let disk = self.disk(&input.bucket).await?;
        let id = upload_id(&input.upload_id)?;
        let (table, _) = disk.head();
        read_upload(&disk, &table, id, &input.key).await?;
        let dir = table
            .resolve(&upload_path(id, b"")[..3])
            .map_err(|_| s3_error!(NoSuchUpload))?;
        let marker = input.part_number_marker.unwrap_or(0);
        let limit = input
            .max_parts
            .map_or(MAX_KEYS, |max| max.clamp(0, 1000) as usize);
        let mut parts: Vec<(i32, Attr)> = table
            .dir(dir)
            .map_err(refused)?
            .iter()
            .filter_map(|(name, ino)| {
                let number = std::str::from_utf8(name).ok()?.parse::<i32>().ok()?;
                Some((number, table.attr(*ino)?)).filter(|(number, _)| *number > marker)
            })
            .collect();
        parts.sort_by_key(|(number, _)| *number);
        let truncated = parts.len() > limit;
        parts.truncate(limit);

        Ok(S3Response::new(dto::ListPartsOutput {
            bucket: Some(input.bucket),
            is_truncated: Some(truncated),
            key: Some(input.key),
            max_parts: Some(limit as i32),
            next_part_number_marker: parts.last().filter(|_| truncated).map(|part| part.0),
            part_number_marker: input.part_number_marker,
            parts: Some(
                parts
                    .into_iter()
                    .map(|(number, attr)| dto::Part {
                        e_tag: Some(ETag::Strong(version_of(attr.ino, attr.ctime_ns))),
                        last_modified: Some(modified(&attr)),
                        part_number: Some(number),
                        size: Some(attr.size as i64),
                        ..Default::default()
                    })
                    .collect(),
            ),
            upload_id: Some(input.upload_id),
            ..Default::default()
        }))
    }

    async fn put_object(
        &self,
        req: S3Request<dto::PutObjectInput>,
    ) -> S3Result<S3Response<dto::PutObjectOutput>> {
        let owner = owner(&req.headers)?;
        let input = req.input;
        let disk = self.disk(&input.bucket).await?;
        let (names, dir) = served(&input.key)?;
        if input.content_length.unwrap_or(0) as u64 > MAX_OBJECT_BYTES {
            return Err(s3_error!(
                EntityTooLarge,
                "an object is at most 5 GiB; upload in parts"
            ));
        }
        let mut body = RequestBody::new(
            (&self.server, &input.bucket),
            &req.headers,
            input.body,
            input.content_md5,
            req.trailing_headers,
            MAX_OBJECT_BYTES,
        )?;
        let (if_match, if_none_match) = (input.if_match, input.if_none_match);
        if dir {
            let (data, _) = body.next().await?;
            if !data.is_empty() {
                return Err(s3_error!(
                    InvalidRequest,
                    "a key ending in / makes a directory and has no body"
                ));
            }
            body.finish()?;
            disk.commit_shared(None, |table| {
                check_put(table, &names, if_match.as_ref(), if_none_match.as_ref())?;
                Ok(Change::Ops(
                    parent_ops(table, &names, &owner, now_ns())?.0,
                    Vec::new(),
                ))
            })
            .await
            .map_err(refused)?;
            return Ok(S3Response::new(dto::PutObjectOutput::default()));
        }
        let (_, etag, size) = write_object(
            &disk,
            &names,
            &owner,
            if_match.is_some(),
            &mut body,
            |table| {
                check_put(table, &names, if_match.as_ref(), if_none_match.as_ref())?;
                Ok(Vec::new())
            },
        )
        .await?;

        Ok(S3Response::new(dto::PutObjectOutput {
            e_tag: Some(ETag::Strong(etag)),
            size: Some(size as i64),
            ..Default::default()
        }))
    }

    async fn upload_part(
        &self,
        req: S3Request<dto::UploadPartInput>,
    ) -> S3Result<S3Response<dto::UploadPartOutput>> {
        let input = req.input;
        let disk = self.disk(&input.bucket).await?;
        let id = upload_id(&input.upload_id)?;
        if !(1..=MAX_PART_NUMBER).contains(&input.part_number) {
            return Err(s3_error!(InvalidArgument, "part numbers are 1 to 10000"));
        }
        read_upload(&disk, &disk.head().0, id, &input.key).await?;
        let mut body = RequestBody::new(
            (&self.server, &input.bucket),
            &req.headers,
            input.body,
            input.content_md5,
            req.trailing_headers,
            MAX_OBJECT_BYTES,
        )?;
        let names = upload_path(id, input.part_number.to_string().as_bytes());
        let record = upload_path(id, b"key");
        let written = write_object(
            &disk,
            &names,
            &OwnerQuery::default(),
            false,
            &mut body,
            |table| {
                table.resolve(&record)?;
                Ok(Vec::new())
            },
        )
        .await;
        let (_, etag, _) = written.map_err(no_such_upload)?;

        Ok(S3Response::new(dto::UploadPartOutput {
            e_tag: Some(ETag::Strong(etag)),
            ..Default::default()
        }))
    }
}

impl Endpoint {
    /// The disk a bucket names, opened.
    async fn disk(&self, bucket: &str) -> S3Result<Arc<Disk>> {
        let disk = self.server.disk(bucket).await.map_err(refused)?;
        let disk = disk.ok_or_else(|| s3_error!(NoSuchBucket))?;
        disk.ready().map_err(refused)?;

        Ok(disk)
    }
}

impl RequestBody {
    /// Reads `body` of at most `limit` bytes, hashing what `headers` and its trailer ask to be
    /// checked: Content-MD5, x-amz-checksum-* headers, and those x-amz-trailer names.
    fn new(
        (server, disk): (&Arc<Server>, &str),
        headers: &HeaderMap,
        body: Option<StreamingBlob>,
        content_md5: Option<String>,
        trailer: Option<TrailingHeaders>,
        limit: u64,
    ) -> S3Result<RequestBody> {
        let trailed = headers
            .get("x-amz-trailer")
            .and_then(|value| value.to_str().ok())
            .unwrap_or_default();
        let named = |name: &str| {
            let mut trailed = trailed.split(',').map(str::trim);
            headers.contains_key(name) || trailed.any(|named| named.eq_ignore_ascii_case(name))
        };
        let hasher = ChecksumHasher {
            crc32: named(CHECKSUMS[0]).then(Crc32::new),
            crc32c: named(CHECKSUMS[1]).then(Crc32c::new),
            crc64nvme: named(CHECKSUMS[2]).then(Crc64Nvme::new),
            sha1: named(CHECKSUMS[3]).then(Sha1::new),
            sha256: named(CHECKSUMS[4]).then(Sha256Sum::new),
            sha512: named(CHECKSUMS[5]).then(Sha512::new),
            md5: named(CHECKSUMS[6]).then(Md5::new),
            xxhash64: named(CHECKSUMS[7]).then(XxHash64::new),
            xxhash3: named(CHECKSUMS[8]).then(XxHash3::new),
            xxhash128: named(CHECKSUMS[9]).then(XxHash128::new),
        };
        let expected = CHECKSUMS
            .iter()
            .filter_map(|name| {
                let value = headers.get(*name)?.to_str().ok()?;
                Some((*name, value.to_string()))
            })
            .collect();

        Ok(RequestBody {
            server: server.clone(),
            disk: disk.to_string(),
            pace: Pace::new(server.limits.idle),
            room: (body_length(headers) == usize::MAX).then(Growing::default),
            stream: body,
            ahead: Vec::new(),
            ended: false,
            read: 0,
            limit: limit,
            md5: content_md5.map(|expected| (Md5::new(), expected)),
            hasher: hasher,
            expected: expected,
            trailer: trailer,
        })
    }
}

impl Source for RequestBody {
    async fn next(&mut self) -> S3Result<(Vec<u8>, bool)> {
        while self.ahead.len() <= CHUNK && !self.ended {
            let Some(stream) = self.stream.as_mut() else {
                self.ended = true;
                break;
            };
            let next = self.pace.wait(stream.next()).await;
            match next.ok_or_else(|| s3_error!(RequestTimeout, "the body arrives too slowly"))? {
                Some(Ok(bytes)) => {
                    self.pace.brought(bytes.len());
                    self.read += bytes.len() as u64;
                    if self.read > self.limit {
                        return Err(s3_error!(EntityTooLarge));
                    }
                    if let Some(room) = self.room.as_mut() {
                        let (pool, held) = (&self.server.budget.http, self.ahead.len());
                        room.reach(pool, &self.disk, held + bytes.len(), CHUNK + SMALL_BYTES)
                            .await
                            .map_err(refused)?;
                    }
                    self.hasher.update(&bytes);
                    if let Some((md5, _)) = self.md5.as_mut() {
                        md5.update(&bytes);
                    }
                    self.ahead.extend_from_slice(&bytes);
                }
                Some(Err(error)) => return Err(s3_error!(IncompleteBody, "{error}")),
                None => self.ended = true,
            }
        }
        let rest = self.ahead.split_off(self.ahead.len().min(CHUNK));
        let chunk = std::mem::replace(&mut self.ahead, rest);

        Ok((chunk, !self.ended || !self.ahead.is_empty()))
    }

    fn finish(&mut self) -> S3Result<()> {
        if let Some((md5, expected)) = self.md5.take()
            && STANDARD.encode(md5.finalize()) != expected
        {
            return Err(s3_error!(BadDigest, "the body does not match Content-MD5"));
        }
        let computed = std::mem::take(&mut self.hasher).finalize();
        let sums = [
            computed.checksum_crc32,
            computed.checksum_crc32c,
            computed.checksum_crc64nvme,
            computed.checksum_sha1,
            computed.checksum_sha256,
            computed.checksum_sha512,
            computed.checksum_md5,
            computed.checksum_xxhash64,
            computed.checksum_xxhash3,
            computed.checksum_xxhash128,
        ];
        for (name, sum) in CHECKSUMS.iter().zip(sums) {
            let Some(sum) = sum else {
                continue;
            };
            let header = self
                .expected
                .iter()
                .find(|(expected, _)| expected == name)
                .map(|(_, value)| value.clone());
            let trailed = || {
                self.trailer.as_ref().and_then(|trailer| {
                    trailer
                        .read(|headers| {
                            headers
                                .get(*name)
                                .and_then(|value| value.to_str().ok())
                                .map(str::to_string)
                        })
                        .flatten()
                })
            };
            if header
                .or_else(trailed)
                .is_some_and(|expected| expected != sum)
            {
                return Err(s3_error!(BadDigest, "the body does not match {name}"));
            }
        }

        Ok(())
    }
}

impl Source for Views {
    async fn next(&mut self) -> S3Result<(Vec<u8>, bool)> {
        let mut chunk = Vec::new();
        while chunk.len() < CHUNK && self.at < self.views.len() {
            let view = &self.views[self.at];
            let want = ((CHUNK - chunk.len()) as u64).min(view.size - self.offset);
            if want > 0 {
                let data = self
                    .disk
                    .read_view(view, self.offset, want)
                    .await
                    .map_err(refused)?;
                if data.len() as u64 != want {
                    return Err(s3_error!(InternalError, "a source file was cut short"));
                }
                self.offset += want;
                chunk.extend_from_slice(&data);
            }
            if self.offset >= view.size {
                self.at += 1;
                self.offset = 0;
            }
        }

        Ok((chunk, self.at < self.views.len()))
    }

    fn finish(&mut self) -> S3Result<()> {
        Ok(())
    }
}

/// Binds `--s3-listen`. A plaintext bind beyond loopback is refused without `--insecure`, as for
/// the other ports.
pub(super) async fn bind(
    address: Option<&str>,
    tls: bool,
    insecure: bool,
) -> anyhow::Result<Option<TcpListener>> {
    let Some(address) = address else {
        return Ok(None);
    };
    let listener = TcpListener::bind(address)
        .await
        .with_context(|| format!("cannot listen on {address}"))?;
    let local = listener.local_addr()?;
    if !tls && !local.ip().is_loopback() && !insecure {
        bail!(
            "{local} is reachable from other hosts and would carry object data in the clear: give --tls-cert and --tls-key, or --insecure"
        );
    }
    println!("file-system: serving S3 on {local}");

    Ok(Some(listener))
}

/// Makes an access key for disk `id` and answers it with its secret, this once: the server keeps
/// neither and derives the secret again from the key id when the key is used.
pub(super) async fn create_key(
    State(server): State<Arc<Server>>,
    Path(id): Path<String>,
    body: Bytes,
) -> Result<Json<serde_json::Value>, ApiError> {
    let request: KeyRequest = optional(&body)?;
    if request
        .ttl_secs
        .is_some_and(|ttl| ttl == 0 || ttl > MAX_TTL_SECS)
    {
        return Err(Refusal::new(libc::EINVAL, "ttl_secs is 1 to 31536000 (a year)").into());
    }
    let disk = existing(&server, &id).await?;
    let secret = &server.token_secrets[0];
    let key = AccessKey {
        disk: id,
        kid: kid(secret),
        iat_ms: unix_now_ms().max(disk.tokens_from()),
        exp: request.ttl_secs.map(|ttl| unix_now() + ttl),
        write: !request.read_only.unwrap_or(false),
        nonce: random_id().map_err(super::disk::storage)?[..16].to_string(),
    };
    let access_key_id = key.id();

    Ok(Json(json!({
        "access_key_id": access_key_id,
        "secret_access_key": key_secret(secret, &access_key_id),
        "read_only": !key.write,
        "expires_at": key.exp,
        "session": key.session(),
    })))
}

/// Revokes an access key of disk `id` for good: its session joins the disk's revoked ones.
pub(super) async fn delete_key(
    State(server): State<Arc<Server>>,
    Path((id, key)): Path<(String, String)>,
) -> Result<StatusCode, ApiError> {
    let disk = existing(&server, &id).await?;
    let key = AccessKey::parse(&key)
        .filter(|key| key.disk == id)
        .ok_or_else(|| Refusal::new(libc::ENOENT, "no such key on this disk"))?;
    disk.revoke(None, Some(&key.session())).await?;

    Ok(StatusCode::NO_CONTENT)
}

/// Serves S3 on `listener` forever, over TLS when an acceptor is given. Without a listener it
/// waits forever, so the server's other ports run alone.
pub(super) async fn serve(
    server: Arc<Server>,
    listener: Option<TcpListener>,
    domain: Option<String>,
    tls: Option<TlsAcceptor>,
) -> anyhow::Result<()> {
    let Some(listener) = listener else {
        return std::future::pending().await;
    };
    let endpoint = Endpoint {
        server: server.clone(),
    };
    let mut builder = S3ServiceBuilder::new(endpoint.clone());
    builder.set_auth(endpoint.clone());
    builder.set_access(endpoint);
    builder.set_validation(DiskIds);
    let mut config = S3Config::default();
    config.xml_max_body_size = CHUNK;
    config.form_max_fields_size = 0;
    config.allow_post_signature = false;
    // A client's x-id does not choose the operation: the request alone does.
    config.operation_id_routing = false;
    // `RequestBody` holds the size limit, and takes room as it reads when no length came with the request.
    config.put_object_max_size = None;
    config.normalize_content_length = false;
    builder.set_config(Arc::new(StaticConfigProvider::new(Arc::new(config))));
    if let Some(domain) = domain {
        builder.set_host(Domain(domain));
    }
    let service = builder.build();
    loop {
        let Ok((stream, peer)) = listener.accept().await else {
            tokio::time::sleep(Duration::from_millis(100)).await;
            continue;
        };
        let most = server.limits.max_handshakes_per_ip;
        let Some(admission) = Admission::enter(&server, peer.ip(), most) else {
            continue;
        };
        cut_stuck(&stream, &server.limits);
        let (server, service, tls) = (server.clone(), service.clone(), tls.clone());
        let admission = Mutex::new(admission);
        let service = service_fn(move |request: hyper::Request<Incoming>| {
            let mut admission = admission.lock().unwrap_or_else(PoisonError::into_inner);
            admission.greeted();
            answer(service.clone(), server.limits.idle, request)
        });
        tokio::spawn(async move {
            let mut http = http1::Builder::new();
            http.timer(TokioTimer::new())
                .header_read_timeout(HANDSHAKE_TIMEOUT);
            let _ = match tls {
                Some(acceptor) => {
                    let handshake =
                        tokio::time::timeout(HANDSHAKE_TIMEOUT, acceptor.accept(stream));
                    let Ok(Ok(stream)) = handshake.await else {
                        return;
                    };
                    http.serve_connection(TokioIo::new(stream), service).await
                }
                None => http.serve_connection(TokioIo::new(stream), service).await,
            };
        });
    }
}

/// Answers one request. One that found no room gets its answer after the rest of its body, as over the file
/// API, see `drain`.
async fn answer(
    service: S3Service,
    idle: Duration,
    request: hyper::Request<Incoming>,
) -> Result<HttpResponse, HttpError> {
    let sends = sends_unasked(request.headers());
    let (parts, body) = request.into_parts();
    let body = SharedBody(Arc::new(Mutex::new(body)));
    let request = hyper::Request::from_parts(parts, s3s::Body::http_body(body.clone()));
    let answer = service.call(request).await?;
    if answer.status() == StatusCode::SERVICE_UNAVAILABLE && sends {
        drain(
            &mut Body::new(body).into_data_stream(),
            &mut Pace::new(idle),
        )
        .await;
    }

    Ok(answer)
}

/// Whether a request signed with `key` may go on: `bucket` is the disk it names (None for the
/// service root) and `write` whether it changes anything. The signature, and that the key's kid
/// names a secret the server holds, were checked before. `S3.admits` in formal/FileSystem/S3.lean.
fn admits(
    key: &AccessKey,
    bucket: Option<&str>,
    write: bool,
    now: u64,
    revocation: &Revocation,
) -> Result<(), Denied> {
    if bucket.is_some_and(|bucket| bucket != key.disk) {
        return Err(Denied::OtherDisk);
    }
    if key.exp.is_some_and(|exp| exp < now) {
        return Err(Denied::Expired);
    }
    if revocation.refuses(key.iat_ms, Some(&key.session())) {
        return Err(Denied::Revoked);
    }
    if write && !key.write {
        return Err(Denied::ReadOnly);
    }

    Ok(())
}

/// Refuses a read whose `If-Match` the object's ETag fails (412), and one whose `If-None-Match`
/// it meets with `none_match`: 304 for a read, 412 for a copy source.
fn check_etag(
    etag: &str,
    if_match: Option<&ETagCondition>,
    if_none_match: Option<&ETagCondition>,
    none_match: S3ErrorCode,
) -> S3Result<()> {
    let meets = |condition: &ETagCondition| match condition {
        ETagCondition::Any => true,
        ETagCondition::ETag(tag) => tag.value() == etag,
    };
    if if_match.is_some_and(|condition| !meets(condition)) {
        return Err(s3_error!(PreconditionFailed));
    }
    if if_none_match.is_some_and(meets) {
        return Err(S3Error::new(none_match));
    }

    Ok(())
}

/// The conditions of a write, under the disk lock: `If-None-Match: *` while something is at
/// `names`, or `If-Match` with another ETag than the entry's, is refused with 412.
fn check_put(
    table: &Table,
    names: &[Vec<u8>],
    if_match: Option<&ETagCondition>,
    if_none_match: Option<&ETagCondition>,
) -> Result<(), Refusal> {
    let current = table
        .resolve(names)
        .ok()
        .and_then(|ino| Some(version_of(ino, table.attr(ino)?.ctime_ns)));
    let meets = |condition: &ETagCondition| match condition {
        ETagCondition::Any => current.is_some(),
        ETagCondition::ETag(tag) => current.as_deref() == Some(tag.value()),
    };
    if if_none_match.is_some_and(meets) || if_match.is_some_and(|condition| !meets(condition)) {
        return Err(Refusal::new(libc::ECANCELED, "the precondition failed"));
    }

    Ok(())
}

/// What a write at `names` with a condition on it waits for, see `Disk::commit_settled`.
fn edited(names: &[Vec<u8>], settle: bool) -> impl Fn(&Table) -> Option<Ino> {
    move |table| match settle {
        true => table.resolve(names).ok(),
        false => None,
    }
}

/// The content type of a found object: a directory's, else the one its extension names.
fn content_type(key: &str, found: &Found) -> String {
    match found.view {
        None => DIRECTORY_TYPE.to_string(),
        Some(_) => type_of(key),
    }
}

/// The content type that the extension of `key` names.
pub(super) fn type_of(key: &str) -> String {
    mime_guess::from_path(key)
        .first_or_octet_stream()
        .to_string()
}

fn denied(denied: Denied) -> S3Error {
    let message = match denied {
        Denied::OtherDisk => "the key belongs to another disk",
        Denied::Expired => "the key expired",
        Denied::Revoked => "the key was revoked",
        Denied::ReadOnly => "the key is read-only",
    };

    S3Error::with_message(S3ErrorCode::AccessDenied, message)
}

/// The object at `key` in `table`: a file, or a directory when the key ends with `/`. A symbolic
/// link is listed but not served.
/// The code and message of an error, for one key of a DeleteObjects answer.
fn failure(error: &S3Error) -> (String, String) {
    (
        error.code().as_str().to_string(),
        error.message().unwrap_or_default().to_string(),
    )
}

fn find(table: &Table, key: &str) -> S3Result<Found> {
    let (names, dir) = served(key)?;
    let ino = table.resolve(&names).map_err(|_| s3_error!(NoSuchKey))?;
    let attr = table.attr(ino).ok_or_else(|| s3_error!(NoSuchKey))?;
    let view = match (attr.kind, dir) {
        (Kind::File, false) => Some(FileView::of(table, ino).map_err(refused)?),
        (Kind::Dir, true) => None,
        (Kind::Symlink, false) => {
            return Err(s3_error!(
                NotImplemented,
                "symbolic links are not served over S3"
            ));
        }
        _ => return Err(s3_error!(NoSuchKey)),
    };

    Ok(Found {
        attr: attr.clone(),
        etag: version_of(ino, attr.ctime_ns),
        view: view,
    })
}

/// True when the directory holds a file or a link somewhere below: a common prefix S3 would list.
fn has_object(table: &Table, dir: Ino) -> bool {
    let mut dirs = vec![dir];
    while let Some(dir) = dirs.pop() {
        for ino in table
            .dir(dir)
            .into_iter()
            .flat_map(|entries| entries.values())
        {
            match table.attr(*ino).map(|attr| attr.kind) {
                Some(Kind::Dir) => dirs.push(*ino),
                Some(_) => return true,
                None => {}
            }
        }
    }

    false
}

fn internal(error: impl std::fmt::Display) -> S3Error {
    S3Error::with_message(S3ErrorCode::InternalError, error.to_string())
}

/// The names a key splits into and whether it names a directory (it ends with `/`). An empty
/// part, `.`, `..`, NUL or a name over 255 bytes is refused.
fn key_names(key: &str) -> S3Result<(Vec<Vec<u8>>, bool)> {
    let (path, dir) = match key.strip_suffix('/') {
        Some(path) => (path, true),
        None => (key, false),
    };
    let names = path
        .split('/')
        .map(|part| check_name(part.as_bytes()).map(|()| part.as_bytes().to_vec()))
        .collect::<Result<Vec<_>, _>>()
        .map_err(|refusal| match refusal.code {
            libc::ENAMETOOLONG => s3_error!(KeyTooLongError),
            _ => s3_error!(InvalidArgument, "bad key: {}", refusal.message),
        })?;

    Ok((names, dir))
}

/// The secret of an access key: HMAC-SHA256 of its id under the token secret its kid names.
fn key_secret(secret: &[u8], id: &str) -> String {
    let mut mac = Hmac::<Sha256>::new_from_slice(secret).unwrap();
    mac.update(KEY_INFO);
    mac.update(id.as_bytes());

    URL_SAFE_NO_PAD.encode(mac.finalize().into_bytes())
}

fn modified(attr: &Attr) -> Timestamp {
    let since = Duration::from_nanos(attr.mtime_ns.max(0) as u64);

    Timestamp::from(UNIX_EPOCH + since)
}

/// A refusal on a path under an upload is an upload that is gone.
fn no_such_upload(error: S3Error) -> S3Error {
    match error.code() {
        S3ErrorCode::NoSuchKey => s3_error!(NoSuchUpload),
        _ => error,
    }
}

/// Owner headers, as Archil's `x-archil-*` ones: `x-file-system-mode` in octal up to 777, and
/// `x-file-system-uid` and `x-file-system-gid`. A missing one keeps what a file API upload keeps.
fn owner(headers: &HeaderMap) -> S3Result<OwnerQuery> {
    let field = |name: &str, radix: u32| {
        headers
            .get(name)
            .map(|value| {
                value
                    .to_str()
                    .ok()
                    .and_then(|text| u32::from_str_radix(text, radix).ok())
                    .ok_or_else(|| s3_error!(InvalidArgument, "{name} is not a number"))
            })
            .transpose()
    };
    let mode = field("x-file-system-mode", 8)?;
    if mode.is_some_and(|mode| mode > 0o777) {
        return Err(s3_error!(
            InvalidArgument,
            "x-file-system-mode is at most 777"
        ));
    }

    Ok(OwnerQuery {
        mode: mode,
        uid: field("x-file-system-uid", 10)?,
        gid: field("x-file-system-gid", 10)?,
    })
}

/// The rest of a staged write: the remaining chunks into the staged file, then one commit that
/// names it `names` with the owner a file API upload gives it.
async fn place_staged(
    disk: &Disk,
    names: &[Vec<u8>],
    owner: &OwnerQuery,
    settle: bool,
    source: &mut impl Source,
    ready: impl Fn(&Table) -> Result<Vec<LogOp>, Refusal>,
    staged: &Staged,
) -> S3Result<(Ino, String, u64)> {
    let (ino, written) = (staged.ino, staged.written);
    let staged = &staged.names[..];
    let still_staged = |table: &Table| match table.resolve(staged) {
        Ok(found) if found == ino => Ok(()),
        _ => Err(Refusal::new(libc::EIO, "the staged object was removed")),
    };
    let mut size = written as u64;
    loop {
        let (chunk, more) = source.next().await?;
        if !chunk.is_empty() {
            disk.commit_shared(None, |table| {
                still_staged(table)?;
                let write = LogOp::Write {
                    ino: ino,
                    offset: size,
                    data_offset: 0,
                    len: chunk.len() as u64,
                };
                Ok(Change::Ops(vec![write], vec![&chunk[..]]))
            })
            .await
            .map_err(refused)?;
            size += chunk.len() as u64;
        }
        if !more {
            break;
        }
    }
    source.finish()?;
    let committed = disk
        .commit_settled(None, edited(names, settle), |table| {
            still_staged(table)?;
            let extra = ready(table)?;
            let (name, parents) = names
                .split_last()
                .ok_or_else(|| Refusal::new(libc::EINVAL, "no key"))?;
            let replaced = table.resolve(names).ok().and_then(|ino| table.attr(ino));
            if replaced.as_ref().is_some_and(|attr| attr.kind == Kind::Dir) {
                return Err(Refusal::new(libc::EISDIR, "a directory is at that key"));
            }
            let (mut ops, parent) = parent_ops(table, parents, owner, now_ns())?;
            let kept = replaced
                .as_ref()
                .filter(|_| owner.uid.is_none() && owner.gid.is_none());
            ops.push(LogOp::Change(Op::SetAttr {
                ino: ino,
                mode: owner.mode.or(replaced.as_ref().map(|attr| attr.mode)),
                uid: Some(kept.map_or(parent.owner.uid, |attr| attr.uid)),
                gid: Some(kept.map_or(parent.owner.gid, |attr| attr.gid)),
                size: None,
                atime_ns: None,
                mtime_ns: None,
            }));
            ops.push(LogOp::Change(Op::Rename {
                parent: table.resolve(&staged[..2])?,
                name: staged[2].clone(),
                new_parent: parent.ino,
                new_name: name.clone(),
            }));
            ops.extend(extra);
            Ok(Change::Ops(ops, Vec::new()))
        })
        .await
        .map_err(refused)?;

    Ok((ino, version_of(ino, committed.time_ns), size))
}

/// Reads the record of upload `id` and checks it is for `key`.
async fn read_upload(disk: &Disk, table: &Table, id: &str, key: &str) -> S3Result<UploadRecord> {
    let record = read_upload_any(disk, table, id).await?;
    if record.key != key {
        return Err(s3_error!(NoSuchUpload, "the upload is for another key"));
    }

    Ok(record)
}

async fn read_upload_any(disk: &Disk, table: &Table, id: &str) -> S3Result<UploadRecord> {
    let ino = table
        .resolve(&upload_path(id, b"key"))
        .map_err(|_| s3_error!(NoSuchUpload))?;
    let view = FileView::of(table, ino).map_err(refused)?;
    let bytes = disk.read_view(&view, 0, view.size).await.map_err(refused)?;

    serde_json::from_slice(&bytes).map_err(internal)
}

/// The S3 answer to a refusal of the disk.
fn refused(refusal: Refusal) -> S3Error {
    let code = match refusal.code {
        libc::ENOENT => S3ErrorCode::NoSuchKey,
        libc::EACCES | libc::EPERM | libc::EROFS => S3ErrorCode::AccessDenied,
        libc::ECANCELED => S3ErrorCode::PreconditionFailed,
        libc::EEXIST | libc::ENOTEMPTY | libc::EISDIR | libc::ENOTDIR => {
            S3ErrorCode::InvalidRequest
        }
        DISK_LISTING => S3ErrorCode::ServiceUnavailable,
        libc::EAGAIN | libc::EBUSY | libc::ETIMEDOUT => S3ErrorCode::SlowDown,
        libc::E2BIG => S3ErrorCode::EntityTooLarge,
        libc::ENAMETOOLONG => S3ErrorCode::KeyTooLongError,
        libc::EINVAL => S3ErrorCode::InvalidArgument,
        libc::EDQUOT | libc::ENOSPC => {
            let mut error =
                S3Error::with_message(S3ErrorCode::Custom("QuotaExceeded".into()), refusal.message);
            error.set_status_code(StatusCode::INSUFFICIENT_STORAGE);
            return error;
        }
        _ => S3ErrorCode::InternalError,
    };

    let again = [S3ErrorCode::SlowDown, S3ErrorCode::ServiceUnavailable].contains(&code);
    let mut error = S3Error::with_message(code, refusal.message);
    if again {
        let soon = HeaderValue::from_static("1");
        error.set_headers(HeaderMap::from_iter([(RETRY_AFTER, soon)]));
    }

    error
}

/// The table a read looks at: the head, or the checkpoint a `versionId` names.
async fn table_at(disk: &Disk, version: Option<&str>) -> S3Result<Table> {
    match version.filter(|version| *version != "null") {
        None => Ok(disk.head().0),
        Some(name) if disk.plain.is_none() => disk
            .snapshot_table(name)
            .await
            .map(|(table, _)| table)
            .map_err(|_| s3_error!(NoSuchVersion)),
        Some(_) => Err(s3_error!(
            NoSuchVersion,
            "a disk in its own bucket has no checkpoints"
        )),
    }
}

/// The op that removes the object at `names`: a file or link, or with `dir` an empty directory.
/// ENOENT when there is no such object.
fn unlink_op(table: &Table, names: &[Vec<u8>], dir: bool) -> Result<LogOp, Refusal> {
    let missing = || Refusal::new(libc::ENOENT, "no such key");
    let (name, parents) = names.split_last().ok_or_else(missing)?;
    let parent = table.resolve(parents).map_err(|_| missing())?;
    let ino = *table
        .dir(parent)
        .map_err(|_| missing())?
        .get(name)
        .ok_or_else(missing)?;
    let kind = table.attr(ino).ok_or_else(missing)?.kind;
    if (kind == Kind::Dir) != dir {
        return Err(missing());
    }
    if dir && !table.dir(ino)?.is_empty() {
        return Err(Refusal::new(libc::ENOTEMPTY, "the directory is not empty"));
    }

    Ok(LogOp::Change(Op::Unlink {
        parent: parent,
        name: name.clone(),
    }))
}

/// The ops that remove upload `id` with its parts. ENOENT when it is gone.
fn upload_cleanup(table: &Table, id: &str) -> Result<Vec<LogOp>, Refusal> {
    let uploads = table.resolve(&[RESERVED.to_vec(), b"uploads".to_vec()])?;
    let dir = *table
        .dir(uploads)?
        .get(id.as_bytes())
        .ok_or_else(|| Refusal::new(libc::ENOENT, "no such upload"))?;
    let mut ops: Vec<LogOp> = table
        .dir(dir)?
        .keys()
        .map(|name| {
            LogOp::Change(Op::Unlink {
                parent: dir,
                name: name.clone(),
            })
        })
        .collect();
    ops.push(LogOp::Change(Op::Unlink {
        parent: uploads,
        name: id.as_bytes().to_vec(),
    }));

    Ok(ops)
}

/// An upload id as the endpoint makes them: 32 hex digits.
fn upload_id(id: &str) -> S3Result<&str> {
    match id.len() == 32 && id.bytes().all(|b| b.is_ascii_hexdigit()) {
        true => Ok(id),
        false => Err(s3_error!(NoSuchUpload)),
    }
}

/// `.file-system/uploads/<id>/<name>`.
fn upload_path(id: &str, name: &[u8]) -> Vec<Vec<u8>> {
    vec![
        RESERVED.to_vec(),
        b"uploads".to_vec(),
        id.as_bytes().to_vec(),
        name.to_vec(),
    ]
}

/// Walks the tree in key order from `dir`, whose keys start with `path`, adding entries to `out`
/// until it holds `query.limit`. Siblings sort by key, a directory's ending in `/`, so the walk
/// meets keys in the byte order S3 lists them in. Directories are not objects, and one with no
/// object below is no common prefix either, so a tree emptied over S3 lists as empty.
/// `.file-system/` is skipped.
fn walk(
    table: &Table,
    dir: Ino,
    path: &str,
    query: &ListQuery,
    out: &mut Vec<Listed>,
) -> Result<(), Refusal> {
    let mut entries: Vec<(String, Ino, Attr)> = table
        .dir(dir)?
        .iter()
        .filter_map(|(name, ino)| {
            let name = std::str::from_utf8(name).ok()?;
            let attr = table.attr(*ino)?;
            if matches!(attr.kind, Kind::Fifo | Kind::Socket | Kind::Whiteout) {
                return None;
            }
            let key = match attr.kind {
                Kind::Dir => format!("{path}{name}/"),
                _ => format!("{path}{name}"),
            };
            Some((key, *ino, attr))
        })
        .filter(|(key, ..)| {
            !(path.is_empty() && key.as_bytes().strip_suffix(b"/") == Some(RESERVED))
        })
        .collect();
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    for (key, ino, attr) in entries {
        if out.len() >= query.limit {
            break;
        }
        let is_dir = attr.kind == Kind::Dir;
        let inside = key.starts_with(query.prefix);
        if !(inside || is_dir && query.prefix.starts_with(&key)) {
            continue;
        }
        if !is_dir || (query.grouped && inside && key.len() > query.prefix.len()) {
            if key.as_str() > query.after && (!is_dir || has_object(table, ino)) {
                out.push(match is_dir {
                    true => Listed::Prefix(key),
                    false => Listed::Object(key, attr),
                });
            }
            continue;
        }
        if key.as_str() > query.after || query.after.starts_with(&key) {
            walk(table, ino, &key, query, out)?;
        }
    }

    Ok(())
}

/// The names of a key that is served over S3: not under `.file-system/`.
fn served(key: &str) -> S3Result<(Vec<Vec<u8>>, bool)> {
    let (names, dir) = key_names(key)?;
    if names.first().is_some_and(|first| first == RESERVED) {
        return Err(s3_error!(
            AccessDenied,
            "keys under .file-system/ are kept by the server"
        ));
    }

    Ok((names, dir))
}

/// Writes an object at `names` from `source` and answers its inode, ETag and size. One that fits
/// in a chunk is one commit, as a file API upload; a larger one is staged in `.file-system/tmp` a
/// chunk per commit and renamed into place, so a reader sees the old object or all of the new.
/// `ready` runs under the disk lock in the commit that places the object: it may refuse, and
/// the ops it answers join that commit. With `settle` it has a condition on what is at `names`
/// (`Disk::commit_settled`).
async fn write_object(
    disk: &Disk,
    names: &[Vec<u8>],
    owner: &OwnerQuery,
    settle: bool,
    source: &mut impl Source,
    ready: impl Fn(&Table) -> Result<Vec<LogOp>, Refusal>,
) -> S3Result<(Ino, String, u64)> {
    let (first, more) = source.next().await?;
    let target = AtomicU64::new(0);
    if !more {
        source.finish()?;
        let committed = disk
            .commit_settled(None, edited(names, settle), |table| {
                let mut extra = ready(table)?;
                let (mut ops, ino) = upload_ops(table, names, owner, first.len() as u64)?;
                target.store(ino, Ordering::Relaxed);
                ops.append(&mut extra);
                Ok(Change::Ops(ops, vec![&first[..]]))
            })
            .await
            .map_err(refused)?;
        let ino = target.load(Ordering::Relaxed);

        return Ok((ino, version_of(ino, committed.time_ns), first.len() as u64));
    }
    let staged = vec![
        RESERVED.to_vec(),
        b"tmp".to_vec(),
        random_id().map_err(internal)?.into_bytes(),
    ];
    let mode_only = OwnerQuery {
        mode: owner.mode,
        uid: None,
        gid: None,
    };
    disk.commit_shared(None, |table| {
        let (ops, ino) = upload_ops(table, &staged, &mode_only, first.len() as u64)?;
        target.store(ino, Ordering::Relaxed);
        Ok(Change::Ops(ops, vec![&first[..]]))
    })
    .await
    .map_err(refused)?;
    let staged = Staged {
        names: staged,
        ino: target.load(Ordering::Relaxed),
        written: first.len(),
    };
    let placed = place_staged(disk, names, owner, settle, source, ready, &staged).await;
    if placed.is_err() {
        let _ = disk
            .commit_shared(None, |table| {
                if table.resolve(&staged.names)? != staged.ino {
                    return Err(Refusal::new(libc::ENOENT, "gone"));
                }
                let unlink = unlink_op(table, &staged.names, false)?;
                Ok(Change::Ops(vec![unlink], Vec::new()))
            })
            .await;
    }

    placed
}

#[cfg(test)]
mod tests {
    use super::*;

    fn key(write: bool, exp: Option<u64>) -> AccessKey {
        AccessKey {
            disk: "d1".to_string(),
            kid: "0123456789abcdef".to_string(),
            iat_ms: 100,
            exp: exp,
            write: write,
            nonce: "fedcba9876543210".to_string(),
        }
    }

    #[test]
    fn key_ids_read_back_and_refuse_other_spellings() {
        for key in [key(true, None), key(false, Some(500))] {
            assert_eq!(AccessKey::parse(&key.id()), Some(key));
        }
        let id = key(true, None).id();
        assert_eq!(id, "d1.0123456789abcdef.100.0.w.fedcba9876543210");
        for bad in [
            id.replace(".100.", ".0100."),
            id.replace(".w.", ".x."),
            id.replace("d1.", "D1."),
            format!("{id}.more"),
            id.replace("fedcba9876543210", "fedcba98"),
        ] {
            assert_eq!(AccessKey::parse(&bad), None, "{bad}");
        }
    }

    #[test]
    fn a_changed_key_id_has_another_secret() {
        let secret = b"token-secret-for-tests-at-least-32-bytes";
        let read_only = key(false, None).id();
        assert_ne!(
            key_secret(secret, &read_only),
            key_secret(secret, &key(true, None).id())
        );
        assert_ne!(
            key_secret(secret, &read_only),
            key_secret(b"other", &read_only)
        );
    }

    #[test]
    fn admits_follows_the_model() {
        let none = Revocation::default();
        assert_eq!(
            admits(&key(true, None), Some("d1"), true, 200, &none),
            Ok(())
        );
        assert_eq!(admits(&key(true, None), None, false, 200, &none), Ok(()));
        assert_eq!(
            admits(&key(true, None), Some("d2"), false, 200, &none),
            Err(Denied::OtherDisk)
        );
        assert_eq!(
            admits(&key(true, Some(150)), Some("d1"), false, 200, &none),
            Err(Denied::Expired)
        );
        assert_eq!(
            admits(&key(true, Some(200)), Some("d1"), false, 200, &none),
            Ok(())
        );
        assert_eq!(
            admits(&key(false, None), Some("d1"), true, 200, &none),
            Err(Denied::ReadOnly)
        );
        let mut session = Revocation::default();
        session.subs.insert(key(true, None).session());
        assert_eq!(
            admits(&key(true, None), Some("d1"), false, 200, &session),
            Err(Denied::Revoked)
        );
        let cut = Revocation {
            before: 101,
            ..Default::default()
        };
        assert_eq!(
            admits(&key(true, None), Some("d1"), false, 200, &cut),
            Err(Denied::Revoked)
        );
    }

    #[test]
    fn keys_split_into_names_and_refuse_aliases() {
        assert_eq!(
            key_names("a/b.txt").unwrap(),
            (vec![b"a".to_vec(), b"b.txt".to_vec()], false)
        );
        assert_eq!(key_names("a/").unwrap(), (vec![b"a".to_vec()], true));
        for bad in ["", "/", "a//b", "./a", "a/../b", "/a"] {
            assert!(key_names(bad).is_err(), "{bad}");
        }
        assert!(served(".file-system/uploads/x").is_err());
        assert!(served(".file-systemx").is_ok());
    }
}
