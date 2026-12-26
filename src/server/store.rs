//! The object store behind a deployment and the layout of a disk inside it:
//! `disks/<disk>/{owner, revoked, access, ckpt/<seq>, seg/<first seq>, snap/<name>, children/<disk>}`.

use super::line::Connector;
use anyhow::{Context, bail};
use futures_util::TryStreamExt;
use object_store::aws::AmazonS3Builder;
use object_store::gcp::GoogleCloudStorageBuilder;
use object_store::local::LocalFileSystem;
use object_store::path::Path;
use object_store::prefix::PrefixStore;
use object_store::{ObjectMeta, ObjectStore};
use std::path::PathBuf;
use std::sync::Arc;

/// Who may use the disk besides what its tokens say: `disk::Access` as JSON.
pub fn access(disk: &str) -> Path {
    Path::from(format!("disks/{disk}/access"))
}

/// Marker a branch leaves in each disk whose segments it reads, so that disk is not deleted.
pub fn child(disk: &str, child: &str) -> Path {
    Path::from(format!("disks/{disk}/children/{child}"))
}

pub fn children(disk: &str) -> Path {
    Path::from(format!("disks/{disk}/children"))
}

pub fn ckpt(disk: &str, seq: u64) -> Path {
    Path::from(format!("disks/{disk}/ckpt/{seq:020}"))
}

pub fn ckpts(disk: &str) -> Path {
    Path::from(format!("disks/{disk}/ckpt"))
}

pub fn disk_root(disk: &str) -> Path {
    Path::from(format!("disks/{disk}"))
}

/// The prefix every disk lives under.
pub fn disks() -> Path {
    Path::from("disks")
}

/// Lists every object under `prefix`.
pub async fn list(store: &dyn ObjectStore, prefix: &Path) -> object_store::Result<Vec<ObjectMeta>> {
    store.list(Some(prefix)).try_collect().await
}

/// Opens `s3://bucket/prefix`, `gs://bucket/prefix` or `file:///abs/path`. Credentials, region
/// and endpoint come from the provider's usual environment variables. For `file://` the
/// directory is returned too, so segments can be hard linked into it instead of copied.
/// `sse_kms_key` makes every put to an `s3://` store ask for SSE-KMS with that key.
pub fn open(
    url: &str,
    sse_kms_key: Option<&str>,
) -> anyhow::Result<(Arc<dyn ObjectStore>, Option<PathBuf>)> {
    let parsed = url::Url::parse(url).context("--store is not a URL")?;
    let bucket = format!(
        "{}://{}",
        parsed.scheme(),
        parsed.host_str().unwrap_or_default()
    );
    let prefix = parsed.path().trim_matches('/');
    if sse_kms_key.is_some() && parsed.scheme() != "s3" {
        bail!("--sse-kms-key needs an s3:// store");
    }
    let store: Arc<dyn ObjectStore> = match parsed.scheme() {
        "file" => {
            std::fs::create_dir_all(parsed.path())?;
            let root = std::fs::canonicalize(parsed.path())?;
            return Ok((Arc::new(folder(&root)?), Some(root)));
        }
        "gs" => Arc::new(
            GoogleCloudStorageBuilder::from_env()
                .with_http_connector(Connector)
                .with_url(bucket)
                .build()?,
        ),
        "s3" => {
            let builder = AmazonS3Builder::from_env()
                .with_http_connector(Connector)
                .with_url(bucket);
            let builder = match sse_kms_key {
                Some(key) => builder.with_sse_kms_encryption(key),
                None => builder,
            };
            Arc::new(builder.build()?)
        }
        other => bail!("--store scheme {other} is not supported: use s3://, gs:// or file://"),
    };
    let store = if prefix.is_empty() {
        store
    } else {
        Arc::new(PrefixStore::new(store, prefix))
    };

    Ok((store, None))
}

/// The store in directory `root`. What it answers to have written is on stable storage.
pub fn folder(root: &std::path::Path) -> object_store::Result<LocalFileSystem> {
    let store = LocalFileSystem::new_with_prefix(root)?;

    Ok(store.with_automatic_cleanup(true).with_fsync(true))
}

pub fn owner(disk: &str) -> Path {
    Path::from(format!("disks/{disk}/owner"))
}

/// The most the disk may hold, as `{"bytes": n, "inodes": n}`.
pub fn limits(disk: &str) -> Path {
    Path::from(format!("disks/{disk}/limits"))
}

/// The label an operator gave the disk, as `{"label": "..."}`.
pub fn label(disk: &str) -> Path {
    Path::from(format!("disks/{disk}/label"))
}

/// What the disk held when it was last measured, as `disk::Measured` in JSON.
pub fn usage(disk: &str) -> Path {
    Path::from(format!("disks/{disk}/usage"))
}

/// Which tokens of the disk are revoked, as JSON `{"before": <unix ms>, "subs": [...]}`.
pub fn revoked(disk: &str) -> Path {
    Path::from(format!("disks/{disk}/revoked"))
}

/// Whether the disk is in the trash, and its fence, as `disk::Standing` in JSON.
pub fn standing(disk: &str) -> Path {
    Path::from(format!("disks/{disk}/standing"))
}

pub fn seg(disk: &str, obj: u64) -> Path {
    Path::from(format!("disks/{disk}/seg/{obj:020}"))
}

pub fn segs(disk: &str) -> Path {
    Path::from(format!("disks/{disk}/seg"))
}

pub fn snap(disk: &str, name: &str) -> Path {
    Path::from(format!("disks/{disk}/snap/{name}"))
}

pub fn snaps(disk: &str) -> Path {
    Path::from(format!("disks/{disk}/snap"))
}

/// The number a checkpoint or segment object is named after.
pub fn tail_number(path: &Path) -> Option<u64> {
    path.filename()?.parse().ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A power loss may take nothing back that a `file://` store answered to have, or a disk is left with an
    /// empty checkpoint and does not open.
    #[test]
    fn a_folder_syncs_what_it_writes() {
        let root = tempfile::tempdir().unwrap();
        let (store, _) = open(&format!("file://{}", root.path().display()), None).unwrap();
        assert!(format!("{store:?}").contains("fsync: true"), "{store:?}");
    }
}
