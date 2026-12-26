//! The node plugin: each pod's volume is its own `file-system mount` at the pod's target path, with
//! a token minted for that pod (`sub` is the pod uid) that lasts 24 h and is renewed after 12 h.
//! Unpublishing revokes that session on the disk with the pod's own token (`RevokeSelf`, no
//! admin secret), so a copy of the token is worth nothing.

use crate::csi::node_server::{Node as NodeApi, NodeServer};
use crate::csi::volume_capability::access_mode::Mode;
use crate::csi::{
    NodeGetCapabilitiesRequest, NodeGetCapabilitiesResponse, NodeGetInfoRequest,
    NodeGetInfoResponse, NodePublishVolumeRequest, NodePublishVolumeResponse,
    NodeUnpublishVolumeRequest, NodeUnpublishVolumeResponse,
};
use anyhow::{Context, bail};
use file_system::client::TokenSource;
use file_system::proto::{
    Audience, Claims, MIN_SECRET_BYTES, is_sub, mint_token, read_claims, unix_now, unix_now_ms,
};
use std::collections::HashMap;
use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::Stdio;
use std::sync::{Arc, Mutex};
use std::time::Duration;
use tokio::io::{AsyncBufReadExt, BufReader};
use tokio::process::{Child, Command};
use tonic::{Request, Response, Status};
use zeroize::Zeroizing;

const MOUNT_WAIT: Duration = Duration::from_secs(30);
const POD_UID: &str = "csi.storage.k8s.io/pod.uid";
const RENEW_AFTER_SECONDS: u64 = 12 * 3600;
const RENEW_EVERY: Duration = Duration::from_secs(600);
const TOKEN_TTL_SECONDS: u64 = 24 * 3600;
/// How long `file-system mount` may take to ship what it holds after SIGTERM before it is killed.
const UNMOUNT_WAIT: Duration = Duration::from_secs(25);
/// Life of the token minted only to revoke a session.
const REVOKE_TOKEN_TTL_SECONDS: u64 = 300;

pub struct Node {
    inner: Arc<Inner>,
}

struct Inner {
    file_system: PathBuf,
    ca: Option<PathBuf>,
    cache_dir: PathBuf,
    mounts: Mutex<HashMap<PathBuf, Mount>>,
    node_id: String,
    secret: Zeroizing<Vec<u8>>,
    server: String,
    tls: bool,
    token_dir: PathBuf,
}

/// One pod's mount: its `file-system mount` process and the token file that process reads.
struct Mount {
    child: Child,
    claims: Claims,
    last_error: Arc<Mutex<String>>,
    token_file: PathBuf,
}

/// What `file-system mount` runs with for one publish.
#[derive(Debug, PartialEq)]
struct Plan {
    claims: Claims,
    target: PathBuf,
}

impl Node {
    /// Reads FILE_SYSTEM_SERVER, FILE_SYSTEM_TOKEN_SECRET, FILE_SYSTEM_TLS, FILE_SYSTEM_CA,
    /// FILE_SYSTEM_BIN, FILE_SYSTEM_CSI_TOKEN_DIR, and FILE_SYSTEM_CSI_CACHE_DIR, and starts
    /// renewing tokens. It needs no admin secret.
    pub fn from_env(node_id: String) -> anyhow::Result<Self> {
        let secret = crate::env("FILE_SYSTEM_TOKEN_SECRET")?;
        if secret.len() < MIN_SECRET_BYTES {
            bail!("FILE_SYSTEM_TOKEN_SECRET is shorter than {MIN_SECRET_BYTES} bytes");
        }
        let token_dir = PathBuf::from(
            std::env::var("FILE_SYSTEM_CSI_TOKEN_DIR")
                .unwrap_or_else(|_| "/run/file-system-csi".into()),
        );
        std::fs::create_dir_all(&token_dir)?;
        std::fs::set_permissions(&token_dir, std::fs::Permissions::from_mode(0o700))?;
        let inner = Arc::new(Inner {
            file_system: std::env::var("FILE_SYSTEM_BIN")
                .unwrap_or_else(|_| "file-system".into())
                .into(),
            ca: std::env::var("FILE_SYSTEM_CA").ok().map(PathBuf::from),
            cache_dir: std::env::var("FILE_SYSTEM_CSI_CACHE_DIR")
                .unwrap_or_else(|_| "/var/cache/file-system-csi".into())
                .into(),
            mounts: Mutex::new(HashMap::new()),
            node_id: node_id,
            secret: Zeroizing::new(secret.into_bytes()),
            server: crate::env("FILE_SYSTEM_SERVER")?,
            tls: std::env::var("FILE_SYSTEM_TLS").is_ok_and(|tls| tls == "true" || tls == "1"),
            token_dir: token_dir,
        });
        let renewer = Arc::clone(&inner);
        tokio::spawn(async move {
            loop {
                tokio::time::sleep(RENEW_EVERY).await;
                renewer.renew();
            }
        });

        Ok(Self { inner: inner })
    }
}

pub fn service(node: Node) -> NodeServer<Node> {
    NodeServer::new(node)
}

#[tonic::async_trait]
impl NodeApi for Node {
    async fn node_get_capabilities(
        &self,
        _request: Request<NodeGetCapabilitiesRequest>,
    ) -> Result<Response<NodeGetCapabilitiesResponse>, Status> {
        Ok(Response::new(NodeGetCapabilitiesResponse::default()))
    }

    async fn node_get_info(
        &self,
        _request: Request<NodeGetInfoRequest>,
    ) -> Result<Response<NodeGetInfoResponse>, Status> {
        Ok(Response::new(NodeGetInfoResponse {
            node_id: self.inner.node_id.clone(),
            ..Default::default()
        }))
    }

    async fn node_publish_volume(
        &self,
        request: Request<NodePublishVolumeRequest>,
    ) -> Result<Response<NodePublishVolumeResponse>, Status> {
        let plan = plan(&request.into_inner(), unix_now_ms())
            .map_err(|error| Status::invalid_argument(format!("{error:#}")))?;
        self.inner
            .publish(plan)
            .await
            .map_err(|error| Status::internal(format!("{error:#}")))?;

        Ok(Response::new(NodePublishVolumeResponse {}))
    }

    async fn node_unpublish_volume(
        &self,
        request: Request<NodeUnpublishVolumeRequest>,
    ) -> Result<Response<NodeUnpublishVolumeResponse>, Status> {
        let request = request.into_inner();
        if request.volume_id.is_empty() || request.target_path.is_empty() {
            return Err(Status::invalid_argument(
                "volume id and target path are required",
            ));
        }
        self.inner
            .unpublish(Path::new(&request.target_path))
            .await
            .map_err(|error| Status::internal(format!("{error:#}")))?;

        Ok(Response::new(NodeUnpublishVolumeResponse {}))
    }
}

impl Inner {
    /// Mounts the disk at the target with a token of its own, and returns once the mount is up.
    /// A target that is already mounted by this plugin is left as it is.
    async fn publish(&self, plan: Plan) -> anyhow::Result<()> {
        if let Some(mount) = self.mounts.lock().unwrap().get(&plan.target) {
            if mount.claims.disk != plan.claims.disk || mount.claims.write != plan.claims.write {
                bail!(
                    "{} is already mounted with another volume or mode",
                    plan.target.display()
                );
            }
            return Ok(());
        }
        std::fs::create_dir_all(&plan.target)?;
        std::fs::create_dir_all(&self.cache_dir)?;
        let token_file = self.token_dir.join(token_name(&plan.target));
        write_token(&token_file, &mint_token(&self.secret, &plan.claims))?;
        let mut command = Command::new(&self.file_system);
        command.args(mount_args(self, &plan, &token_file));
        command
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::piped())
            .kill_on_drop(false);
        let mut child = command.spawn().context("starting file-system mount")?;
        let last_error = Arc::new(Mutex::new(String::new()));
        forward_log(&mut child, &plan.target, Arc::clone(&last_error));
        let deadline = tokio::time::Instant::now() + MOUNT_WAIT;
        while !is_mounted(&plan.target) {
            if let Some(status) = child.try_wait()? {
                let _ = std::fs::remove_file(&token_file);
                tokio::time::sleep(Duration::from_millis(100)).await;
                bail!(
                    "file-system mount exited with {status}: {}",
                    last_error.lock().unwrap()
                );
            }
            if tokio::time::Instant::now() > deadline {
                let _ = child.kill().await;
                let _ = std::fs::remove_file(&token_file);
                bail!(
                    "file-system mount did not come up in {MOUNT_WAIT:?}: {}",
                    last_error.lock().unwrap()
                );
            }
            tokio::time::sleep(Duration::from_millis(50)).await;
        }
        self.mounts.lock().unwrap().insert(
            plan.target,
            Mount {
                child: child,
                claims: plan.claims,
                last_error: last_error,
                token_file: token_file,
            },
        );

        Ok(())
    }

    /// Writes a fresh token for every mount whose token is older than RENEW_AFTER_SECONDS.
    /// `file-system mount` reads the file again when the server drops it for the old token's
    /// expiry.
    fn renew(&self) {
        let now = unix_now();
        let mut mounts = self.mounts.lock().unwrap();
        for mount in mounts.values_mut() {
            if now < mount.claims.iat_ms / 1000 + RENEW_AFTER_SECONDS {
                continue;
            }
            mount.claims.iat_ms = unix_now_ms();
            mount.claims.exp = now + TOKEN_TTL_SECONDS;
            if let Err(error) =
                write_token(&mount.token_file, &mint_token(&self.secret, &mount.claims))
            {
                eprintln!(
                    "file-system-csi: renewing a token for disk {}: {error:#}",
                    mount.claims.disk
                );
            }
        }
    }

    /// Stops the mount at the target, letting `file-system mount` ship what it holds, revokes the
    /// pod's session on the disk and removes the target. A target this plugin does not know (it
    /// restarted) is unmounted lazily, its session found in the token file it left. The token
    /// file goes only once the revoke succeeded, so a retry still finds the session.
    async fn unpublish(&self, target: &Path) -> anyhow::Result<()> {
        let token_file = self.token_dir.join(token_name(target));
        let mount = self.mounts.lock().unwrap().remove(target);
        let claims = match mount {
            Some(mut mount) => {
                if let Some(pid) = mount.child.id() {
                    unsafe { libc::kill(pid as i32, libc::SIGTERM) };
                }
                if tokio::time::timeout(UNMOUNT_WAIT, mount.child.wait())
                    .await
                    .is_err()
                {
                    eprintln!(
                        "file-system-csi: file-system mount at {} did not stop: {}",
                        target.display(),
                        mount.last_error.lock().unwrap()
                    );
                    let _ = mount.child.kill().await;
                }
                Some(mount.claims)
            }
            None => std::fs::read_to_string(&token_file)
                .ok()
                .and_then(|token| read_claims(token.trim()).ok()),
        };
        if is_mounted(target) {
            lazy_unmount(target)?;
        }
        if let Some(mut claims) = claims.filter(|claims| claims.sub.is_some()) {
            let now = unix_now();
            claims.iat_ms = unix_now_ms();
            claims.exp = now + REVOKE_TOKEN_TTL_SECONDS;
            let token = TokenSource::Fixed(mint_token(&self.secret, &claims));
            let (server, tls, ca) = (self.server.clone(), self.tls, self.ca.clone());
            tokio::task::spawn_blocking(move || {
                file_system::client::revoke_self(&server, tls, ca, token)
            })
            .await?
            .with_context(|| format!("revoking session {}", claims.sub.unwrap_or_default()))?;
        }
        let _ = std::fs::remove_file(&token_file);
        match std::fs::remove_dir(target) {
            Err(error) if error.kind() != std::io::ErrorKind::NotFound => Err(error.into()),
            _ => Ok(()),
        }
    }
}

/// Reads one publish request into the claims of the pod's token. The volume is read-only when
/// the pod or PV asks (`readOnly`), the access mode is a reader mode, or the volume attribute
/// `readOnly` is "true". The volume attribute `subdir` confines the token to that directory of
/// the disk, which the pod then sees as the volume.
fn plan(request: &NodePublishVolumeRequest, now_ms: u64) -> anyhow::Result<Plan> {
    if request.volume_id.is_empty() || request.target_path.is_empty() {
        bail!("volume id and target path are required");
    }
    let capability = request
        .volume_capability
        .as_ref()
        .context("no volume capability")?;
    crate::controller::check_capabilities(std::slice::from_ref(capability))
        .map_err(|status| anyhow::anyhow!(status.message().to_string()))?;
    let mode = capability.access_mode.as_ref().map(|mode| mode.mode());
    let reader = matches!(
        mode,
        Some(Mode::SingleNodeReaderOnly | Mode::MultiNodeReaderOnly)
    );
    let attribute = request
        .volume_context
        .get("readOnly")
        .is_some_and(|value| value == "true");
    let sub = request.volume_context.get(POD_UID).cloned();
    if sub.as_deref().is_some_and(|sub| !is_sub(sub)) {
        bail!("the pod uid cannot be a token session id");
    }

    Ok(Plan {
        claims: Claims {
            aud: Audience::Mount,
            disk: request.volume_id.clone(),
            exp: now_ms / 1000 + TOKEN_TTL_SECONDS,
            iat_ms: now_ms,
            write: !(request.readonly || reader || attribute),
            sub: sub,
            root: request
                .volume_context
                .get("subdir")
                .map(|dir| format!("/{}", dir.trim_start_matches('/'))),
            once: false,
            anywhere: false,
        },
        target: PathBuf::from(&request.target_path),
    })
}

fn mount_args(inner: &Inner, plan: &Plan, token_file: &Path) -> Vec<String> {
    let mut args = vec![
        "mount".to_string(),
        "--server".to_string(),
        inner.server.clone(),
        "--token-file".to_string(),
        token_file.display().to_string(),
        "--cache-dir".to_string(),
        inner.cache_dir.display().to_string(),
    ];
    if inner.tls {
        args.push("--tls".to_string());
        if let Some(ca) = &inner.ca {
            args.extend(["--ca".to_string(), ca.display().to_string()]);
        }
    }
    if !plan.claims.write {
        args.push("--read-only".to_string());
    }
    args.push(plan.target.display().to_string());

    args
}

/// Copies the mount's stderr to the plugin's, prefixed with the target, keeping the last line
/// for the error a failed publish returns.
fn forward_log(child: &mut Child, target: &Path, last: Arc<Mutex<String>>) {
    let Some(stderr) = child.stderr.take() else {
        return;
    };
    let target = target.display().to_string();
    tokio::spawn(async move {
        let mut lines = BufReader::new(stderr).lines();
        while let Ok(Some(line)) = lines.next_line().await {
            eprintln!("file-system-csi: {target}: {line}");
            *last.lock().unwrap() = line;
        }
    });
}

fn is_mounted(target: &Path) -> bool {
    let Ok(mounts) = std::fs::read_to_string("/proc/self/mountinfo") else {
        return false;
    };
    let target = target.display().to_string();
    mounts
        .lines()
        .filter_map(|line| line.split(' ').nth(4))
        .any(|point| unescape_mount_path(point) == target)
}

fn lazy_unmount(target: &Path) -> anyhow::Result<()> {
    let path = std::ffi::CString::new(target.as_os_str().as_encoded_bytes())?;
    if unsafe { libc::umount2(path.as_ptr(), libc::MNT_DETACH) } != 0 {
        return Err(std::io::Error::last_os_error()).context("unmounting");
    }

    Ok(())
}

/// A token file name for a target path: the kubelet's paths hold the pod uid and volume name,
/// so slashes become underscores and the name stays unique.
fn token_name(target: &Path) -> String {
    let flat: String = target
        .display()
        .to_string()
        .chars()
        .map(|character| if character == '/' { '_' } else { character })
        .collect();
    format!("{flat}.token")
}

/// Mountinfo escapes space, tab, newline and backslash as octal.
fn unescape_mount_path(field: &str) -> String {
    field
        .replace("\\040", " ")
        .replace("\\011", "\t")
        .replace("\\012", "\n")
        .replace("\\134", "\\")
}

/// Writes a token where only the plugin reads it, replacing the old one in one rename.
fn write_token(path: &Path, token: &str) -> anyhow::Result<()> {
    use std::io::Write;
    let temporary = path.with_extension("new");
    let mut file = std::fs::OpenOptions::new()
        .write(true)
        .create(true)
        .truncate(true)
        .mode(0o600)
        .open(&temporary)?;
    file.write_all(token.as_bytes())?;
    std::fs::rename(&temporary, path)?;

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::csi::VolumeCapability;
    use crate::csi::volume_capability::{AccessMode, AccessType, MountVolume};

    fn request(mode: Mode, readonly: bool, context: &[(&str, &str)]) -> NodePublishVolumeRequest {
        NodePublishVolumeRequest {
            volume_id: "pvc-1".to_string(),
            target_path: "/var/lib/kubelet/pods/u/volumes/kubernetes.io~csi/pvc-1/mount"
                .to_string(),
            volume_capability: Some(VolumeCapability {
                access_mode: Some(AccessMode { mode: mode as i32 }),
                access_type: Some(AccessType::Mount(MountVolume::default())),
            }),
            readonly: readonly,
            volume_context: context
                .iter()
                .map(|(key, value)| (key.to_string(), value.to_string()))
                .collect(),
            ..Default::default()
        }
    }

    #[test]
    fn a_pod_gets_a_day_long_token_for_its_own_session() {
        let plan = plan(
            &request(Mode::MultiNodeMultiWriter, false, &[(POD_UID, "0b1c-pod")]),
            1_000_999,
        )
        .unwrap();
        assert_eq!(plan.claims.disk, "pvc-1");
        assert_eq!(plan.claims.sub.as_deref(), Some("0b1c-pod"));
        assert_eq!(plan.claims.iat_ms, 1_000_999);
        assert_eq!(plan.claims.exp, 1000 + 24 * 3600);
        assert!(plan.claims.write);
    }

    #[test]
    fn read_only_comes_from_the_pod_the_mode_or_the_attribute() {
        let read_only = |mode, readonly, context: &[(&str, &str)]| {
            !plan(&request(mode, readonly, context), 0)
                .unwrap()
                .claims
                .write
        };
        assert!(read_only(Mode::MultiNodeMultiWriter, true, &[]));
        assert!(read_only(Mode::MultiNodeReaderOnly, false, &[]));
        assert!(read_only(Mode::SingleNodeReaderOnly, false, &[]));
        assert!(read_only(
            Mode::SingleNodeWriter,
            false,
            &[("readOnly", "true")]
        ));
        assert!(!read_only(
            Mode::SingleNodeWriter,
            false,
            &[("readOnly", "false")]
        ));
    }

    #[test]
    fn the_subdir_attribute_confines_the_token() {
        let root = |context: &[(&str, &str)]| {
            plan(&request(Mode::MultiNodeMultiWriter, false, context), 0)
                .unwrap()
                .claims
                .root
        };
        assert_eq!(root(&[]), None);
        assert_eq!(
            root(&[("subdir", "users/42")]).as_deref(),
            Some("/users/42")
        );
        assert_eq!(
            root(&[("subdir", "/users/42")]).as_deref(),
            Some("/users/42")
        );
    }

    #[test]
    fn a_bad_pod_uid_is_refused() {
        assert!(
            plan(
                &request(Mode::SingleNodeWriter, false, &[(POD_UID, "a b")]),
                0
            )
            .is_err()
        );
    }

    #[test]
    fn mount_arguments_carry_tls_and_read_only() {
        let inner = Inner {
            file_system: "file-system".into(),
            ca: Some("/tls/ca.crt".into()),
            cache_dir: "/cache".into(),
            mounts: Mutex::new(HashMap::new()),
            node_id: "n".to_string(),
            secret: Zeroizing::new(vec![0; 32]),
            server: "file-system.ns.svc:7070".to_string(),
            tls: true,
            token_dir: "/run/file-system-csi".into(),
        };
        let plan = plan(&request(Mode::MultiNodeReaderOnly, false, &[]), 0).unwrap();
        let args = mount_args(&inner, &plan, Path::new("/run/file-system-csi/t.token"));
        assert_eq!(
            args.join(" "),
            "mount --server file-system.ns.svc:7070 --token-file /run/file-system-csi/t.token --cache-dir /cache \
             --tls --ca /tls/ca.crt --read-only /var/lib/kubelet/pods/u/volumes/kubernetes.io~csi/pvc-1/mount"
        );
    }

    #[tokio::test]
    async fn unpublish_revokes_the_session_of_the_token_file_left_behind() {
        use file_system::proto::{
            GREETING, PROTOCOL, Request as Frame, Response as Answer, read_frame, verify_token,
            write_frame,
        };
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let server = listener.local_addr().unwrap().to_string();
        let seen = std::thread::spawn(move || {
            let (mut stream, _) = listener.accept().unwrap();
            // A `Greeting`: mark, revision, request, version.
            let first: (u32, u32, Frame, String) = read_frame(&mut stream).unwrap();
            let (GREETING, PROTOCOL, Frame::RevokeSelf { token }, _) = first else {
                panic!("not a greeting with a RevokeSelf");
            };
            let claims = verify_token(&[&[7; 32]], &token).unwrap();
            let sub = claims.sub.clone().unwrap();
            write_frame(&mut stream, &Answer::Revoked { sub: sub }).unwrap();
            claims
        });
        let dir = tempfile::tempdir().unwrap();
        let target = dir.path().join("pods/u/mount");
        std::fs::create_dir_all(&target).unwrap();
        let inner = Inner {
            file_system: "file-system".into(),
            ca: None,
            cache_dir: dir.path().join("cache"),
            mounts: Mutex::new(HashMap::new()),
            node_id: "n".to_string(),
            secret: Zeroizing::new(vec![7; 32]),
            server: server,
            tls: false,
            token_dir: dir.path().to_path_buf(),
        };
        let mut claims = plan(
            &request(Mode::MultiNodeMultiWriter, false, &[(POD_UID, "pod-1")]),
            0,
        )
        .unwrap()
        .claims;
        claims.disk = "disk-a".to_string();
        let token_file = inner.token_dir.join(token_name(&target));
        write_token(&token_file, &mint_token(&inner.secret, &claims)).unwrap();
        inner.unpublish(&target).await.unwrap();
        let revoked = seen.join().unwrap();
        assert_eq!(revoked.disk, "disk-a");
        assert_eq!(revoked.sub.as_deref(), Some("pod-1"));
        assert!(
            revoked.exp > unix_now(),
            "the token left behind expired, a fresh one is sent"
        );
        assert!(!token_file.exists() && !target.exists());
    }

    #[test]
    fn token_files_are_private_and_replaced_whole() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join(token_name(Path::new("/a/b")));
        write_token(&path, "one").unwrap();
        write_token(&path, "two").unwrap();
        assert_eq!(std::fs::read_to_string(&path).unwrap(), "two");
        let mode = std::fs::metadata(&path).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o600);
        assert_eq!(unescape_mount_path("/a\\040b"), "/a b");
    }
}
