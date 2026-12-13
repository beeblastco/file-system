//! The controller plugin: a PVC of the `byeol` StorageClass becomes a Byeol disk made through
//! the admin API, and deleting the PV moves that disk to the server's trash.

use crate::csi::controller_server::{Controller as ControllerApi, ControllerServer};
use crate::csi::controller_service_capability::{Rpc, rpc};
use crate::csi::validate_volume_capabilities_response::Confirmed;
use crate::csi::volume_capability::AccessType;
use crate::csi::{
    ControllerGetCapabilitiesRequest, ControllerGetCapabilitiesResponse,
    ControllerServiceCapability, CreateVolumeRequest, CreateVolumeResponse, DeleteVolumeRequest,
    DeleteVolumeResponse, ValidateVolumeCapabilitiesRequest, ValidateVolumeCapabilitiesResponse,
    Volume, VolumeCapability,
};
use anyhow::Context;
use reqwest::StatusCode;
use serde_json::json;
use std::collections::HashMap;
use std::time::Duration;
use tonic::{Request, Response, Status};
use zeroize::Zeroizing;

const MAX_DISK_ID_BYTES: usize = 64;
/// StorageClass parameters passed on to the admin API as the root directory's owner and mode.
const OWNER_PARAMETERS: [&str; 3] = ["mode", "uid", "gid"];
const PVC_NAME: &str = "csi.storage.k8s.io/pvc/name";
const PVC_NAMESPACE: &str = "csi.storage.k8s.io/pvc/namespace";

pub struct Controller {
    admin_url: String,
    client: reqwest::Client,
    secret: Zeroizing<String>,
}

impl Controller {
    /// Reads BYEOL_ADMIN_URL, BYEOL_ADMIN_SECRET and, for a private CA, BYEOL_CA.
    pub fn from_env() -> anyhow::Result<Self> {
        let mut client = reqwest::Client::builder().timeout(Duration::from_secs(30));
        if let Ok(ca) = std::env::var("BYEOL_CA") {
            let pem = std::fs::read(&ca).with_context(|| format!("reading {ca}"))?;
            for certificate in reqwest::Certificate::from_pem_bundle(&pem)? {
                client = client.add_root_certificate(certificate);
            }
        }

        Ok(Self {
            admin_url: crate::env("BYEOL_ADMIN_URL")?
                .trim_end_matches('/')
                .to_string(),
            client: client.build()?,
            secret: Zeroizing::new(crate::env("BYEOL_ADMIN_SECRET")?),
        })
    }

    async fn call(
        &self,
        method: reqwest::Method,
        path: &str,
        query: &[(&str, String)],
        body: Option<String>,
    ) -> Result<StatusCode, Status> {
        let mut request = self
            .client
            .request(method, format!("{}{path}", self.admin_url))
            .bearer_auth(self.secret.as_str())
            .query(query);
        if let Some(body) = body {
            request = request
                .header("content-type", "application/json")
                .body(body);
        }
        let response = request
            .send()
            .await
            .map_err(|error| Status::unavailable(format!("admin API: {error}")))?;
        let status = response.status();
        if status.is_success() || status == StatusCode::NOT_FOUND {
            return Ok(status);
        }
        let message = response.text().await.unwrap_or_default();

        Err(match status {
            StatusCode::BAD_REQUEST => Status::invalid_argument(message),
            StatusCode::CONFLICT => Status::already_exists(message),
            _ => Status::internal(format!("admin API answered {status}: {message}")),
        })
    }
}

pub fn service(controller: Controller) -> ControllerServer<Controller> {
    ControllerServer::new(controller)
}

#[tonic::async_trait]
impl ControllerApi for Controller {
    async fn controller_get_capabilities(
        &self,
        _request: Request<ControllerGetCapabilitiesRequest>,
    ) -> Result<Response<ControllerGetCapabilitiesResponse>, Status> {
        let capability = ControllerServiceCapability {
            r#type: Some(crate::csi::controller_service_capability::Type::Rpc(Rpc {
                r#type: rpc::Type::CreateDeleteVolume as i32,
            })),
        };

        Ok(Response::new(ControllerGetCapabilitiesResponse {
            capabilities: vec![capability],
        }))
    }

    async fn create_volume(
        &self,
        request: Request<CreateVolumeRequest>,
    ) -> Result<Response<CreateVolumeResponse>, Status> {
        let request = request.into_inner();
        if request.name.is_empty() {
            return Err(Status::invalid_argument("the volume needs a name"));
        }
        check_capabilities(&request.volume_capabilities)?;
        if request.volume_content_source.is_some() {
            return Err(Status::invalid_argument(
                "Byeol volumes cannot start from a snapshot or another volume yet",
            ));
        }
        let id = disk_id(&request.name);
        let query = owner_query(&request.parameters)?;
        let body = label(&request.parameters).map(|label| json!({ "label": label }).to_string());
        self.call(
            reqwest::Method::PUT,
            &format!("/v1/disks/{id}"),
            &query,
            body,
        )
        .await?;
        let capacity = request
            .capacity_range
            .map(|range| range.required_bytes)
            .unwrap_or(0);

        Ok(Response::new(CreateVolumeResponse {
            volume: Some(Volume {
                capacity_bytes: capacity,
                volume_id: id,
                ..Default::default()
            }),
        }))
    }

    async fn delete_volume(
        &self,
        request: Request<DeleteVolumeRequest>,
    ) -> Result<Response<DeleteVolumeResponse>, Status> {
        let id = request.into_inner().volume_id;
        if id.is_empty() {
            return Err(Status::invalid_argument("no volume id"));
        }
        self.call(
            reqwest::Method::DELETE,
            &format!("/v1/disks/{id}"),
            &[],
            None,
        )
        .await?;

        Ok(Response::new(DeleteVolumeResponse {}))
    }

    async fn validate_volume_capabilities(
        &self,
        request: Request<ValidateVolumeCapabilitiesRequest>,
    ) -> Result<Response<ValidateVolumeCapabilitiesResponse>, Status> {
        let request = request.into_inner();
        if request.volume_id.is_empty() {
            return Err(Status::invalid_argument("no volume id"));
        }
        check_capabilities(&request.volume_capabilities)?;
        let path = format!("/v1/disks/{}", request.volume_id);
        if self.call(reqwest::Method::GET, &path, &[], None).await? == StatusCode::NOT_FOUND {
            return Err(Status::not_found("no such disk"));
        }

        Ok(Response::new(ValidateVolumeCapabilitiesResponse {
            confirmed: Some(Confirmed {
                volume_capabilities: request.volume_capabilities,
                ..Default::default()
            }),
            message: String::new(),
        }))
    }
}

/// Every access mode works: Byeol's leases keep one file tree across any number of writers.
/// Only raw block volumes are refused.
pub fn check_capabilities(capabilities: &[VolumeCapability]) -> Result<(), Status> {
    if capabilities.is_empty() {
        return Err(Status::invalid_argument("no volume capabilities"));
    }
    for capability in capabilities {
        match capability.access_type {
            Some(AccessType::Mount(_)) => {}
            Some(AccessType::Block(_)) => {
                return Err(Status::invalid_argument(
                    "Byeol volumes are filesystems, not block devices",
                ));
            }
            None => return Err(Status::invalid_argument("no access type")),
        }
        if capability.access_mode.is_none() {
            return Err(Status::invalid_argument("no access mode"));
        }
    }

    Ok(())
}

/// The disk id for a volume name: lower case, a-z, 0-9 and -, at most 64 bytes. The external
/// provisioner names volumes `pvc-<uid>`, which passes unchanged.
pub fn disk_id(name: &str) -> String {
    name.chars()
        .map(|character| match character.to_ascii_lowercase() {
            lower @ ('a'..='z' | '0'..='9' | '-') => lower,
            _ => '-',
        })
        .take(MAX_DISK_ID_BYTES)
        .collect()
}

/// `namespace/name` of the PVC, when the provisioner runs with --extra-create-metadata.
fn label(parameters: &HashMap<String, String>) -> Option<String> {
    Some(format!(
        "{}/{}",
        parameters.get(PVC_NAMESPACE)?,
        parameters.get(PVC_NAME)?
    ))
}

fn owner_query(
    parameters: &HashMap<String, String>,
) -> Result<Vec<(&'static str, String)>, Status> {
    let mut query = Vec::new();
    for name in OWNER_PARAMETERS {
        let Some(value) = parameters.get(name) else {
            continue;
        };
        let radix = if name == "mode" { 8 } else { 10 };
        let number = u32::from_str_radix(value, radix).map_err(|_| {
            Status::invalid_argument(format!("parameter {name}={value} is not a number"))
        })?;
        query.push((name, number.to_string()));
    }
    for name in parameters.keys() {
        if !OWNER_PARAMETERS.contains(&name.as_str()) && !name.starts_with("csi.storage.k8s.io/") {
            return Err(Status::invalid_argument(format!(
                "unknown parameter {name}"
            )));
        }
    }

    Ok(query)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::csi::volume_capability::{AccessMode, BlockVolume, MountVolume, access_mode};

    fn capability(access_type: AccessType) -> VolumeCapability {
        VolumeCapability {
            access_mode: Some(AccessMode {
                mode: access_mode::Mode::MultiNodeMultiWriter as i32,
            }),
            access_type: Some(access_type),
        }
    }

    #[test]
    fn disk_ids_follow_the_server_rule() {
        assert_eq!(
            disk_id("pvc-1b2c3d4e-aaaa-bbbb-cccc-0123456789ab"),
            "pvc-1b2c3d4e-aaaa-bbbb-cccc-0123456789ab"
        );
        assert_eq!(disk_id("My_Volume.1"), "my-volume-1");
        assert_eq!(disk_id(&"x".repeat(80)).len(), 64);
    }

    #[test]
    fn mount_volumes_pass_and_block_volumes_do_not() {
        assert!(
            check_capabilities(&[capability(AccessType::Mount(MountVolume::default()))]).is_ok()
        );
        assert!(
            check_capabilities(&[capability(AccessType::Block(BlockVolume::default()))]).is_err()
        );
        assert!(check_capabilities(&[]).is_err());
    }

    #[test]
    fn owner_parameters_reach_the_query_and_unknown_ones_are_refused() {
        let parameters = HashMap::from([
            ("mode".to_string(), "777".to_string()),
            ("uid".to_string(), "1000".to_string()),
            (PVC_NAME.to_string(), "data".to_string()),
        ]);
        let query = owner_query(&parameters).unwrap();
        assert!(query.contains(&("mode", "511".to_string())));
        assert!(query.contains(&("uid", "1000".to_string())));
        let unknown = HashMap::from([("region".to_string(), "x".to_string())]);
        assert!(owner_query(&unknown).is_err());
        let bad = HashMap::from([("mode".to_string(), "rwx".to_string())]);
        assert!(owner_query(&bad).is_err());
    }

    #[test]
    fn the_label_names_the_pvc() {
        let parameters = HashMap::from([
            (PVC_NAMESPACE.to_string(), "team".to_string()),
            (PVC_NAME.to_string(), "data".to_string()),
        ]);
        assert_eq!(label(&parameters).as_deref(), Some("team/data"));
    }
}
