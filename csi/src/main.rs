//! `file-system-csi`: the Kubernetes CSI driver. `controller` makes and deletes disks through the
//! admin API; `node` mounts a disk into each pod with `file-system mount` and a token of its own,
//! and ends that token's session with the token itself. Settings come from the environment the Helm
//! chart sets.

mod admin;
mod controller;
mod node;

use anyhow::{Context, bail};
use std::path::PathBuf;
use tokio::net::UnixListener;
use tokio::signal::unix::{SignalKind, signal};
use tokio_stream::wrappers::UnixListenerStream;
use tonic::transport::Server;
use tonic::{Request, Response, Status};

pub mod csi {
    tonic::include_proto!("csi.v1");
}

use csi::identity_server::{Identity, IdentityServer};
use csi::plugin_capability::{Service, service};
use csi::{
    GetPluginCapabilitiesRequest, GetPluginCapabilitiesResponse, GetPluginInfoRequest,
    GetPluginInfoResponse, PluginCapability, ProbeRequest, ProbeResponse,
};

pub const DRIVER_NAME: &str = "file-system.csi.beeblast.co";
const USAGE: &str =
    "usage: file-system-csi controller|node --endpoint unix:///csi/csi.sock [--node-id <id>]";

struct Plugin {
    controller: bool,
}

#[tokio::main]
async fn main() -> anyhow::Result<()> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (role, endpoint, node_id) = parse(&args)?;
    let socket = endpoint
        .strip_prefix("unix://")
        .map(PathBuf::from)
        .context("the endpoint must be unix://<path>")?;
    if socket.exists() {
        std::fs::remove_file(&socket)?;
    }
    let incoming = UnixListenerStream::new(UnixListener::bind(&socket)?);
    let mut router = Server::builder();
    let router = match role.as_str() {
        "controller" => router
            .add_service(IdentityServer::new(Plugin { controller: true }))
            .add_service(controller::service(controller::Controller::from_env()?)),
        "node" => {
            let node = node::Node::from_env(node_id.context("node needs --node-id")?)?;
            router
                .add_service(IdentityServer::new(Plugin { controller: false }))
                .add_service(node::service(node))
        }
        _ => bail!("{USAGE}"),
    };
    eprintln!("file-system-csi: {role} serving on {}", socket.display());
    router
        .serve_with_incoming_shutdown(incoming, stopped())
        .await?;

    Ok(())
}

#[tonic::async_trait]
impl Identity for Plugin {
    async fn get_plugin_capabilities(
        &self,
        _request: Request<GetPluginCapabilitiesRequest>,
    ) -> Result<Response<GetPluginCapabilitiesResponse>, Status> {
        let capabilities = match self.controller {
            true => vec![PluginCapability {
                r#type: Some(csi::plugin_capability::Type::Service(Service {
                    r#type: service::Type::ControllerService as i32,
                })),
            }],
            false => vec![],
        };

        Ok(Response::new(GetPluginCapabilitiesResponse {
            capabilities: capabilities,
        }))
    }

    async fn get_plugin_info(
        &self,
        _request: Request<GetPluginInfoRequest>,
    ) -> Result<Response<GetPluginInfoResponse>, Status> {
        Ok(Response::new(GetPluginInfoResponse {
            name: DRIVER_NAME.to_string(),
            vendor_version: env!("CARGO_PKG_VERSION").to_string(),
            manifest: Default::default(),
        }))
    }

    async fn probe(
        &self,
        _request: Request<ProbeRequest>,
    ) -> Result<Response<ProbeResponse>, Status> {
        Ok(Response::new(ProbeResponse { ready: Some(true) }))
    }
}

/// A required environment variable.
pub fn env(name: &str) -> anyhow::Result<String> {
    std::env::var(name).with_context(|| format!("{name} is not set"))
}

fn parse(args: &[String]) -> anyhow::Result<(String, String, Option<String>)> {
    let role = args.first().context(USAGE)?.clone();
    let mut endpoint = None;
    let mut node_id = None;
    let mut rest = args[1..].iter();
    while let Some(flag) = rest.next() {
        let value = rest
            .next()
            .with_context(|| format!("{flag} needs a value"))?;
        match flag.as_str() {
            "--endpoint" => endpoint = Some(value.clone()),
            "--node-id" => node_id = Some(value.clone()),
            _ => bail!("unknown flag {flag}\n{USAGE}"),
        }
    }

    Ok((role, endpoint.context(USAGE)?, node_id))
}

async fn stopped() {
    let Ok(mut term) = signal(SignalKind::terminate()) else {
        return;
    };
    tokio::select! {
        _ = term.recv() => {}
        _ = tokio::signal::ctrl_c() => {}
    }
}
