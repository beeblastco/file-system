//! The client of the file server's admin API of the controller plugin, which makes and deletes
//! disks.

use anyhow::Context;
use reqwest::StatusCode;
use std::time::Duration;
use tonic::Status;
use zeroize::Zeroizing;

pub struct Admin {
    url: String,
    client: reqwest::Client,
    secret: Zeroizing<String>,
}

impl Admin {
    /// Reads FILE_SYSTEM_ADMIN_URL, FILE_SYSTEM_ADMIN_SECRET and, for a private CA, FILE_SYSTEM_CA.
    pub fn from_env() -> anyhow::Result<Self> {
        Self::new(
            &crate::env("FILE_SYSTEM_ADMIN_URL")?,
            crate::env("FILE_SYSTEM_ADMIN_SECRET")?,
            std::env::var("FILE_SYSTEM_CA").ok().as_deref(),
        )
    }

    /// A client of the admin API at `url`, trusting the CA bundle at `ca` as well.
    pub fn new(url: &str, secret: String, ca: Option<&str>) -> anyhow::Result<Self> {
        let mut client = reqwest::Client::builder().timeout(Duration::from_secs(30));
        if let Some(ca) = ca {
            let pem = std::fs::read(ca).with_context(|| format!("reading {ca}"))?;
            for certificate in reqwest::Certificate::from_pem_bundle(&pem)? {
                client = client.add_root_certificate(certificate);
            }
        }

        Ok(Self {
            url: url.trim_end_matches('/').to_string(),
            client: client.build()?,
            secret: Zeroizing::new(secret),
        })
    }

    /// One admin API call. A 404 is an answer, not an error: the caller decides what it means.
    pub async fn call(
        &self,
        method: reqwest::Method,
        path: &str,
        query: &[(&str, String)],
        body: Option<String>,
    ) -> Result<StatusCode, Status> {
        let mut request = self
            .client
            .request(method, format!("{}{path}", self.url))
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
