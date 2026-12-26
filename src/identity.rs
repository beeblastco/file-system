//! Workload identity credentials: a mount without a mount token presents an identity a disk
//! trusts, in place of the token in `Hello`. `file-system-oidc:<disk>:<jwt>` carries an OIDC ID
//! token; `file-system-aws:<disk>:<request>` carries an STS `GetCallerIdentity` request the
//! workload signed with its AWS credentials, which the server sends to STS to learn who signed it.
//! The request names the disk in the signed header `x-file-system-disk`, so it opens that disk
//! only.

use anyhow::{Context, bail};
use base64::Engine;
use base64::engine::general_purpose::URL_SAFE_NO_PAD;
use hmac::{Hmac, Mac};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

/// How long a connection made with an AWS identity lives before the mount signs again.
pub const AWS_LIFE_SECS: u64 = 3600;
pub const AWS_PREFIX: &str = "file-system-aws:";
/// The body of every signed request: STS answers who signed it, and does nothing else.
pub const CALLER_IDENTITY: &str = "Action=GetCallerIdentity&Version=2011-06-15";
pub const DISK_HEADER: &str = "x-file-system-disk";
pub const OIDC_PREFIX: &str = "file-system-oidc:";

/// What a workload presents instead of a mount token.
#[derive(Debug, PartialEq, Eq)]
pub enum Credential {
    Oidc {
        disk: String,
        jwt: String,
    },
    Aws {
        disk: String,
        request: SignedRequest,
    },
}

/// AWS credentials of the workload, as `AWS_ACCESS_KEY_ID`, `AWS_SECRET_ACCESS_KEY` and
/// `AWS_SESSION_TOKEN` hold them.
pub struct AwsKeys {
    pub access_key_id: String,
    pub secret_access_key: String,
    pub session_token: Option<String>,
}

/// A signed `POST /` to STS: its headers, lowercase names, and the body is `CALLER_IDENTITY`.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub struct SignedRequest {
    pub headers: Vec<(String, String)>,
}

impl AwsKeys {
    /// The keys in the environment.
    pub fn from_env() -> anyhow::Result<AwsKeys> {
        let var = |name: &str| std::env::var(name).ok().filter(|value| !value.is_empty());

        Ok(AwsKeys {
            access_key_id: var("AWS_ACCESS_KEY_ID").context("AWS_ACCESS_KEY_ID is not set")?,
            secret_access_key: var("AWS_SECRET_ACCESS_KEY")
                .context("AWS_SECRET_ACCESS_KEY is not set")?,
            session_token: var("AWS_SESSION_TOKEN"),
        })
    }
}

impl SignedRequest {
    /// The value of header `name`.
    pub fn header(&self, name: &str) -> Option<&str> {
        self.headers
            .iter()
            .find(|(key, _)| key == name)
            .map(|(_, value)| value.as_str())
    }
}

/// An `aws` credential for `disk`: a `GetCallerIdentity` request to STS in `region`, signed
/// at `now` (Unix seconds) with `keys`.
pub fn aws(disk: &str, keys: &AwsKeys, region: &str, now: u64) -> anyhow::Result<String> {
    let request = sign(disk, keys, region, now)?;
    let json = serde_json::to_vec(&request)?;

    Ok(format!(
        "{AWS_PREFIX}{disk}:{}",
        URL_SAFE_NO_PAD.encode(json)
    ))
}

/// When a connection made with identity credential `token` ends, in Unix seconds: the ID
/// token's `exp`, or `AWS_LIFE_SECS` after the request was signed.
pub fn expires(token: &str) -> Option<u64> {
    match parse(token)? {
        Credential::Oidc { jwt, .. } => {
            let payload = URL_SAFE_NO_PAD.decode(jwt.split('.').nth(1)?).ok()?;
            let claims: serde_json::Value = serde_json::from_slice(&payload).ok()?;
            claims["exp"].as_u64()
        }
        Credential::Aws { request, .. } => {
            let stamp = request.header("x-amz-date")?;
            let time = chrono::NaiveDateTime::parse_from_str(stamp, "%Y%m%dT%H%M%SZ").ok()?;
            Some((time.and_utc().timestamp().max(0) as u64).saturating_add(AWS_LIFE_SECS))
        }
    }
}

/// The STS host for `region`: the global endpoint for `us-east-1`.
pub fn sts_host(region: &str) -> String {
    match region {
        "us-east-1" => "sts.amazonaws.com".to_string(),
        region => format!("sts.{region}.amazonaws.com"),
    }
}

/// An `oidc` credential for `disk`.
pub fn oidc(disk: &str, jwt: &str) -> String {
    format!("{OIDC_PREFIX}{disk}:{}", jwt.trim())
}

/// Reads an identity credential. None for anything else, such as a mount token.
pub fn parse(token: &str) -> Option<Credential> {
    if let Some(rest) = token.strip_prefix(OIDC_PREFIX) {
        let (disk, jwt) = rest.split_once(':')?;
        return Some(Credential::Oidc {
            disk: disk.to_string(),
            jwt: jwt.to_string(),
        });
    }
    let (disk, encoded) = token.strip_prefix(AWS_PREFIX)?.split_once(':')?;
    let json = URL_SAFE_NO_PAD.decode(encoded).ok()?;

    Some(Credential::Aws {
        disk: disk.to_string(),
        request: serde_json::from_slice(&json).ok()?,
    })
}

/// Signs `CALLER_IDENTITY` for STS with AWS Signature Version 4, `x-file-system-disk` among the
/// signed headers.
fn sign(disk: &str, keys: &AwsKeys, region: &str, now: u64) -> anyhow::Result<SignedRequest> {
    let Some(time) = chrono::DateTime::from_timestamp(now as i64, 0) else {
        bail!("the clock is out of range");
    };
    let stamp = time.format("%Y%m%dT%H%M%SZ").to_string();
    let date = &stamp[..8];
    let mut headers = vec![
        (
            "content-type".to_string(),
            "application/x-www-form-urlencoded; charset=utf-8".to_string(),
        ),
        ("host".to_string(), sts_host(region)),
        ("x-amz-date".to_string(), stamp.clone()),
        (DISK_HEADER.to_string(), disk.to_string()),
    ];
    if let Some(token) = &keys.session_token {
        headers.push(("x-amz-security-token".to_string(), token.clone()));
    }
    headers.sort();
    let signed = headers
        .iter()
        .map(|(name, _)| name.as_str())
        .collect::<Vec<_>>()
        .join(";");
    let canonical_headers: String = headers
        .iter()
        .map(|(name, value)| format!("{name}:{}\n", value.trim()))
        .collect();
    let canonical = format!(
        "POST\n/\n\n{canonical_headers}\n{signed}\n{}",
        hex(&Sha256::digest(CALLER_IDENTITY))
    );
    let scope = format!("{date}/{region}/sts/aws4_request");
    let to_sign = format!(
        "AWS4-HMAC-SHA256\n{stamp}\n{scope}\n{}",
        hex(&Sha256::digest(canonical))
    );
    let mut key = hmac(
        format!("AWS4{}", keys.secret_access_key).as_bytes(),
        date.as_bytes(),
    );
    for part in [region, "sts", "aws4_request"] {
        key = hmac(&key, part.as_bytes());
    }
    let signature = hex(&hmac(&key, to_sign.as_bytes()));
    headers.push((
        "authorization".to_string(),
        format!(
            "AWS4-HMAC-SHA256 Credential={}/{scope}, SignedHeaders={signed}, Signature={signature}",
            keys.access_key_id
        ),
    ));

    Ok(SignedRequest { headers: headers })
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

fn hmac(key: &[u8], data: &[u8]) -> Vec<u8> {
    let mut mac = Hmac::<Sha256>::new_from_slice(key).expect("HMAC takes any key length");
    mac.update(data);

    mac.finalize().into_bytes().to_vec()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The signing example of the AWS SigV4 documentation, `GetSessionToken` aside: the
    /// derived key for 20150830/us-east-1/iam matches the published one.
    #[test]
    fn signing_key_matches_the_published_example() {
        let mut key = hmac(b"AWS4wJalrXUtnFEMI/K7MDENG+bPxRfiCYEXAMPLEKEY", b"20150830");
        for part in ["us-east-1", "iam", "aws4_request"] {
            key = hmac(&key, part.as_bytes());
        }
        assert_eq!(
            hex(&key),
            "c4afb1cc5771d871763a393e44b703571b55cc28424d1a5e86da6ed3c154a4b9"
        );
    }

    #[test]
    fn credentials_round_trip() {
        let keys = AwsKeys {
            access_key_id: "AKID".to_string(),
            secret_access_key: "secret".to_string(),
            session_token: Some("session".to_string()),
        };
        let token = aws("main", &keys, "eu-west-1", 1_700_000_000).unwrap();
        let Some(Credential::Aws { disk, request }) = parse(&token) else {
            panic!("not an aws credential");
        };
        assert_eq!(disk, "main");
        assert_eq!(request.header("host"), Some("sts.eu-west-1.amazonaws.com"));
        assert_eq!(request.header(DISK_HEADER), Some("main"));
        let authorization = request.header("authorization").unwrap();
        assert!(authorization.contains(
            "SignedHeaders=content-type;host;x-amz-date;x-amz-security-token;x-file-system-disk"
        ));
        assert_eq!(
            parse(&oidc("main", "a.b.c\n")),
            Some(Credential::Oidc {
                disk: "main".to_string(),
                jwt: "a.b.c".to_string()
            })
        );
        assert_eq!(parse("plain-token"), None);
    }
}
