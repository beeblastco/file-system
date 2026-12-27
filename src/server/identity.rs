//! Workload identity mounts: a disk trusts principals (`PUT /v1/disks/{id}/principals`), and a
//! mount that presents one of them gets in without a mount token. An OIDC principal is an
//! issuer, an audience and a subject, with the issuer's signing keys (RS256 or ES256); an AWS
//! principal is an IAM role or user ARN, checked by sending the workload's signed
//! `GetCallerIdentity` request to STS. What gets in is turned into mount token claims, so
//! expiry, revocation by issue time, the address allowlist and read-only work as for tokens.

use super::table::Refusal;
use crate::identity::{AWS_LIFE_SECS, CALLER_IDENTITY, DISK_HEADER, SignedRequest};
use crate::proto::{Audience, Claims, MAX_IAT_AHEAD_SECS, has_crit};
use base64::Engine;
use base64::engine::general_purpose::URL_SAFE_NO_PAD;
use serde::{Deserialize, Serialize};
use std::sync::Arc;
use tokio::io::{AsyncRead, AsyncReadExt, AsyncWrite, AsyncWriteExt};

/// How far a signature's time or a token's `nbf` may be from the server's clock.
const CLOCK_SKEW_SECS: u64 = 300;
pub const MAX_PRINCIPALS: usize = 100;
/// The headers a signed `GetCallerIdentity` request may have, each once: what the server sends
/// on to STS is the request it checked, with nothing slipped in beside.
const STS_HEADERS: [&str; 7] = [
    "authorization",
    "content-type",
    "host",
    "x-amz-content-sha256",
    "x-amz-date",
    "x-amz-security-token",
    DISK_HEADER,
];
/// The most of an STS answer that is read.
const STS_ANSWER_BYTES: u64 = 64 << 10;
const STS_TIMEOUT: std::time::Duration = std::time::Duration::from_secs(10);

/// One identity a disk trusts, and whether it may write.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub struct Principal {
    #[serde(flatten)]
    pub trust: Trust,
    #[serde(default)]
    pub write: bool,
}

#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Serialize)]
#[serde(tag = "type", rename_all = "lowercase")]
pub enum Trust {
    /// An ID token whose `iss`, `aud` and `sub` are these, signed by one of `jwks`.
    Oidc {
        issuer: String,
        audience: String,
        subject: String,
        jwks: Jwks,
    },
    /// The IAM role (any session of it) or user with this ARN.
    Aws { arn: String },
}

/// An issuer's public keys, as its `jwks_uri` serves them.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub struct Jwks {
    pub keys: Vec<Jwk>,
}

/// One public key: RSA (`n`, `e`) or EC P-256 (`x`, `y`), base64url as in RFC 7517.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Serialize)]
pub struct Jwk {
    pub kty: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kid: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub crv: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub n: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub e: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub x: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub y: Option<String>,
}

/// Where the server sends signed requests: STS itself, or `--sts-endpoint` for tests.
#[derive(Clone, Debug, Default)]
pub struct Sts {
    pub endpoint: Option<String>,
}

#[derive(Deserialize)]
struct JwtHeader {
    alg: String,
    kid: Option<String>,
}

#[derive(Deserialize)]
struct JwtClaims {
    iss: String,
    aud: Audiences,
    sub: String,
    exp: u64,
    iat: u64,
    nbf: Option<u64>,
}

#[derive(Deserialize)]
#[serde(untagged)]
enum Audiences {
    One(String),
    Many(Vec<String>),
}

impl Audiences {
    fn contains(&self, wanted: &str) -> bool {
        match self {
            Audiences::One(one) => one == wanted,
            Audiences::Many(many) => many.iter().any(|one| one == wanted),
        }
    }
}

/// Checks a principal list an operator sends: at most `MAX_PRINCIPALS`, every field set, every
/// key one this server can check a signature with, every ARN an IAM role or user.
pub fn check(principals: &[Principal]) -> Result<(), String> {
    if principals.len() > MAX_PRINCIPALS {
        return Err(format!("at most {MAX_PRINCIPALS} principals"));
    }
    for principal in principals {
        match &principal.trust {
            Trust::Oidc {
                issuer,
                audience,
                subject,
                jwks,
            } => {
                if !issuer.starts_with("https://") || audience.is_empty() || subject.is_empty() {
                    return Err(
                        "an oidc principal needs an https issuer, an audience and a subject"
                            .to_string(),
                    );
                }
                if jwks.keys.is_empty() || jwks.keys.iter().any(|key| public_key(key).is_none()) {
                    return Err("jwks needs keys, each RSA (n, e) or EC P-256 (x, y)".to_string());
                }
            }
            Trust::Aws { arn } => {
                if iam_arn(arn).is_none() {
                    return Err(format!(
                        "{arn} is not an IAM role or user ARN (arn:aws:iam::<account>:role/<name>)"
                    ));
                }
            }
        }
    }

    Ok(())
}

/// The claims an OIDC ID token gets for `disk`, when one of `principals` trusts it.
pub fn admit_oidc(
    principals: &[Principal],
    disk: &str,
    jwt: &str,
    now: u64,
) -> Result<Claims, Refusal> {
    let refused = || Refusal::new(libc::EACCES, "the disk does not trust this identity");
    let Some((signed, signature)) = jwt.rsplit_once('.') else {
        return Err(refused());
    };
    let Some((header, payload)) = signed.split_once('.') else {
        return Err(refused());
    };
    let decode = |part: &str| URL_SAFE_NO_PAD.decode(part).ok();
    let header: JwtHeader = decode(header)
        .filter(|bytes| !has_crit(bytes))
        .and_then(|bytes| serde_json::from_slice(&bytes).ok())
        .ok_or_else(refused)?;
    let claims: JwtClaims = decode(payload)
        .and_then(|bytes| serde_json::from_slice(&bytes).ok())
        .ok_or_else(refused)?;
    let signature = decode(signature).ok_or_else(refused)?;
    if claims.exp <= now
        || claims.nbf.is_some_and(|nbf| nbf > now + CLOCK_SKEW_SECS)
        || claims.iat > now + MAX_IAT_AHEAD_SECS
    {
        return Err(Refusal::new(libc::EACCES, "the identity token has expired"));
    }
    let trusted = principals
        .iter()
        .filter(|principal| match &principal.trust {
            Trust::Oidc {
                issuer,
                audience,
                subject,
                jwks,
            } => {
                *issuer == claims.iss
                    && claims.aud.contains(audience)
                    && *subject == claims.sub
                    && jwks.keys.iter().any(|key| {
                        let kid =
                            header.kid.is_none() || key.kid.is_none() || header.kid == key.kid;
                        kid && verifies(key, &header.alg, signed.as_bytes(), &signature)
                    })
            }
            Trust::Aws { .. } => false,
        });
    let write = trusted
        .map(|principal| principal.write)
        .reduce(|a, b| a || b);

    write
        .map(|write| identity_claims(disk, write, claims.iat.min(now), claims.exp))
        .ok_or_else(refused)
}

/// The claims a signed `GetCallerIdentity` request gets for `disk`: the request must name the
/// disk and its time in signed headers and be fresh; STS answers who signed it, which one of `principals`
/// must be.
pub async fn admit_aws(
    principals: &[Principal],
    sts: &Sts,
    disk: &str,
    request: &SignedRequest,
    now: u64,
) -> Result<Claims, Refusal> {
    let refused = |why: &str| Refusal::new(libc::EACCES, why);
    let aws = |principal: &Principal| matches!(principal.trust, Trust::Aws { .. });
    if !principals.iter().any(aws) {
        return Err(refused("the disk does not trust this identity"));
    }
    let mut names: Vec<String> = request
        .headers
        .iter()
        .map(|(name, _)| name.to_ascii_lowercase())
        .collect();
    names.sort_unstable();
    let twice = names.windows(2).any(|pair| pair[0] == pair[1]);
    if twice
        || names
            .iter()
            .any(|name| !STS_HEADERS.contains(&name.as_str()))
    {
        return Err(refused("the signed request has a header it may not have"));
    }
    let signed_headers = request
        .header("authorization")
        .and_then(|value| value.split("SignedHeaders=").nth(1))
        .and_then(|rest| rest.split(',').next())
        .unwrap_or_default();
    let signed: Vec<&str> = signed_headers.split(';').collect();
    if request.header(DISK_HEADER) != Some(disk)
        || !signed.contains(&DISK_HEADER)
        || !signed.contains(&"host")
        || !signed.contains(&"x-amz-date")
    {
        return Err(refused("the signed request does not name this disk"));
    }
    let signed_at = request
        .header("x-amz-date")
        .and_then(|stamp| chrono::NaiveDateTime::parse_from_str(stamp, "%Y%m%dT%H%M%SZ").ok())
        .map(|time| time.and_utc().timestamp().max(0) as u64)
        .ok_or_else(|| refused("the signed request has no time"))?;
    if signed_at.abs_diff(now) > CLOCK_SKEW_SECS {
        return Err(refused("the signed request is too old or from the future"));
    }
    let host = request.header("host").unwrap_or_default();
    if !is_sts_host(host) {
        return Err(refused("the signed request is not for STS"));
    }
    let caller = tokio::time::timeout(STS_TIMEOUT, ask_sts(sts, host, request))
        .await
        .map_err(|_| Refusal::new(libc::EAGAIN, "STS did not answer in time"))?
        .map_err(|error| {
            eprintln!("file-system: STS refused an identity: {error:#}");
            refused("STS did not accept the signed request")
        })?;
    let write = principals
        .iter()
        .filter(|principal| match &principal.trust {
            Trust::Aws { arn } => arn_matches(arn, &caller),
            Trust::Oidc { .. } => false,
        })
        .map(|principal| principal.write)
        .reduce(|a, b| a || b)
        .ok_or_else(|| refused("the disk does not trust this identity"))?;

    Ok(identity_claims(
        disk,
        write,
        signed_at.min(now),
        now + AWS_LIFE_SECS,
    ))
}

/// True when `caller`, the ARN STS answered, is `trusted`: the same ARN, or for a trusted IAM
/// role any session of it in the same account and partition.
pub fn arn_matches(trusted: &str, caller: &str) -> bool {
    if trusted == caller {
        return true;
    }
    let (Some((partition, account, kind, name)), Some(caller)) =
        (iam_arn(trusted), caller.strip_prefix("arn:"))
    else {
        return false;
    };
    let role = name.rsplit('/').next().unwrap_or(name);
    let session = format!("{partition}:sts::{account}:assumed-role/{role}/");

    kind == "role"
        && caller
            .strip_prefix(&session)
            .is_some_and(|rest| !rest.is_empty() && !rest.contains('/'))
}

/// The claims of an identity issued in second `iat`. It counts as issued when that began, so a
/// revocation within it refuses one too many and never one too few.
fn identity_claims(disk: &str, write: bool, iat: u64, exp: u64) -> Claims {
    Claims {
        aud: Audience::Mount,
        disk: disk.to_string(),
        exp: exp,
        iat_ms: iat.saturating_mul(1000),
        write: write,
        sub: None,
        root: None,
        once: false,
        anywhere: false,
    }
}

/// `(partition, account, role or user, name with its path)` of an IAM role or user ARN.
fn iam_arn(arn: &str) -> Option<(&str, &str, &str, &str)> {
    let mut parts = arn.splitn(6, ':');
    let (Some("arn"), Some(partition), Some("iam"), Some(""), Some(account), Some(resource)) = (
        parts.next(),
        parts.next(),
        parts.next(),
        parts.next(),
        parts.next(),
        parts.next(),
    ) else {
        return None;
    };
    let (kind, name) = resource.split_once('/')?;
    let fine = partition.starts_with("aws")
        && account.len() == 12
        && account.bytes().all(|byte| byte.is_ascii_digit())
        && matches!(kind, "role" | "user")
        && !name.is_empty();

    fine.then_some((partition, account, kind, name))
}

/// `sts.amazonaws.com` or `sts.<region>.amazonaws.com`.
fn is_sts_host(host: &str) -> bool {
    host == "sts.amazonaws.com"
        || host
            .strip_prefix("sts.")
            .and_then(|rest| rest.strip_suffix(".amazonaws.com"))
            .is_some_and(|region| {
                !region.is_empty()
                    && region.bytes().all(|byte| {
                        byte.is_ascii_lowercase() || byte.is_ascii_digit() || byte == b'-'
                    })
            })
}

/// Sends the signed request to STS and answers the ARN in its `GetCallerIdentity` result.
async fn ask_sts(sts: &Sts, host: &str, request: &SignedRequest) -> anyhow::Result<String> {
    let (tls, address) = match &sts.endpoint {
        Some(endpoint) => {
            let url = url::Url::parse(endpoint)?;
            let port = url.port_or_known_default().unwrap_or(443);
            let address = format!("{}:{port}", url.host_str().unwrap_or_default());
            (url.scheme() == "https", address)
        }
        None => (true, format!("{host}:443")),
    };
    let mut text = format!(
        "POST / HTTP/1.1\r\nconnection: close\r\ncontent-length: {}\r\n",
        CALLER_IDENTITY.len()
    );
    for (name, value) in &request.headers {
        if name.contains(['\r', '\n', ':']) || value.contains(['\r', '\n']) {
            anyhow::bail!("a header of the signed request is not one line");
        }
        text.push_str(&format!("{name}: {value}\r\n"));
    }
    text.push_str("\r\n");
    text.push_str(CALLER_IDENTITY);
    let tcp = tokio::net::TcpStream::connect(&address).await?;
    let answer = match tls {
        true => {
            let name = rustls::pki_types::ServerName::try_from(host.to_string())?;
            let stream = sts_connector()?.connect(name, tcp).await?;
            exchange(stream, text.as_bytes()).await?
        }
        false => exchange(tcp, text.as_bytes()).await?,
    };
    let answer = String::from_utf8_lossy(&answer);
    let status = answer.split_whitespace().nth(1).unwrap_or_default();
    if status != "200" {
        anyhow::bail!("STS answered {status}");
    }
    let arn = answer
        .split("<Arn>")
        .nth(1)
        .and_then(|rest| rest.split("</Arn>").next())
        .ok_or_else(|| anyhow::anyhow!("STS answered no Arn"))?;

    Ok(arn.trim().to_string())
}

/// Sends `request` and reads the answer up to `STS_ANSWER_BYTES`, until the server closes.
async fn exchange(
    mut stream: impl AsyncRead + AsyncWrite + Unpin,
    request: &[u8],
) -> std::io::Result<Vec<u8>> {
    stream.write_all(request).await?;
    let mut answer = Vec::new();
    stream
        .take(STS_ANSWER_BYTES)
        .read_to_end(&mut answer)
        .await?;

    Ok(answer)
}

/// TLS to STS, trusting the Mozilla roots. Uses the ring provider on purpose: it builds
/// without a C toolchain.
#[allow(deprecated)]
fn sts_connector() -> anyhow::Result<tokio_rustls::TlsConnector> {
    let provider = Arc::new(rustls::crypto::ring::default_provider());
    let roots = rustls::RootCertStore {
        roots: webpki_roots::TLS_SERVER_ROOTS.to_vec(),
    };
    let config = rustls::ClientConfig::builder_with_provider(provider)
        .with_safe_default_protocol_versions()?
        .with_root_certificates(roots)
        .with_no_client_auth();

    Ok(tokio_rustls::TlsConnector::from(Arc::new(config)))
}

/// The key `jwk` as ring checks signatures with it, and the JWT algorithm it signs with.
fn public_key(jwk: &Jwk) -> Option<(&'static str, Vec<u8>, Vec<u8>)> {
    let decode = |value: &Option<String>| URL_SAFE_NO_PAD.decode(value.as_deref()?).ok();
    match (jwk.kty.as_str(), jwk.crv.as_deref()) {
        ("RSA", _) => Some(("RS256", decode(&jwk.n)?, decode(&jwk.e)?)),
        ("EC", Some("P-256")) => {
            let (x, y) = (decode(&jwk.x)?, decode(&jwk.y)?);
            (x.len() == 32 && y.len() == 32).then_some(("ES256", x, y))
        }
        _ => None,
    }
}

/// True when `signature` over `signed` checks with `jwk` under `alg`.
fn verifies(jwk: &Jwk, alg: &str, signed: &[u8], signature: &[u8]) -> bool {
    let Some((wanted, a, b)) = public_key(jwk) else {
        return false;
    };
    if alg != wanted {
        return false;
    }
    match wanted {
        "RS256" => ring::signature::RsaPublicKeyComponents { n: &a, e: &b }
            .verify(
                &ring::signature::RSA_PKCS1_2048_8192_SHA256,
                signed,
                signature,
            )
            .is_ok(),
        _ => {
            let point = [&[4u8][..], &a, &b].concat();
            ring::signature::UnparsedPublicKey::new(
                &ring::signature::ECDSA_P256_SHA256_FIXED,
                point,
            )
            .verify(signed, signature)
            .is_ok()
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// An RS256 token made with openssl for this test, whose private key was thrown away.
    const RS256_N: &str = "qTNQFI-vKEMpT6gZzdqdNbb6cq3jIop4TsKdi1QK6ARg75yAt-JxsubdopHMGU1LZQRbCEtVeBUvxOOyNLT6khmqUdyhy_xf8BjE_LJUjZJC1EabIH44Y4lcfl5Qg3WSrV5x0hQzyFP1nzEzwbkZuISmm0pfm_VJuR2WQEqDT6YW9OazVJWqnr5bf_ssUl8tyob8IgpOR7smSp74fn61VHw3DPNIXXvoTehzcK9Yo1JND_TGlwebw-uR-6CWY1lBnXngiTroMisgRjx_qTmlGgZp4vFr_KMD4EafuvdKEzRlE-YFJXUWKl_iFICmekFrai6rJi352YvWCkBMICKKdw";
    const RS256_JWT: &str = "eyJhbGciOiJSUzI1NiIsImtpZCI6InIxIiwidHlwIjoiSldUIn0.eyJpc3MiOiJodHRwczovL2lzc3Vlci50ZXN0IiwiYXVkIjpbImZpbGUtc3lzdGVtIiwib3RoZXIiXSwic3ViIjoiYWdlbnQiLCJpYXQiOjE3MDAwMDAwMDAsImV4cCI6NDEwMjQ0NDgwMH0.PGZZQlb7Pquv1A4PG0AywevbvX5oTz-AcZWWt8CQtW-S5BiKgd_jA7V_7UpHR_F2QHmWdJpL93r6tcW21idrtXmJI3Jj7QfIQiImxqaSi7gdmKjXDsw_aMV_glCJ61pJuxq0hNrovtnfILE9SMQJgiJ7Xz-mAI334uk4nCW8CF2ktPo4lVZY7jQUtoNPJVPW6xAXCc2NzWPGXnxx6mrJs_S2ZvNsuwIFCO3XiFpGaM8i3iCoQxUKrUiVTnxRppKBGk7TaI1QqDiKQeDhKGILtN_mLdMb1ufJ_zugbbEObP_dbfz9iJq1DBFAD82HpDWnFLMNKhswFcciK14_-mm-ig";

    fn rsa_principal(kid: &str, write: bool) -> Principal {
        let key = Jwk {
            kty: "RSA".to_string(),
            kid: Some(kid.to_string()),
            crv: None,
            n: Some(RS256_N.to_string()),
            e: Some("AQAB".to_string()),
            x: None,
            y: None,
        };
        Principal {
            trust: Trust::Oidc {
                issuer: "https://issuer.test".to_string(),
                audience: "file-system".to_string(),
                subject: "agent".to_string(),
                jwks: Jwks { keys: vec![key] },
            },
            write: write,
        }
    }

    #[test]
    fn rs256_token_checks_with_its_key_and_audience_list() {
        let now = 1_800_000_000;
        let claims = admit_oidc(&[rsa_principal("r1", true)], "main", RS256_JWT, now).unwrap();
        assert_eq!(
            (
                claims.disk.as_str(),
                claims.write,
                claims.iat_ms,
                claims.exp
            ),
            ("main", true, 1_700_000_000_000, 4_102_444_800)
        );
        assert!(admit_oidc(&[rsa_principal("r2", true)], "main", RS256_JWT, now).is_err());
        let (signed, _) = RS256_JWT.rsplit_once('.').unwrap();
        let forged = format!("{signed}.{}", URL_SAFE_NO_PAD.encode([0u8; 256]));
        assert!(admit_oidc(&[rsa_principal("r1", true)], "main", &forged, now).is_err());
        assert!(check(&[rsa_principal("r1", false)]).is_ok());
    }

    #[test]
    fn role_arn_matches_its_sessions_in_its_account_only() {
        let role = "arn:aws:iam::111122223333:role/team/agent";
        assert!(arn_matches(
            role,
            "arn:aws:sts::111122223333:assumed-role/agent/session-1"
        ));
        assert!(!arn_matches(
            role,
            "arn:aws:sts::444455556666:assumed-role/agent/session-1"
        ));
        assert!(!arn_matches(
            role,
            "arn:aws:sts::111122223333:assumed-role/agents/session-1"
        ));
        assert!(!arn_matches(
            role,
            "arn:aws:sts::111122223333:assumed-role/agent/"
        ));
        let user = "arn:aws:iam::111122223333:user/ci";
        assert!(arn_matches(user, user));
        assert!(!arn_matches(
            user,
            "arn:aws:sts::111122223333:assumed-role/ci/x"
        ));
        assert!(iam_arn("arn:aws:iam::12:role/x").is_none());
        assert!(is_sts_host("sts.eu-west-1.amazonaws.com"));
        assert!(!is_sts_host("sts.evil.example.com"));
        assert!(!is_sts_host("sts.a/b.amazonaws.com"));
    }
}
