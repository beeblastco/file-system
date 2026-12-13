//! `byeol serve` with `--tls-cert` and `--tls-key`: a self-signed certificate made by openssl,
//! a rustls client that trusts exactly that certificate, mounts and admin API both over TLS.

use byeol::proto::{
    Audience, Claims, Kind, Lease, Op, ROOT_INO, Request, Response, mint_token, read_frame,
    unix_now, write_frame,
};
use std::io::{BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::process::{Command, Stdio};
use std::sync::Arc;
use std::time::{Duration, Instant};

const ADMIN_SECRET: &str = "admin-secret-for-tests-at-least-32-bytes";
const TOKEN_SECRET: &str = "token-secret-for-tests-at-least-32-bytes";

fn free_address() -> String {
    format!(
        "localhost:{}",
        TcpListener::bind("127.0.0.1:0")
            .unwrap()
            .local_addr()
            .unwrap()
            .port()
    )
}

#[test]
#[allow(deprecated)]
fn mount_and_admin_over_tls() {
    let scratch = tempfile::tempdir().unwrap();
    let (cert, key) = (
        scratch.path().join("cert.pem"),
        scratch.path().join("key.pem"),
    );
    let made = Command::new("openssl")
        .args([
            "req",
            "-x509",
            "-newkey",
            "rsa:2048",
            "-nodes",
            "-days",
            "1",
            "-subj",
            "/CN=localhost",
        ])
        .args([
            "-addext",
            "subjectAltName=DNS:localhost",
            "-addext",
            "basicConstraints=critical,CA:FALSE",
        ])
        .arg("-keyout")
        .arg(&key)
        .arg("-out")
        .arg(&cert)
        .stderr(Stdio::null())
        .status()
        .unwrap();
    assert!(made.success(), "openssl could not make a certificate");
    let (mounts, admin) = (free_address(), free_address());
    let mut server = Command::new(env!("CARGO_BIN_EXE_byeol"))
        .args(["serve", "--listen", &mounts, "--admin", &admin])
        .args([
            "--store",
            &format!("file://{}", scratch.path().join("store").display()),
        ])
        .arg("--data-dir")
        .arg(scratch.path().join("data"))
        .arg("--tls-cert")
        .arg(&cert)
        .arg("--tls-key")
        .arg(&key)
        .env("BYEOL_TOKEN_SECRET", TOKEN_SECRET)
        .env("BYEOL_ADMIN_SECRET", ADMIN_SECRET)
        .stdout(Stdio::null())
        .spawn()
        .unwrap();

    let mut roots = rustls::RootCertStore::empty();
    for found in rustls_pemfile::certs(&mut BufReader::new(std::fs::File::open(&cert).unwrap())) {
        roots.add(found.unwrap()).unwrap();
    }
    let provider = Arc::new(rustls::crypto::ring::default_provider());
    let config = rustls::ClientConfig::builder_with_provider(provider)
        .with_safe_default_protocol_versions()
        .unwrap()
        .with_root_certificates(roots)
        .with_no_client_auth();
    let config = Arc::new(config);
    let agent = ureq::AgentBuilder::new().tls_config(config.clone()).build();
    let deadline = Instant::now() + Duration::from_secs(20);
    while agent
        .get(&format!("https://{admin}/healthz"))
        .call()
        .is_err()
    {
        assert!(Instant::now() < deadline, "server did not come up over TLS");
        std::thread::sleep(Duration::from_millis(20));
    }

    // Admin API over HTTPS; plain HTTP to the same port gets nothing.
    let bearer = format!("Bearer {ADMIN_SECRET}");
    let created = agent
        .put(&format!("https://{admin}/v1/disks/secure"))
        .set("Authorization", &bearer)
        .call()
        .unwrap();
    assert_eq!(created.status(), 201);
    assert!(
        ureq::get(&format!("http://{admin}/healthz"))
            .timeout(Duration::from_secs(2))
            .call()
            .is_err()
    );

    // The wire protocol over TLS.
    let name = rustls::pki_types::ServerName::try_from("localhost").unwrap();
    let connection = rustls::ClientConnection::new(config.clone(), name).unwrap();
    let mut stream = rustls::StreamOwned::new(connection, TcpStream::connect(&mounts).unwrap());
    let token = mint_token(
        TOKEN_SECRET.as_bytes(),
        &Claims {
            aud: Audience::Mount,
            disk: "secure".to_string(),
            exp: unix_now() + 600,
            iat: unix_now(),
            write: true,
            sub: None,
            root: None,
        },
    );
    write_frame(
        &mut stream,
        &Request::Hello {
            token: token.clone(),
            client_id: "tls-mount".to_string(),
            resume_at: None,
            delegated: Vec::new(),
        },
    )
    .unwrap();
    assert!(matches!(
        read_frame(&mut stream).unwrap(),
        Response::Welcome {
            lease: Lease::Whole,
            ..
        }
    ));
    let body = vec![9u8; 3 << 20];
    let ops = vec![
        Op::Create {
            parent: ROOT_INO,
            name: b"file".to_vec(),
            ino: 2,
            kind: Kind::File,
            mode: 0o644,
            uid: 0,
            gid: 0,
            target: None,
            mtime_ns: 1,
        },
        Op::Write {
            ino: 2,
            offset: 0,
            data: body.clone(),
        },
    ];
    write_frame(
        &mut stream,
        &Request::Commit {
            id: 1,
            seen: 0,
            ops: ops,
            durable: true,
        },
    )
    .unwrap();
    assert_eq!(
        read_frame::<Response>(&mut stream).unwrap(),
        Response::Committed {
            seq: 1,
            created: Vec::new(),
            delegated: Vec::new(),
            inos: None,
        }
    );
    write_frame(
        &mut stream,
        &Request::Read {
            ino: 2,
            offset: 0,
            len: 4 << 20,
        },
    )
    .unwrap();
    assert_eq!(
        read_frame::<Response>(&mut stream).unwrap(),
        Response::Data { data: body.clone() }
    );
    let fetched = agent
        .get(&format!("https://{admin}/v1/disks/secure/file?path=/file"))
        .set("Authorization", &bearer)
        .call()
        .unwrap();
    let mut bytes = Vec::new();
    fetched.into_reader().read_to_end(&mut bytes).unwrap();
    assert_eq!(bytes, body);

    // A client that speaks plain TCP to the TLS port is not answered.
    let mut plain = TcpStream::connect(&mounts).unwrap();
    plain
        .set_read_timeout(Some(Duration::from_secs(12)))
        .unwrap();
    write_frame(
        &mut plain,
        &Request::Hello {
            token: token,
            client_id: "plain".to_string(),
            resume_at: None,
            delegated: Vec::new(),
        },
    )
    .unwrap();
    plain.flush().unwrap();
    assert!(read_frame::<Response>(&mut plain).is_err());

    server.kill().unwrap();
    server.wait().unwrap();
}
