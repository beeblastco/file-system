//! `file-system serve` with `--tls-cert` and `--tls-key`: a self-signed certificate made by
//! openssl, a rustls client that trusts exactly that certificate, mounts and admin API both over
//! TLS.

use file_system::proto::{
    Audience, Claims, Greeting, Kind, Lease, Op, ROOT_INO, Request, Response, mint_token,
    read_frame, unix_now, unix_now_ms, write_frame,
};
use std::io::{BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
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

/// A server in `scratch` with a self-signed certificate for `localhost`, up over TLS: the
/// process, its mount and admin addresses, the certificate and a client config that trusts it.
#[allow(deprecated)]
fn tls_server(
    scratch: &Path,
    extra: &[&str],
) -> (Child, String, String, PathBuf, Arc<rustls::ClientConfig>) {
    let (cert, key) = (scratch.join("cert.pem"), scratch.join("key.pem"));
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
    let server = Command::new(env!("CARGO_BIN_EXE_file-system"))
        .args(["serve", "--listen", &mounts, "--admin", &admin])
        .args([
            "--store",
            &format!("file://{}", scratch.join("store").display()),
        ])
        .arg("--data-dir")
        .arg(scratch.join("data"))
        .arg("--tls-cert")
        .arg(&cert)
        .arg("--tls-key")
        .arg(&key)
        .args(extra)
        .env("FILE_SYSTEM_TOKEN_SECRET", TOKEN_SECRET)
        .env("FILE_SYSTEM_ADMIN_SECRET", ADMIN_SECRET)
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

    (server, mounts, admin, cert, config)
}

#[test]
fn mount_and_admin_over_tls() {
    let scratch = tempfile::tempdir().unwrap();
    let (mut server, mounts, admin, _, config) = tls_server(scratch.path(), &[]);
    let agent = ureq::AgentBuilder::new().tls_config(config.clone()).build();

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
            iat_ms: unix_now_ms(),
            write: true,
            sub: None,
            root: None,
            once: false,
            anywhere: false,
        },
    );
    write_frame(
        &mut stream,
        &Greeting::new(&Request::Hello {
            token: token.clone(),
            client_id: "tls-mount".to_string(),
            identity: None,
            resume_at: None,
            delegated: Vec::new(),
            mode: file_system::proto::WriteMode::Auto,
            rules: Vec::new(),
            run: 0,
        }),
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
    let numbers = Request::Commit {
        id: 1,
        seen: 0,
        ops: vec![Op::Numbers],
        durable: false,
    };
    write_frame(&mut stream, &numbers).unwrap();
    let answer = read_frame::<Response>(&mut stream).unwrap();
    assert!(matches!(answer, Response::Committed { seq: 1, .. }));
    write_frame(
        &mut stream,
        &Request::Commit {
            id: 2,
            seen: 1,
            ops: ops,
            durable: true,
        },
    )
    .unwrap();
    assert_eq!(
        read_frame::<Response>(&mut stream).unwrap(),
        Response::Committed {
            seq: 2,
            created: Vec::new(),
            delegated: Vec::new(),
            inos: None,
            lost: Vec::new(),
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
        &Greeting::new(&Request::Hello {
            token: token,
            client_id: "plain".to_string(),
            identity: None,
            resume_at: None,
            delegated: Vec::new(),
            mode: file_system::proto::WriteMode::Auto,
            rules: Vec::new(),
            run: 0,
        }),
    )
    .unwrap();
    plain.flush().unwrap();
    assert!(read_frame::<Response>(&mut plain).is_err());

    server.kill().unwrap();
    server.wait().unwrap();
}

/// The admin port counts among the server's connections and handshakes: a silent peer holds a
/// handshake's place until it goes, one over the cap is dropped at once, and a connection that
/// sent a request holds none.
#[test]
fn the_admin_port_has_the_connection_caps() {
    let scratch = tempfile::tempdir().unwrap();
    let (mut server, _, admin, _, config) = tls_server(scratch.path(), &["--max-handshakes", "2"]);
    let agent = ureq::AgentBuilder::new().tls_config(config).build();
    let healthy = || {
        agent
            .get(&format!("https://{admin}/healthz"))
            .call()
            .is_ok()
    };
    let silent = || TcpStream::connect(&admin).unwrap();
    let dropped = |mut stream: TcpStream| {
        let wait = Some(Duration::from_secs(2));
        stream.set_read_timeout(wait).unwrap();
        match stream.read(&mut [0u8; 1]) {
            Ok(read) => read == 0,
            Err(error) => error.kind() == std::io::ErrorKind::ConnectionReset,
        }
    };
    assert!(healthy());
    let held = [silent(), silent()];
    std::thread::sleep(Duration::from_millis(200));
    assert!(dropped(silent()), "a third handshake was let in");
    drop(held);
    let deadline = Instant::now() + Duration::from_secs(5);
    while !healthy() {
        assert!(Instant::now() < deadline, "the places were not given back");
        std::thread::sleep(Duration::from_millis(50));
    }

    server.kill().unwrap();
    server.wait().unwrap();
}

/// Without `--ca` a mount trusts what the system trusts: a private CA in `SSL_CERT_FILE` is
/// enough, and without it the same server is refused.
#[test]
fn system_trust_store_is_used() {
    let scratch = tempfile::tempdir().unwrap();
    let (mut server, mounts, admin, cert, config) = tls_server(scratch.path(), &[]);
    let agent = ureq::AgentBuilder::new().tls_config(config).build();
    let created = agent
        .put(&format!("https://{admin}/v1/disks/trusted"))
        .set("Authorization", &format!("Bearer {ADMIN_SECRET}"))
        .call()
        .unwrap();
    assert_eq!(created.status(), 201);
    let token = mint_token(
        TOKEN_SECRET.as_bytes(),
        &Claims {
            aud: Audience::Mount,
            disk: "trusted".to_string(),
            exp: unix_now() + 600,
            iat_ms: unix_now_ms(),
            write: true,
            sub: Some("one".to_string()),
            root: None,
            once: false,
            anywhere: false,
        },
    );
    let revoke = |cert_file: Option<&Path>| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_file-system"));
        command
            .args(["revoke-self", "--server", &mounts, "--tls"])
            .env("FILE_SYSTEM_TOKEN", &token)
            .env_remove("SSL_CERT_DIR")
            .env_remove("SSL_CERT_FILE");
        if let Some(cert_file) = cert_file {
            command.env("SSL_CERT_FILE", cert_file);
        }
        command.output().unwrap()
    };
    let refused = revoke(None);
    assert!(
        !refused.status.success(),
        "a server no one trusts was let through"
    );
    let trusted = revoke(Some(&cert));
    assert!(
        trusted.status.success(),
        "{}",
        String::from_utf8_lossy(&trusted.stderr)
    );

    server.kill().unwrap();
    server.wait().unwrap();
}
