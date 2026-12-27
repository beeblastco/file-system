//! Records the real server for the Lean replay in `formal/`. Each test drives `file-system serve`
//! through its admin API and its wire protocol and writes what it asked and what came back to
//! `formal/replay/traces/<scenario>.jsonl`, one step per line. `formal/scripts/replay.sh` then
//! runs the Lean model over the same steps and compares.

mod common;

use common::s3::{Denies, FakeS3};
use common::{ADMIN_SECRET, Harness, TOKEN_SECRET};
use file_system::proto::{
    Audience, Claims, Greeting, Kind, Op, Request, Response, mint_token, read_frame, unix_now,
    unix_now_ms, write_frame,
};
use serde_json::{Value, json};
use std::collections::HashMap;
use std::io::Read;
use std::net::TcpStream;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

const FAST_PLAIN: [&str; 4] = ["--plain-quiet-secs", "1", "--plain-relist-secs", "2"];

/// The steps of one scenario, and the wire connections it holds open by name.
struct Trace {
    conns: HashMap<String, TcpStream>,
    lines: Vec<Value>,
    /// The run each mount last heard of.
    runs: HashMap<String, u64>,
    scenario: String,
}

impl Trace {
    fn new(scenario: &str) -> Trace {
        Trace {
            conns: HashMap::new(),
            lines: Vec::new(),
            runs: HashMap::new(),
            scenario: scenario.to_string(),
        }
    }

    /// One admin API call: `step` names it for the model, the rest is how to send it.
    fn api(
        &mut self,
        server: &Harness,
        step: Value,
        method: &str,
        url: &str,
        body: Option<&[u8]>,
    ) -> Value {
        let request = ureq::request(method, &format!("http://{}{url}", server.admin_address()))
            .set("Authorization", &format!("Bearer {ADMIN_SECRET}"))
            .set("Content-Type", "application/json");
        let response = match body {
            Some(body) => request.send_bytes(body),
            None => request.call(),
        };
        let response = match response {
            Ok(response) => response,
            Err(ureq::Error::Status(_, response)) => response,
            Err(error) => panic!("{method} {url}: {error}"),
        };
        let status = response.status();
        let version = response.header("x-file-system-version").map(str::to_string);
        let mut bytes = Vec::new();
        response.into_reader().read_to_end(&mut bytes).unwrap();
        let parsed: Value = serde_json::from_slice(&bytes).unwrap_or(Value::Null);
        let answer = json!({
            "status": status,
            "json": parsed,
            "text": String::from_utf8_lossy(&bytes),
            "version": version,
        });
        self.push(step, answer.clone());

        answer
    }

    fn bye(&mut self, conn: &str) {
        let mut stream = self.conns.remove(conn).unwrap();
        write_frame(&mut stream, &Request::Bye).unwrap();
        self.push(json!({ "op": "bye", "conn": conn }), Value::Null);
    }

    /// Renames `name` over `new_name`, both in the root, while that has the version `read` showed.
    fn replace(&mut self, conn: &str, id: u64, name: &str, new_name: &str, read: &Value) -> Value {
        let version = read["version"].as_str().unwrap();
        let (ino, ctime_ns) = version.split_once('-').unwrap();
        let step = json!({ "op": "replace", "conn": conn, "id": id, "version": version,
            "parent": 1, "name": name, "new_parent": 1, "new_name": new_name });
        let answer = match self.request(
            conn,
            &Request::Replace {
                id: id,
                seen: 0,
                parent: 1,
                name: name.as_bytes().to_vec(),
                new_parent: 1,
                new_name: new_name.as_bytes().to_vec(),
                ino: ino.parse().unwrap(),
                ctime_ns: ctime_ns.parse().unwrap(),
            },
        ) {
            Some(Response::Committed { seq, .. }) => json!({ "seq": seq }),
            Some(Response::Error { code, .. }) => json!({ "error": code }),
            other => json!({ "other": format!("{other:?}") }),
        };
        self.push(step, answer.clone());

        answer
    }

    /// Pulls as a mount does. `flushed` answers the latest flush it was asked for, `release`
    /// gives up the whole lease. Records the files it must hold its writes to back, and whether
    /// it owes a flush.
    fn pull(&mut self, conn: &str, flushed: Option<u64>, release: bool) -> Option<u64> {
        let request = Request::Pull {
            since: 0,
            release: release,
            flushed: flushed.unwrap_or(0),
            released: Vec::new(),
            holding: Vec::new(),
            rules: Vec::new(),
        };
        let Some(Response::Pulled { flush, held, .. }) = self.request(conn, &request) else {
            panic!("pull refused");
        };
        let step =
            json!({ "op": "pull", "conn": conn, "flushed": flushed.is_some(), "release": release });
        self.push(step, json!({ "flush": flush.is_some(), "held": held }));

        flush
    }

    fn commit(&mut self, conn: &str, id: u64, durable: bool, ops: Vec<Op>) -> Value {
        let step = json!({ "op": "commit", "conn": conn, "id": id, "durable": durable, "ops": ops_json(&ops) });
        let answer = match self.request(
            conn,
            &Request::Commit {
                id: id,
                seen: 0,
                ops: ops,
                durable: durable,
            },
        ) {
            Some(Response::Committed {
                seq, created, inos, ..
            }) => {
                json!({ "seq": seq, "created": created, "inos": inos })
            }
            Some(Response::Error { code, .. }) => json!({ "error": code }),
            other => json!({ "other": format!("{other:?}") }),
        };
        self.push(step, answer.clone());

        answer
    }

    /// Says `Hello` with a token of these claims, signed with the right secret or not.
    /// Connects as a mount that heard of a run when it was last there, or never did.
    fn hello(&mut self, server: &Harness, conn: &str, claims: &Claims, signed: bool) -> Value {
        let run = self.runs.get(conn).copied().unwrap_or(0);
        let secret = if signed {
            TOKEN_SECRET
        } else {
            "not-the-server-secret!"
        };
        let token = mint_token(secret.as_bytes(), claims);
        let mut stream = TcpStream::connect(server.mounts_address()).unwrap();
        stream
            .set_read_timeout(Some(Duration::from_secs(30)))
            .unwrap();
        write_frame(
            &mut stream,
            &Greeting::new(&Request::Hello {
                token: token,
                client_id: conn.to_string(),
                identity: None,
                resume_at: None,
                delegated: Vec::new(),
                mode: file_system::proto::WriteMode::Auto,
                rules: Vec::new(),
                run: run,
            }),
        )
        .unwrap();
        let answer = match read_frame::<Response>(&mut stream).unwrap() {
            Response::Welcome {
                lease,
                next_ino,
                head_seq,
                last_commit,
                opened,
                ..
            } => {
                self.conns.insert(conn.to_string(), stream);
                self.runs.insert(conn.to_string(), opened.run);
                json!({ "lease": format!("{lease:?}"), "next_ino": next_ino, "head_seq": head_seq,
                    "last_commit": last_commit, "run": opened.run, "began": opened.seq })
            }
            Response::Error { code, .. } => json!({ "error": code }),
            other => json!({ "other": format!("{other:?}") }),
        };
        let step = json!({
            "op": "hello", "conn": conn, "disk": claims.disk, "now": unix_now_ms(), "signed": signed, "run": run,
            "claims": { "aud": format!("{:?}", claims.aud), "exp": claims.exp, "iat_ms": claims.iat_ms, "write": claims.write },
        });
        self.push(step, answer.clone());

        answer
    }

    fn push(&mut self, step: Value, answer: Value) {
        let index = self.lines.len();
        self.lines.push(
            json!({ "scenario": self.scenario, "step": index, "do": step, "answer": answer }),
        );
    }

    fn request(&mut self, conn: &str, request: &Request) -> Option<Response> {
        let stream = self.conns.get_mut(conn).unwrap();
        write_frame(stream, request).ok()?;

        read_frame(stream).ok()
    }

    /// A `Tree` request on a live connection: answered, or refused because the token ran out.
    fn tree(&mut self, conn: &str) -> Value {
        let answer = match self.request(conn, &Request::Tree) {
            Some(Response::Tree { head_seq, .. }) => json!({ "head_seq": head_seq }),
            Some(Response::Error { code, .. }) => json!({ "error": code }),
            other => json!({ "other": format!("{other:?}") }),
        };
        self.push(
            json!({ "op": "tree", "conn": conn, "now": unix_now_ms() }),
            answer.clone(),
        );

        answer
    }

    fn wait(&mut self, seconds: u64) {
        std::thread::sleep(Duration::from_secs(seconds));
        self.push(json!({ "op": "wait", "secs": seconds }), Value::Null);
    }

    fn save(&self) {
        let dir = traces_dir();
        std::fs::create_dir_all(&dir).unwrap();
        let text: Vec<String> = self.lines.iter().map(Value::to_string).collect();
        std::fs::write(
            dir.join(format!("{}.jsonl", self.scenario)),
            text.join("\n") + "\n",
        )
        .unwrap();
    }
}

fn claims(disk: &str, exp: u64, iat_ms: u64, write: bool) -> Claims {
    Claims {
        aud: Audience::Mount,
        disk: disk.to_string(),
        exp: exp,
        iat_ms: iat_ms,
        write: write,
        sub: None,
        root: None,
        once: false,
        anywhere: false,
    }
}

fn dir_op(parent: u64, name: &str) -> Op {
    Op::Create {
        parent: parent,
        name: name.as_bytes().to_vec(),
        ino: 0,
        kind: Kind::Dir,
        mode: 0o755,
        uid: 0,
        gid: 0,
        target: None,
        mtime_ns: 1,
    }
}

/// Percent-encodes a path for a query string, keeping `/`.
fn encode(path: &str) -> String {
    path.bytes()
        .map(|byte| match byte {
            b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'-' | b'.' | b'_' | b'~' | b'/' => {
                (byte as char).to_string()
            }
            _ => format!("%{byte:02X}"),
        })
        .collect()
}

/// A new file in the root with a number that the mount picked.
fn numbered(name: &str, picked: u64) -> Op {
    let mut made = file_op(1, name);
    if let Op::Create { ino, .. } = &mut made {
        *ino = picked;
    }

    made
}

fn file_op(parent: u64, name: &str) -> Op {
    Op::Create {
        parent: parent,
        name: name.as_bytes().to_vec(),
        ino: 0,
        kind: Kind::File,
        mode: 0o644,
        uid: 0,
        gid: 0,
        target: None,
        mtime_ns: 1,
    }
}

fn ops_json(ops: &[Op]) -> Value {
    let one = |op: &Op| match op {
        Op::Create {
            parent,
            name,
            ino,
            kind,
            mode,
            target,
            ..
        } => json!({ "create": {
            "parent": parent, "name": String::from_utf8_lossy(name), "ino": ino,
            "kind": format!("{kind:?}"), "mode": mode,
            "target": target.as_ref().map(|t| String::from_utf8_lossy(t).to_string()) } }),
        Op::Link { parent, name, ino } => json!({ "link": {
            "parent": parent, "name": String::from_utf8_lossy(name), "ino": ino } }),
        Op::Rename {
            parent,
            name,
            new_parent,
            new_name,
        } => json!({ "rename": {
            "parent": parent, "name": String::from_utf8_lossy(name),
            "new_parent": new_parent, "new_name": String::from_utf8_lossy(new_name) } }),
        Op::SetAttr {
            ino,
            mode,
            size,
            atime_ns,
            ..
        } => json!({ "setattr": { "ino": ino, "mode": mode, "size": size, "atime": atime_ns } }),
        Op::Accessed { ino, atime_ns } => {
            json!({ "accessed": { "ino": ino, "atime": atime_ns } })
        }
        Op::Unlink { parent, name } => {
            json!({ "unlink": { "parent": parent, "name": String::from_utf8_lossy(name) } })
        }
        Op::Write { ino, offset, data } => json!({ "write": {
            "ino": ino, "offset": offset, "data": String::from_utf8_lossy(data) } }),
        Op::Append { ino, data } => json!({ "append": {
            "ino": ino, "data": String::from_utf8_lossy(data) } }),
        Op::Exchange {
            parent,
            name,
            new_parent,
            new_name,
        } => json!({ "exchange": {
            "parent": parent, "name": String::from_utf8_lossy(name),
            "new_parent": new_parent, "new_name": String::from_utf8_lossy(new_name) } }),
        Op::SetXattr {
            ino, name, flags, ..
        } => json!({ "setxattr": {
            "ino": ino, "name": String::from_utf8_lossy(name), "flags": flags } }),
        Op::RemoveXattr { ino, name } => json!({ "removexattr": {
            "ino": ino, "name": String::from_utf8_lossy(name) } }),
        Op::Numbers => json!("numbers"),
    };

    Value::Array(ops.iter().map(one).collect())
}

fn traces_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("formal/replay/traces")
}

fn write_op(ino: u64, offset: u64, data: &[u8]) -> Op {
    Op::Write {
        ino: ino,
        offset: offset,
        data: data.to_vec(),
    }
}

// The admin API calls a scenario makes, each recorded as one step.

fn create_disk(trace: &mut Trace, server: &Harness, disk: &str, body: Option<Value>) -> Value {
    let step = json!({
        "op": "create_disk",
        "disk": disk,
        "plain": body.as_ref().map(|b| b["plain"].clone()),
        "label": body.as_ref().map(|b| b["label"].clone()),
    });
    let bytes = body.map(|b| b.to_string().into_bytes());
    trace.api(
        server,
        step,
        "PUT",
        &format!("/v1/disks/{disk}"),
        bytes.as_deref(),
    )
}

fn change_exclude(
    trace: &mut Trace,
    server: &Harness,
    disk: &str,
    add: &[&str],
    remove: &[&str],
) -> Value {
    let step = json!({ "op": "change_exclude", "disk": disk, "add": add, "remove": remove });
    let body = json!({ "add": add, "remove": remove }).to_string();
    trace.api(
        server,
        step,
        "POST",
        &format!("/v1/disks/{disk}/exclude"),
        Some(body.as_bytes()),
    )
}

fn list_disks(trace: &mut Trace, server: &Harness) -> Value {
    trace.api(
        server,
        json!({ "op": "list_disks" }),
        "GET",
        "/v1/disks",
        None,
    )
}

fn delete_file(trace: &mut Trace, server: &Harness, disk: &str, path: &str) -> Value {
    let step = json!({ "op": "delete_file", "disk": disk, "path": path });
    trace.api(
        server,
        step,
        "DELETE",
        &format!("/v1/disks/{disk}/file?path={}", encode(path)),
        None,
    )
}

fn list(trace: &mut Trace, server: &Harness, disk: &str, path: &str) -> Value {
    let step = json!({ "op": "list", "disk": disk, "path": path });
    trace.api(
        server,
        step,
        "GET",
        &format!("/v1/disks/{disk}/files?path={}", encode(path)),
        None,
    )
}

fn read(trace: &mut Trace, server: &Harness, disk: &str, path: &str) -> Value {
    let step = json!({ "op": "read_file", "disk": disk, "path": path });
    trace.api(
        server,
        step,
        "GET",
        &format!("/v1/disks/{disk}/file?path={}", encode(path)),
        None,
    )
}

fn rename(trace: &mut Trace, server: &Harness, disk: &str, from: &str, to: &str) -> Value {
    rename_as(trace, server, disk, json!({ "from": from, "to": to }))
}

/// `rename` that may not replace anything.
fn rename_apart(trace: &mut Trace, server: &Harness, disk: &str, from: &str, to: &str) -> Value {
    let body = json!({ "from": from, "to": to, "replace": false });

    rename_as(trace, server, disk, body)
}

fn rename_as(trace: &mut Trace, server: &Harness, disk: &str, body: Value) -> Value {
    let mut step = body.clone();
    step["op"] = json!("rename");
    step["disk"] = json!(disk);
    let body = body.to_string();
    trace.api(
        server,
        step,
        "POST",
        &format!("/v1/disks/{disk}/rename"),
        Some(body.as_bytes()),
    )
}

fn restore(
    trace: &mut Trace,
    server: &Harness,
    disk: &str,
    name: &str,
    save_as: Option<&str>,
) -> Value {
    let step = json!({ "op": "restore", "disk": disk, "name": name, "save_as": save_as });
    let query = save_as.map(|s| format!("?save_as={s}")).unwrap_or_default();
    trace.api(
        server,
        step,
        "POST",
        &format!("/v1/disks/{disk}/snapshots/{name}/restore{query}"),
        None,
    )
}

fn revoke(trace: &mut Trace, server: &Harness, disk: &str, before: u64) -> Value {
    let step = json!({ "op": "revoke", "disk": disk, "before": before, "now": unix_now_ms() });
    let body = json!({ "before": before }).to_string();
    trace.api(
        server,
        step,
        "POST",
        &format!("/v1/disks/{disk}/revoke"),
        Some(body.as_bytes()),
    )
}

fn snapshot(trace: &mut Trace, server: &Harness, disk: &str, name: &str) -> Value {
    let step = json!({ "op": "snapshot", "disk": disk, "name": name });
    let body = json!({ "name": name }).to_string();
    trace.api(
        server,
        step,
        "POST",
        &format!("/v1/disks/{disk}/snapshots"),
        Some(body.as_bytes()),
    )
}

fn status(trace: &mut Trace, server: &Harness, disk: &str) -> Value {
    let step = json!({ "op": "status", "disk": disk });
    trace.api(server, step, "GET", &format!("/v1/disks/{disk}"), None)
}

fn write_file(
    trace: &mut Trace,
    server: &Harness,
    disk: &str,
    path: &str,
    body: &str,
    if_version: Option<&str>,
) -> Value {
    let step = json!({ "op": "write_file", "disk": disk, "path": path, "body": body, "if_version": if_version });
    let condition = if_version
        .map(|v| format!("&if_version={v}"))
        .unwrap_or_default();
    let url = format!("/v1/disks/{disk}/file?path={}{condition}", encode(path));
    trace.api(server, step, "PUT", &url, Some(body.as_bytes()))
}

fn append_file(
    trace: &mut Trace,
    server: &Harness,
    disk: &str,
    path: &str,
    body: &str,
    create: bool,
) -> Value {
    let step =
        json!({ "op": "append_file", "disk": disk, "path": path, "body": body, "create": create });
    let url = format!(
        "/v1/disks/{disk}/file?path={}&append=1{}",
        encode(path),
        if create { "&create=1" } else { "" }
    );
    trace.api(server, step, "POST", &url, Some(body.as_bytes()))
}

fn chmod(
    trace: &mut Trace,
    server: &Harness,
    disk: &str,
    path: &str,
    mode: u32,
    if_version: Option<&str>,
) -> Value {
    let step = json!({ "op": "chmod", "disk": disk, "path": path, "mode": mode, "if_version": if_version });
    let condition = if_version
        .map(|v| format!("&if_version={v}"))
        .unwrap_or_default();
    let url = format!(
        "/v1/disks/{disk}/file?path={}&mode={mode}{condition}",
        encode(path)
    );
    trace.api(server, step, "PATCH", &url, None)
}

/// The file API: writes, appends, chmod, renames, deletes, listings, and the path checks.
#[test]
fn replay_file_api() {
    let server = Harness::start(&[]);
    let mut trace = Trace::new("file_api");
    create_disk(&mut trace, &server, "files", None);
    write_file(&mut trace, &server, "files", "/docs/a.txt", "hello", None);
    read(&mut trace, &server, "files", "/docs/a.txt");
    append_file(&mut trace, &server, "files", "/docs/a.txt", " world", false);
    append_file(&mut trace, &server, "files", "/docs/new.txt", "x", false);
    append_file(&mut trace, &server, "files", "/docs/new.txt", "made", true);
    read(&mut trace, &server, "files", "/docs/a.txt");
    let version = read(&mut trace, &server, "files", "/docs/new.txt")["version"]
        .as_str()
        .map(str::to_string);
    chmod(
        &mut trace,
        &server,
        "files",
        "/docs/new.txt",
        0o600,
        version.as_deref(),
    );
    write_file(
        &mut trace,
        &server,
        "files",
        "/docs/new.txt",
        "stale",
        version.as_deref(),
    );
    let fresh = read(&mut trace, &server, "files", "/docs/new.txt")["version"]
        .as_str()
        .map(str::to_string);
    write_file(
        &mut trace,
        &server,
        "files",
        "/docs/new.txt",
        "fresh",
        fresh.as_deref(),
    );
    rename(
        &mut trace,
        &server,
        "files",
        "/docs/new.txt",
        "/moved/deep/n.txt",
    );
    list(&mut trace, &server, "files", "/");
    list(&mut trace, &server, "files", "/docs");
    list(&mut trace, &server, "files", "/moved/deep");
    write_file(&mut trace, &server, "files", "/docs", "into a dir", None);
    read(&mut trace, &server, "files", "/docs");
    delete_file(&mut trace, &server, "files", "/docs");
    delete_file(&mut trace, &server, "files", "/docs/a.txt");
    delete_file(&mut trace, &server, "files", "/docs");
    delete_file(&mut trace, &server, "files", "/");
    read(&mut trace, &server, "files", "/docs/a.txt");
    for bad in [
        "/a/../b",
        "/./x",
        "..",
        "/x/\0y",
        &format!("/{}", "n".repeat(256)),
    ] {
        read(&mut trace, &server, "files", bad);
        write_file(&mut trace, &server, "files", bad, "no", None);
    }
    write_file(&mut trace, &server, "files", "//a///b//", "slashes", None);
    read(&mut trace, &server, "files", "/a/b");
    rename(&mut trace, &server, "files", "/a", "/a/b/inside");
    rename(&mut trace, &server, "files", "/", "/x");
    write_file(&mut trace, &server, "files", "/c", "c", None);
    for (from, to) in [
        ("/a/b", "/c"),
        ("/a/b", "/a"),
        ("/a", "/c"),
        ("/none", "/c"),
        ("/a/b", "/c/below"),
        ("/c", "/c"),
        ("/a/b", "/new/d"),
        ("/c", "/a"),
        ("/new", "/a"),
        ("/a", "/new"),
        ("/", "/c"),
    ] {
        rename_apart(&mut trace, &server, "files", from, to);
    }
    list(&mut trace, &server, "files", "/");
    read(&mut trace, &server, "files", "/c");
    read(&mut trace, &server, "files", "/new/d");
    trace.save();
}

/// A path that comes to name another file with the same ctime: one mount commit makes `/d/f`
/// and `/e/f`, two renames swap them, and a write with the version read from the first lands
/// on the second (FINDINGS F2). A read's atime (`Accessed`) then keeps the version.
#[test]
fn replay_if_version_across_inodes() {
    let server = Harness::start(&[]);
    let mut trace = Trace::new("if_version_aba");
    create_disk(&mut trace, &server, "aba", None);
    let now = unix_now();
    trace.hello(
        &server,
        "m1",
        &claims("aba", now + 600, unix_now_ms(), true),
        true,
    );
    trace.commit(
        "m1",
        1,
        true,
        vec![
            dir_op(1, "d"),
            dir_op(1, "e"),
            file_op(2, "f"),
            file_op(3, "f"),
            write_op(4, 0, b"AAA"),
            write_op(5, 0, b"BBB"),
        ],
    );
    trace.bye("m1");
    let version = read(&mut trace, &server, "aba", "/d/f")["version"]
        .as_str()
        .map(str::to_string);
    read(&mut trace, &server, "aba", "/e/f");
    rename(&mut trace, &server, "aba", "/d", "/x");
    rename(&mut trace, &server, "aba", "/e", "/d");
    write_file(
        &mut trace,
        &server,
        "aba",
        "/d/f",
        "CCC",
        version.as_deref(),
    );
    read(&mut trace, &server, "aba", "/d/f");
    let moved = read(&mut trace, &server, "aba", "/x/f")["version"]
        .as_str()
        .map(str::to_string);
    let now = unix_now();
    trace.hello(
        &server,
        "m2",
        &claims("aba", now + 600, unix_now_ms(), true),
        true,
    );
    let atime_ns = 1_000_000_000 * now as i64;
    trace.commit("m2", 1, true, vec![Op::Accessed { ino: 4, atime_ns }]);
    trace.bye("m2");
    write_file(
        &mut trace,
        &server,
        "aba",
        "/x/f",
        "read, not changed",
        moved.as_deref(),
    );
    trace.save();
}

/// Snapshots, restore with and without `save_as`, and a `save_as` that exists.
#[test]
fn replay_snapshots_and_restore() {
    let server = Harness::start(&[]);
    let mut trace = Trace::new("snapshots");
    create_disk(&mut trace, &server, "snap", None);
    write_file(&mut trace, &server, "snap", "/a", "one", None);
    snapshot(&mut trace, &server, "snap", "s1");
    snapshot(&mut trace, &server, "snap", "s1");
    write_file(&mut trace, &server, "snap", "/a", "two", None);
    write_file(&mut trace, &server, "snap", "/b", "bee", None);
    restore(&mut trace, &server, "snap", "s1", Some("s1"));
    restore(&mut trace, &server, "snap", "nope", None);
    restore(&mut trace, &server, "snap", "s1", Some("keep"));
    read(&mut trace, &server, "snap", "/a");
    read(&mut trace, &server, "snap", "/b");
    list(&mut trace, &server, "snap", "/");
    restore(&mut trace, &server, "snap", "keep", None);
    read(&mut trace, &server, "snap", "/a");
    read(&mut trace, &server, "snap", "/b");
    write_file(&mut trace, &server, "snap", "/a", "three", None);
    restore(&mut trace, &server, "snap", "s1", None);
    read(&mut trace, &server, "snap", "/a");
    trace.save();
}

/// Tokens: audience, expiry, signature, revocation at the boundary, read-only commits, and a
/// live connection cut 5 s after a revocation reached it.
#[test]
fn replay_tokens() {
    let server = Harness::start(&[]);
    let mut trace = Trace::new("tokens");
    create_disk(&mut trace, &server, "tok", None);
    let now = unix_now();
    // So that a token from just before the cut is not from before the disk.
    std::thread::sleep(Duration::from_millis(20));
    let cut = unix_now_ms();
    let live = claims("tok", now + 600, cut, true);
    trace.hello(&server, "live", &live, true);
    revoke(&mut trace, &server, "tok", cut);
    trace.hello(
        &server,
        "before-cut",
        &claims("tok", now + 600, cut - 1, true),
        true,
    );
    trace.hello(
        &server,
        "at-cut",
        &claims("tok", now + 600, cut, true),
        true,
    );
    trace.bye("at-cut");
    trace.hello(
        &server,
        "after-cut",
        &claims("tok", now + 600, cut + 1, true),
        true,
    );
    trace.bye("after-cut");
    trace.hello(
        &server,
        "expired",
        &claims("tok", now - 30, cut, true),
        true,
    );
    trace.hello(
        &server,
        "forged",
        &claims("tok", now + 600, unix_now_ms(), true),
        false,
    );
    trace.hello(
        &server,
        "from-the-future",
        &claims("tok", now + 700, (now + 120) * 1000, true),
        true,
    );
    let mut files = claims("tok", now + 600, unix_now_ms(), true);
    files.aud = Audience::Files;
    trace.hello(&server, "files-aud", &files, true);
    trace.hello(
        &server,
        "reader",
        &claims("tok", now + 600, unix_now_ms(), false),
        true,
    );
    trace.commit("reader", 1, false, vec![file_op(1, "nope")]);
    trace.tree("reader");
    trace.tree("live");
    revoke(&mut trace, &server, "tok", cut + 1);
    trace.tree("live");
    trace.wait(6);
    trace.tree("live");
    trace.save();
}

/// An edit put in place by `Request::Replace`: with the version of the file as it is, with the
/// version from before an API write, of a file deleted and made again, and by a read-only mount.
#[test]
fn replay_replace() {
    let server = Harness::start(&[]);
    let mut trace = Trace::new("replace");
    create_disk(&mut trace, &server, "ed", None);
    let now = unix_now();
    write_file(&mut trace, &server, "ed", "/f", "one", None);
    let first = read(&mut trace, &server, "ed", "/f");
    trace.hello(
        &server,
        "m1",
        &claims("ed", now + 600, unix_now_ms(), true),
        true,
    );
    trace.hello(
        &server,
        "ro",
        &claims("ed", now + 600, unix_now_ms(), false),
        true,
    );
    trace.commit("m1", 1, false, vec![file_op(1, "new")]);
    trace.replace("ro", 1, "new", "f", &first);
    trace.replace("m1", 2, "new", "f", &first);
    let second = read(&mut trace, &server, "ed", "/f");
    trace.commit("m1", 3, false, vec![file_op(1, "late")]);
    trace.bye("m1");
    write_file(&mut trace, &server, "ed", "/f", "api", None);
    trace.hello(
        &server,
        "m2",
        &claims("ed", now + 600, unix_now_ms(), true),
        true,
    );
    trace.replace("m2", 1, "late", "f", &second);
    trace.replace("m2", 2, "late", "gone", &second);
    trace.bye("m2");
    let third = read(&mut trace, &server, "ed", "/f");
    delete_file(&mut trace, &server, "ed", "/f");
    write_file(&mut trace, &server, "ed", "/f", "api", None);
    trace.hello(
        &server,
        "m3",
        &claims("ed", now + 600, unix_now_ms(), true),
        true,
    );
    trace.replace("m3", 1, "late", "f", &third);
    trace.bye("m3");
    read(&mut trace, &server, "ed", "/f");
    trace.save();
}

/// A replace while other mounts hold back lines they answered: it waits until each has sent them,
/// is refused by a line one had, and goes ahead once each says it has nothing left, a mount
/// that came meanwhile included.
#[test]
fn replay_replace_beside_writers() {
    let server = Harness::start(&[]);
    let mut trace = Trace::new("replace_beside_writers");
    create_disk(&mut trace, &server, "held", None);
    let now = unix_now();
    let writes = claims("held", now + 600, unix_now_ms(), true);
    write_file(&mut trace, &server, "held", "/f", "one", None);
    let first = read(&mut trace, &server, "held", "/f");
    let file = first["version"]
        .as_str()
        .unwrap()
        .split_once('-')
        .unwrap()
        .0;
    let file: u64 = file.parse().unwrap();
    trace.hello(&server, "editor", &writes, true);
    trace.pull("editor", None, true);
    trace.hello(&server, "writer", &writes, true);
    trace.commit("editor", 1, false, vec![file_op(1, "new")]);
    // The writer holds a line it answered: the version alone would let the replace through.
    trace.replace("editor", 2, "new", "f", &first);
    let flush = trace.pull("writer", None, false);
    trace.pull("editor", None, false);
    trace.commit("writer", 1, false, vec![write_op(file, 3, b"line")]);
    trace.pull("writer", flush, false);
    trace.replace("editor", 3, "new", "f", &first);
    trace.pull("writer", None, false);

    let second = read(&mut trace, &server, "held", "/f");
    trace.replace("editor", 4, "new", "f", &second);
    let flush = trace.pull("writer", None, false);
    trace.pull("writer", flush, false);
    trace.hello(&server, "late", &writes, true);
    trace.replace("editor", 5, "new", "f", &second);
    let flush = trace.pull("late", None, false);
    trace.pull("late", flush, false);
    trace.replace("editor", 6, "new", "f", &second);
    trace.pull("writer", None, false);
    trace.bye("writer");
    trace.bye("late");
    trace.bye("editor");
    read(&mut trace, &server, "held", "/f");
    trace.save();
}

/// Durability across a process crash: a durable commit, a non-durable one, SIGKILL, restart.
/// The recovered head is checked against the acknowledged prefix, and the clock after restart.
#[test]
fn replay_crash_and_restart() {
    let mut server = Harness::start(&["--upload-delay-ms", "60000"]);
    let mut trace = Trace::new("crash");
    create_disk(&mut trace, &server, "dur", None);
    let now = unix_now();
    trace.hello(
        &server,
        "m1",
        &claims("dur", now + 600, unix_now_ms(), true),
        true,
    );
    trace.commit(
        "m1",
        1,
        true,
        vec![file_op(1, "f"), write_op(2, 0, b"durable")],
    );
    let numbers = trace.commit("m1", 2, true, vec![Op::Numbers]);
    let numbers = numbers["inos"].as_array().unwrap();
    let (first, end) = (numbers[0].as_u64().unwrap(), numbers[1].as_u64().unwrap());
    trace.commit("m1", 3, false, vec![write_op(2, 7, b"+more")]);
    trace.commit("m1", 4, false, vec![numbered("picked", first + 1)]);
    server.kill();
    trace.conns.clear();
    trace.push(json!({ "op": "restart" }), Value::Null);
    server.restart();
    status(&mut trace, &server, "dur");
    read(&mut trace, &server, "dur", "/f");
    write_file(&mut trace, &server, "dur", "/g", "after", None);
    read(&mut trace, &server, "dur", "/f");
    // Its numbers are still its own, and the ones between them and the new run are nobody's.
    trace.hello(
        &server,
        "m1",
        &claims("dur", now + 600, unix_now_ms(), true),
        true,
    );
    trace.commit("m1", 5, false, vec![numbered("again", first + 2)]);
    trace.commit("m1", 6, false, vec![numbered("lost", end + 1)]);
    trace.commit("m1", 7, true, vec![file_op(1, "new")]);
    // Twice more, the second time from a disk that is in the store. One mount misses a run of the two.
    trace.hello(
        &server,
        "m2",
        &claims("dur", now + 600, unix_now_ms(), false),
        true,
    );
    server.kill();
    trace.conns.clear();
    trace.push(json!({ "op": "restart" }), Value::Null);
    server.restart_with(&["--upload-delay-ms", "50"]);
    status(&mut trace, &server, "dur");
    trace.hello(
        &server,
        "m1",
        &claims("dur", now + 600, unix_now_ms(), true),
        true,
    );
    server.wait_uploaded("dur");
    server.kill();
    trace.conns.clear();
    trace.push(json!({ "op": "restart" }), Value::Null);
    server.restart();
    status(&mut trace, &server, "dur");
    trace.hello(
        &server,
        "m1",
        &claims("dur", now + 600, unix_now_ms(), true),
        true,
    );
    trace.hello(
        &server,
        "m2",
        &claims("dur", now + 600, unix_now_ms(), false),
        true,
    );
    trace.commit("m1", 8, false, vec![file_op(1, "newer")]);
    trace.save();
}

/// A plain disk that excludes `agent/`: one create inside the mount point is refused, two in
/// one commit get through (FINDINGS F3); the bucket still never holds the excluded key.
#[test]
fn replay_plain_exclude() {
    let bucket = tempfile::tempdir().unwrap();
    let url = format!("file://{}", bucket.path().join("plain-test").display());
    let server = Harness::start(&FAST_PLAIN);
    let mut trace = Trace::new("plain_exclude");
    create_disk(
        &mut trace,
        &server,
        "base",
        Some(json!({ "plain": { "store": url, "exclude": ["agent/"] } })),
    );
    let now = unix_now();
    trace.hello(
        &server,
        "m1",
        &claims("base", now + 600, unix_now_ms(), true),
        true,
    );
    trace.commit("m1", 1, false, vec![dir_op(1, "agent")]);
    trace.commit("m1", 2, false, vec![file_op(2, "y")]);
    trace.commit("m1", 3, false, vec![file_op(1, "x"), file_op(2, "evil")]);
    trace.bye("m1");
    write_file(&mut trace, &server, "base", "/agent/z", "api", None);
    read(&mut trace, &server, "base", "/agent/evil");
    list(&mut trace, &server, "base", "/agent");
    std::thread::sleep(Duration::from_secs(5));
    let mut keys = Vec::new();
    walk(&bucket.path().join("plain-test"), "", &mut keys);
    keys.sort();
    trace.push(
        json!({ "op": "bucket_keys", "disk": "base" }),
        json!({ "keys": keys }),
    );
    trace.save();
}

fn walk(dir: &Path, prefix: &str, found: &mut Vec<String>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let name = entry.file_name().to_string_lossy().to_string();
        let key = format!("{prefix}{name}");
        if entry.path().is_dir() {
            walk(&entry.path(), &format!("{key}/"), found);
        } else {
            found.push(key);
        }
    }
}

/// FINDINGS F1, needs `strace`: a commit is made without `durable`, the server is killed, and
/// the restarted server (under strace) must fsync the log it replays before it answers a
/// resend of that commit with `durable` set.
#[test]
#[ignore]
fn evidence_resend_after_restart_fsync() {
    let mut server = Harness::start(&["--upload-delay-ms", "600000"]);
    server.json("PUT", "/v1/disks/ev", None);
    let token = server.token("ev", true);
    let mut client = server.connect(&token, "m1").unwrap();
    client.commit_as(
        1,
        vec![file_op(1, "f"), write_op(2, 0, b"never synced")],
        false,
    );
    server.kill();
    let log = server.data_dir.with_extension("strace");
    let mut traced = std::process::Command::new("strace")
        .args(["-f", "-e", "trace=openat,fsync,fdatasync,write", "-o"])
        .arg(&log)
        .arg(env!("CARGO_BIN_EXE_file-system"))
        .args([
            "serve",
            "--listen",
            &server.mounts_address(),
            "--admin",
            &server.admin_address(),
        ])
        .args(["--store", &server.store, "--data-dir"])
        .arg(&server.data_dir)
        .args(["--upload-delay-ms", "600000"])
        .env("FILE_SYSTEM_TOKEN_SECRET", TOKEN_SECRET)
        .env("FILE_SYSTEM_ADMIN_SECRET", ADMIN_SECRET)
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .spawn()
        .unwrap();
    let deadline = std::time::Instant::now() + Duration::from_secs(30);
    while ureq::get(&format!("http://{}/healthz", server.admin_address()))
        .call()
        .is_err()
    {
        assert!(
            std::time::Instant::now() < deadline,
            "traced server did not come up"
        );
        std::thread::sleep(Duration::from_millis(50));
    }
    let mut again = server.connect(&token, "m1").unwrap();
    assert_eq!(
        again.last_commit, 1,
        "the restarted server replayed the commit"
    );
    std::fs::write(log.with_extension("marker"), b"").unwrap();
    let seq = again.commit_as(
        1,
        vec![file_op(1, "f"), write_op(2, 0, b"never synced")],
        true,
    );
    std::thread::sleep(Duration::from_millis(300));
    let _ = traced.kill();
    let _ = traced.wait();
    let text = std::fs::read_to_string(&log).unwrap();
    let mut wal_fds = Vec::new();
    let mut syncs = Vec::new();
    for line in text.lines() {
        if line.contains("/wal/")
            && line.contains("openat(")
            && let Some(fd) = line
                .rsplit("= ")
                .next()
                .and_then(|fd| fd.trim().parse::<i32>().ok())
        {
            wal_fds.push(fd);
        }
        for call in ["fsync(", "fdatasync("] {
            if let Some(rest) = line.split(call).nth(1) {
                let fd = rest.split(')').next().and_then(|fd| fd.parse::<i32>().ok());
                if fd.is_some_and(|fd| wal_fds.contains(&fd)) {
                    syncs.push(line.to_string());
                }
            }
        }
    }
    println!("resend answered durable at seq {seq}");
    println!("wal file descriptors opened by the restarted server: {wal_fds:?}");
    println!("fsync/fdatasync calls on them: {}", syncs.len());
    for line in &syncs {
        println!("  {line}");
    }
    let wal_lines = text.lines().filter(|line| line.contains("/wal/"));
    for line in wal_lines {
        println!("  wal: {line}");
    }
    let every_sync = text
        .lines()
        .filter(|line| line.contains("fsync(") || line.contains("fdatasync("));
    println!(
        "every fsync/fdatasync the restarted server made: {}",
        every_sync.clone().count()
    );
    for line in every_sync {
        println!("  {line}");
    }
    assert!(!syncs.is_empty(), "the replayed log was never synced");
}

/// Disk labels and `POST /v1/disks/{id}/exclude`: labels kept, replaced and listed, bad ones
/// refused; exclude entries added and removed in one change, then enforced on API writes and
/// mount commits.
#[test]
fn replay_labels_and_exclude_changes() {
    let bucket = tempfile::tempdir().unwrap();
    let url = format!("file://{}", bucket.path().join("p").display());
    let server = Harness::start(&FAST_PLAIN);
    let mut trace = Trace::new("labels_exclude");
    create_disk(
        &mut trace,
        &server,
        "managed",
        Some(json!({ "label": "agent/one/" })),
    );
    create_disk(
        &mut trace,
        &server,
        "managed",
        Some(json!({ "label": "renamed" })),
    );
    create_disk(
        &mut trace,
        &server,
        "managed",
        Some(json!({ "label": "bad\u{1}" })),
    );
    create_disk(
        &mut trace,
        &server,
        "ex",
        Some(json!({ "plain": { "store": url }, "label": "agent/two/" })),
    );
    list_disks(&mut trace, &server);
    status(&mut trace, &server, "managed");
    change_exclude(&mut trace, &server, "ex", &["chat/a/", "chat/b/"], &[]);
    change_exclude(&mut trace, &server, "ex", &["deep/x/y/"], &["chat/a/"]);
    change_exclude(&mut trace, &server, "ex", &["../"], &[]);
    change_exclude(&mut trace, &server, "managed", &["a/"], &[]);
    write_file(&mut trace, &server, "ex", "/chat/b/x", "no", None);
    write_file(&mut trace, &server, "ex", "/deep/x/y/z", "no", None);
    write_file(&mut trace, &server, "ex", "/chat/a/x", "yes", None);
    write_file(&mut trace, &server, "ex", "/deep/x/other", "yes", None);
    change_exclude(&mut trace, &server, "ex", &["far/off/"], &[]);
    write_file(&mut trace, &server, "ex", "/other/off", "a file", None);
    write_file(&mut trace, &server, "ex", "/fine/on", "a file", None);
    rename(&mut trace, &server, "ex", "/other", "/far");
    rename(&mut trace, &server, "ex", "/fine", "/far");
    list(&mut trace, &server, "ex", "/");
    let now = unix_now();
    trace.hello(
        &server,
        "m1",
        &claims("ex", now + 600, unix_now_ms(), true),
        true,
    );
    trace.commit("m1", 1, false, vec![dir_op(1, "top")]);
    trace.commit("m1", 2, false, vec![file_op(1, "chat")]);
    list(&mut trace, &server, "ex", "/chat");
    trace.bye("m1");
    change_exclude(&mut trace, &server, "ex", &[], &["chat/b/", "deep/x/y/"]);
    write_file(&mut trace, &server, "ex", "/chat/b/x", "now yes", None);
    trace.save();
}

// Imports and plain disks over the test S3. The model holds the bucket too, so every change another
// tool makes to it is a step.

const IMPORTED: &str = "imp";
/// One listing, at the create.
const ONE_LISTING: [&str; 5] = [
    "--allow-private-endpoints",
    "--plain-quiet-secs",
    "0",
    "--plain-relist-secs",
    "3600",
];

/// A disk that imports `s3://bucket/own` of the test S3.
struct Imported {
    s3: FakeS3,
    server: Harness,
    trace: Trace,
}

impl Imported {
    fn new(scenario: &str, fault: &str) -> Imported {
        Imported {
            s3: FakeS3::start(),
            server: Harness::start_with_env(&ONE_LISTING, &[("FILE_SYSTEM_FAULT", fault)]),
            trace: Trace::new(scenario),
        }
    }

    /// Another tool puts `body` at `key`, or removes it with None.
    fn bucket(&mut self, key: &str, body: Option<&str>) {
        let step = json!({ "op": "bucket_set", "disk": IMPORTED, "key": key, "body": body });
        self.s3.set(&format!("own/{key}"), body.map(str::as_bytes));
        self.trace.push(step, Value::Null);
    }

    /// Everything the bucket holds.
    fn bucket_objects(&mut self) {
        let objects: Vec<_> = self.s3.objects().into_iter().collect();
        let objects = objects.iter().map(|(key, body)| {
            json!([
                key.strip_prefix("own/").unwrap(),
                String::from_utf8_lossy(body)
            ])
        });
        let answer = json!({ "objects": objects.collect::<Vec<_>>() });
        self.trace
            .push(json!({ "op": "bucket_objects", "disk": IMPORTED }), answer);
    }

    fn call(&mut self, step: Value, method: &str, path: &str, body: Option<Value>) -> Value {
        let mut step = step;
        step["disk"] = json!(IMPORTED);
        let body = body.map(|body| body.to_string().into_bytes());
        let url = format!("/v1/disks/{IMPORTED}{path}");

        self.trace
            .api(&self.server, step, method, &url, body.as_deref())
    }

    /// The create, with `.private/` left out. `how` is what became of the listing.
    fn create(&mut self, how: &str) {
        let exclude = [".private/"];
        let step =
            json!({ "op": "import_create", "disk": IMPORTED, "how": how, "exclude": exclude });
        let mut import = source(&self.s3, "own");
        import["exclude"] = json!(exclude);
        let body = json!({ "import": import });
        if how != "stops" {
            self.call(step, "PUT", "", Some(body));
            return;
        }
        let server = &self.server;
        let asked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            server.json("PUT", &format!("/v1/disks/{IMPORTED}"), Some(body))
        }));
        assert!(asked.is_err(), "the server did not stop: {asked:?}");
        self.trace.push(step, Value::Null);
    }

    /// One round of the copier, which new credentials start: over once the status fits `over`.
    fn copy(&mut self, over: impl Fn(&Value) -> bool) {
        let mut keys = source(&self.s3, "own");
        let named = keys["credentials"].take();
        for name in ["access_key_id", "secret_access_key"] {
            keys[name] = named[name].clone();
        }
        keys.as_object_mut().unwrap().remove("credentials");
        let path = format!("/v1/disks/{IMPORTED}/credentials");
        assert_eq!(self.server.json("PUT", &path, Some(keys)).0, 204);
        let path = format!("/v1/disks/{IMPORTED}");
        let deadline = Instant::now() + Duration::from_secs(20);
        while !over(&self.server.json("GET", &path, None).1["import"]) && Instant::now() < deadline
        {
            std::thread::sleep(Duration::from_millis(50));
        }
        self.trace.push(
            json!({ "op": "import_copy", "disk": IMPORTED }),
            Value::Null,
        );
        self.status();
    }

    /// The server is killed and comes back on the same data dir, without a fault.
    fn restart(&mut self) {
        self.server.kill();
        self.trace.push(json!({ "op": "restart" }), Value::Null);
        self.server.restart_with_env(&[]);
    }

    fn status(&mut self) {
        self.call(json!({ "op": "import_status" }), "GET", "", None);
    }

    /// Every path of the disk, folders with a `/` at the end.
    fn tree(&mut self) {
        let mut dirs = vec![String::new()];
        let (mut paths, mut status) = (Vec::new(), 200);
        while let Some(dir) = dirs.pop() {
            let url = format!("/v1/disks/{IMPORTED}/files?path=/{dir}");
            let (code, listing) = self.server.json("GET", &url, None);
            status = status.max(code);
            for file in listing["files"].as_array().into_iter().flatten() {
                let path = format!("{dir}{}", file["name"].as_str().unwrap());
                if file["kind"] == "dir" {
                    dirs.push(format!("{path}/"));
                    paths.push(format!("{path}/"));
                } else {
                    paths.push(path);
                }
            }
        }
        self.trace.push(
            json!({ "op": "import_tree", "disk": IMPORTED }),
            json!({ "status": status, "paths": paths }),
        );
    }

    fn read(&mut self, paths: &[&str]) {
        for path in paths {
            let step = json!({ "op": "import_read", "path": path });
            self.call(step, "GET", &format!("/file?path=/{path}"), None);
        }
    }

    /// Writes a file over whole, with as many bytes as it had.
    fn write(&mut self, path: &str, body: &str) {
        let step = json!({ "op": "import_write", "disk": IMPORTED, "path": path, "offset": 0,
            "body": body });
        let url = format!("/v1/disks/{IMPORTED}/file?path=/{path}");
        self.trace
            .api(&self.server, step, "PUT", &url, Some(body.as_bytes()));
    }

    /// A mount writes a part of a file in the root.
    fn patch(&mut self, path: &str, offset: u64, body: &str) {
        let token = self.server.token(IMPORTED, true);
        let mut mount = self.server.connect(&token, "patcher").unwrap();
        let nodes = mount.tree();
        let mut entries = nodes
            .iter()
            .filter_map(|node| node.entries.as_ref())
            .flatten();
        let (_, ino) = entries.find(|(name, _)| name == path.as_bytes()).unwrap();
        mount.commit(vec![write_op(*ino, offset, body.as_bytes())], true);
        mount.bye();
        let step = json!({ "op": "import_write", "disk": IMPORTED, "path": path,
            "offset": offset, "body": body });
        self.trace.push(step, json!({ "status": 200 }));
    }

    fn delete(&mut self, path: &str) {
        let step = json!({ "op": "import_delete", "path": path });
        self.call(step, "DELETE", &format!("/file?path=/{path}"), None);
    }

    fn verify(&mut self) {
        self.call(
            json!({ "op": "import_verify" }),
            "POST",
            "/import/verify",
            None,
        );
    }

    fn delete_source(&mut self) {
        let step = json!({ "op": "import_delete_source" });
        self.call(step, "POST", "/import/delete-source", None);
    }

    /// The store's copy of `key`, which holds `was`, turns into `body`.
    fn damage(&mut self, key: &str, was: &str, body: &str) {
        let store = self.server.store.strip_prefix("file://").unwrap();
        let copies = Path::new(store).join(format!("disks/{IMPORTED}/import/obj"));
        let mut copies = std::fs::read_dir(copies).unwrap().flatten();
        let copy = copies.find(|copy| std::fs::read(copy.path()).unwrap() == was.as_bytes());
        std::fs::write(copy.unwrap().path(), body).unwrap();
        let step = json!({ "op": "import_damage", "disk": IMPORTED, "key": key, "body": body });
        self.trace.push(step, Value::Null);
    }
}

/// `s3://bucket/<prefix>` of the test S3, as a create names it.
fn source(s3: &FakeS3, prefix: &str) -> Value {
    json!({
        "store": format!("s3://bucket/{prefix}"),
        "region": "us-east-1",
        "endpoint": format!("http://{}", s3.address),
        "credentials": { "access_key_id": "test", "secret_access_key": "test" },
    })
}

/// An import from the first create to the delete of its source, with the bucket changed, emptied and
/// added to at every stage, writes and deletes on the disk, and a server that is killed in the middle.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn replay_import() {
    let mut imp = Imported::new("import", "hold-import");
    let first = [
        ("", ""),
        (".private/secret", "not for this disk"),
        ("after", "changed after the import"),
        ("dir/deep", "deep"),
        ("dir/empty/", ""),
        ("early", "changed before its copy"),
        ("gone", "removed before its copy"),
        ("just", "written over once copied"),
        ("kept", "kept"),
        ("late", "changed after its copy"),
        ("lost", "removed after its copy"),
        ("part", "written over in part"),
        ("whole", "written over whole"),
        ("zero", ""),
        ("zero-early", ""),
    ];
    for (key, body) in first {
        imp.bucket(key, Some(body));
    }

    imp.create("goes");
    imp.status();
    imp.tree();
    imp.read(&["kept", "dir/deep", "zero", "just", ".private/secret"]);

    // Before any copy.
    for key in ["early", "part", "whole", "zero-early"] {
        imp.bucket(key, Some("another tool's, too early"));
    }
    imp.bucket("gone", None);
    imp.bucket("new", Some("added after the listing"));
    imp.read(&["early", "gone", "part", "whole", "zero-early", "new"]);
    imp.write("whole", "WRITTEN OVER WHOLE");
    imp.patch("part", 0, "WRITTEN");
    imp.read(&["whole", "part"]);
    imp.verify();
    imp.delete_source();
    imp.copy(|import| import["error_count"] == 3 && import["left_out_count"] == 2);

    // Some files are copied, some never will be.
    imp.bucket("late", Some("another tool's, too late"));
    imp.bucket("lost", None);
    imp.read(&["late", "lost", "early", "gone", "part", "whole"]);
    imp.delete("gone");
    imp.read(&["gone"]);
    imp.verify();
    imp.copy(|import| import["left_out_count"] == 3);
    imp.patch("part", 7, " OVER IN PART");
    imp.read(&["part"]);
    imp.copy(|import| import["left_out_count"] == 4);
    imp.delete_source();
    imp.restart();
    imp.read(&["kept", "early", "part"]);
    imp.bucket("early", Some("changed before its copy"));
    imp.copy(|import| import["state"] == "complete");

    // Complete: nothing the bucket does reaches the disk any more.
    imp.tree();
    imp.bucket("after", Some("another tool's, after the import"));
    let files = [
        "after",
        "dir/deep",
        "early",
        "gone",
        "just",
        "kept",
        "late",
        "lost",
        "new",
        "part",
        "whole",
        "zero",
        "zero-early",
    ];
    imp.read(&files);
    imp.verify();
    imp.delete_source();
    imp.bucket_objects();
    imp.bucket("after", Some("changed after the import"));
    imp.bucket("late", Some("changed after its copy"));
    imp.bucket("lost", Some("removed after its copy"));
    imp.damage("kept", "kept", "KEPT");
    imp.verify();
    imp.delete_source();
    imp.bucket_objects();
    imp.damage("kept", "KEPT", "kept");
    imp.verify();
    imp.write("just", "WRITTEN OVER ONCE COPIED");
    imp.delete_source();
    imp.bucket_objects();
    imp.status();
    imp.delete_source();
    imp.bucket("kept", Some("put there after the delete"));
    imp.verify();
    imp.delete_source();
    imp.bucket_objects();
    imp.restart();
    imp.tree();
    imp.read(&files);
    imp.trace.save();
}

/// A listing that fails, then a server that dies while it takes one in: nobody sees nothing or the half,
/// and the create asked again takes in the bucket as it is then.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn replay_import_cut_off() {
    let mut imp = Imported::new("import_cut_off", "crash-in-listing");
    let first = [
        ("", ""),
        (".private/secret", "not for this disk"),
        ("dir/removed", "removed while the server is away"),
        ("same", "same"),
    ];
    for (key, body) in first {
        imp.bucket(key, Some(body));
    }
    imp.s3.deny(Denies {
        listings: true,
        ..Denies::default()
    });
    imp.create("fails");
    imp.status();
    imp.tree();
    imp.read(&["same"]);
    imp.bucket("late", Some("added after the first try"));
    imp.s3.deny(Denies::default());
    imp.create("stops");
    imp.restart();
    imp.status();
    imp.tree();
    imp.read(&["same"]);
    imp.bucket("dir/removed", None);
    imp.bucket("added", Some("added while the server is away"));
    imp.create("goes");
    imp.copy(|import| import["state"] == "complete");
    imp.tree();
    imp.read(&["same", "added", "late", "dir/removed", ".private/secret"]);
    imp.trace.save();
}

/// Deletes, undeletes and purges of one disk with their fences: in order, late, twice, without a fence, cut
/// off half way, and across a restart, with an upload, a read and a mount after each. Then a disk made
/// again under the same id, and purges that name the disk they saw: this one, the one before it at the same
/// seq, this one before its latest write, and this one in the trash. Then deletes that say when their
/// caller looked, before and after the disk was made again.
#[test]
#[cfg_attr(not(feature = "faults"), ignore = "needs --features faults")]
fn replay_fence() {
    let mut fenced = Fenced {
        server: Harness::start(&[]),
        trace: Trace::new("fence"),
    };
    fenced.create();
    fenced.write("a");
    let first = fenced.stamp();
    fenced.looks(&[first]);
    fenced.ask("delete", Some(1), None);
    fenced.ask("delete", Some(1), None);
    fenced.ask("delete", None, None);
    fenced.looks(&[first]);
    let second = fenced.stamp();
    fenced.ask("undelete", Some(2), Some(second));
    let third = fenced.stamp();
    fenced.write("b");
    fenced.looks(&[first, second, third]);
    for act in ["delete", "purge", "undelete"] {
        fenced.ask(act, Some(1), None);
    }
    fenced.looks(&[second, third]);
    fenced.restart();
    fenced.ask("delete", Some(1), None);
    fenced.ask("undelete", Some(2), Some(second));
    fenced.ask("undelete", None, None);
    fenced.looks(&[third]);
    // Up to a token's own millisecond, on a disk that is live.
    let fourth = fenced.stamp();
    fenced.ask("undelete", Some(3), Some(fourth));
    fenced.looks(&[fourth, fourth + 1]);
    fenced.half("delete", 4, None, "crash-before-trash");
    fenced.looks(&[fourth + 1]);
    fenced.ask("delete", Some(4), None);
    let fifth = fenced.stamp();
    fenced.half("undelete", 5, Some(fifth), "crash-before-undelete");
    fenced.looks(&[fifth]);
    fenced.ask("undelete", Some(5), Some(fifth));
    let sixth = fenced.stamp();
    fenced.looks(&[fifth, sixth]);
    fenced.ask("delete", None, None);
    fenced.ask("undelete", None, None);
    fenced.ask("delete", Some(6), None);
    fenced.half("purge", 7, None, "crash-mid-purge");
    fenced.ask("undelete", Some(8), None);
    fenced.ask("purge", Some(7), None);
    fenced.ask("undelete", Some(8), None);
    let seventh = fenced.stamp();
    fenced.create();
    fenced.looks(&[sixth, seventh]);
    let empty = fenced.sees();
    fenced.write("c");
    let old = fenced.sees();
    fenced.purge(Some(1), &empty);
    fenced.purge(Some(1), &old);
    fenced.looks(&[seventh]);
    fenced.create();
    fenced.write("c");
    fenced.purge(None, &old);
    let now = fenced.sees();
    fenced.write("a");
    fenced.purge(Some(2), &now);
    fenced.ask("delete", Some(1), None);
    fenced.purge(None, &now);
    fenced.ask("undelete", Some(1), None);
    fenced.looks(&[]);
    // A user deleted it since: a purge that names what it saw leaves it there, and its fence.
    let seen = fenced.sees();
    fenced.ask("delete", Some(2), None);
    fenced.purge(None, &seen);
    fenced.purge(Some(4), &seen);
    fenced.purge(None, &old);
    fenced.purge(Some(1), &seen);
    fenced.ask("undelete", Some(3), None);
    fenced.looks(&[]);
    let last = fenced.sees();
    fenced.half_purge(&last);
    fenced.purge(None, &old);
    fenced.create();
    fenced.write("b");
    fenced.purge(None, &last);
    fenced.looks(&[]);
    // On its way while the workspace is restored, purged with its fence and made again.
    let looked = fenced.stamp();
    fenced.late("delete", Some(1), looked);
    fenced.ask("undelete", Some(2), None);
    fenced.late("delete", Some(1), looked);
    fenced.ask("purge", Some(3), None);
    fenced.late("delete", Some(1), looked);
    fenced.create();
    fenced.write("c");
    let made = fenced.server.json("GET", "/v1/disks/f", None).1["tokens_from"].clone();
    let made = made.as_u64().unwrap() - 1;
    let eighth = fenced.stamp();
    fenced.late("delete", Some(1), looked);
    fenced.late("purge", Some(1), looked);
    fenced.late("purge", None, made);
    fenced.looks(&[eighth]);
    fenced.ask("delete", Some(0), None);
    fenced.late("delete", Some(1), made);
    fenced.ask("undelete", Some(0), None);
    fenced.late("delete", None, made + 1);
    fenced.looks(&[]);
    fenced.late("purge", None, made + 1);
    fenced.trace.save();
}

/// One disk whose deletes and undeletes are recorded with the answers.
struct Fenced {
    server: Harness,
    trace: Trace,
}

impl Fenced {
    /// `act` with a fence, or as an operator does by hand.
    fn ask(&mut self, act: &str, fence: Option<u64>, before: Option<u64>) {
        let (method, path) = fenced_call(act, fence, before);
        let step = json!({ "op": "fence_ask", "act": act, "fence": fence, "before": before, "now": unix_now_ms() });
        self.trace.api(&self.server, step, method, &path, None);
    }

    fn create(&mut self) {
        let step = json!({ "op": "fence_create", "now": unix_now_ms() });
        self.trace
            .api(&self.server, step, "PUT", "/v1/disks/f", None);
    }

    /// `act` whose caller looked at `looked`.
    fn late(&mut self, act: &str, fence: Option<u64>, looked: u64) {
        let (method, path) = fenced_call(act, fence, None);
        let path = format!("{path}&made_before={looked}");
        let step = json!({ "op": "fence_ask", "act": act, "fence": fence, "made_before": looked, "now": unix_now_ms() });
        self.trace.api(&self.server, step, method, &path, None);
    }

    /// A purge on the condition that the disk is as `seen`.
    fn purge(&mut self, fence: Option<u64>, seen: &(u64, String)) {
        let (path, step) = seen_purge("fence_ask", fence, seen);
        self.trace.api(&self.server, step, "DELETE", &path, None);
    }

    /// `purge` that the server ends in the middle of. It starts again.
    fn half_purge(&mut self, seen: &(u64, String)) {
        self.server.wait_uploaded("f");
        let (path, step) = seen_purge("fence_half", None, seen);
        self.cut_off("DELETE", &path, "crash-mid-purge");
        self.trace.push(step, Value::Null);
    }

    /// The seq and the identity that the disk shows.
    fn sees(&self) -> (u64, String) {
        let status = self.server.json("GET", "/v1/disks/f", None).1;

        (
            status["head_seq"].as_u64().unwrap(),
            status["identity"].as_str().unwrap().to_string(),
        )
    }

    /// The same as `ask`, but the hook `point` ends the server on the way. It starts again.
    fn half(&mut self, act: &str, fence: u64, before: Option<u64>, point: &str) {
        if act == "delete" {
            self.server.wait_uploaded("f");
        }
        let (method, path) = fenced_call(act, Some(fence), before);
        let now = self.cut_off(method, &path, point);
        let step =
            json!({ "op": "fence_half", "act": act, "fence": fence, "before": before, "now": now });
        self.trace.push(step, Value::Null);
    }

    /// Sends a request that the hook `point` ends the server on, and starts it again. Returns when it was
    /// sent.
    fn cut_off(&mut self, method: &str, path: &str, point: &str) -> u64 {
        self.server
            .restart_with_env(&[("FILE_SYSTEM_FAULT", point)]);
        let now = unix_now_ms();
        self.server.ask_and_hang_up(method, path, &Value::Null);
        let started = Instant::now();
        while !self.server.exited() {
            assert!(started.elapsed() < Duration::from_secs(10), "{point}");
            std::thread::sleep(Duration::from_millis(20));
        }
        self.server.restart_with_env(&[]);

        now
    }

    /// Reads every file there may be, and mounts with a token of each of `stamps`.
    fn looks(&mut self, stamps: &[u64]) {
        for name in ["a", "b", "c"] {
            let step = json!({ "op": "fence_read", "name": name });
            let path = format!("/v1/disks/f/file?path=/{name}");
            self.trace.api(&self.server, step, "GET", &path, None);
        }
        for stamp in stamps {
            let claims = claims("f", unix_now() + 600, *stamp, false);
            let token = mint_token(TOKEN_SECRET.as_bytes(), &claims);
            let entered = self.server.connect(&token, "m").map(|client| client.bye());
            let step = json!({ "op": "fence_open", "iat_ms": stamp });
            self.trace.push(step, json!({ "in": entered.is_ok() }));
        }
    }

    fn restart(&mut self) {
        self.server.wait_uploaded("f");
        self.server.kill();
        std::fs::remove_dir_all(&self.server.data_dir).unwrap();
        self.server.restart();
        self.trace
            .push(json!({ "op": "fence_restart" }), Value::Null);
    }

    /// A time of its own: nothing else was stamped in this millisecond.
    fn stamp(&self) -> u64 {
        std::thread::sleep(Duration::from_millis(3));
        let stamp = unix_now_ms();
        std::thread::sleep(Duration::from_millis(3));

        stamp
    }

    fn write(&mut self, name: &str) {
        let step = json!({ "op": "fence_write", "name": name });
        let path = format!("/v1/disks/f/file?path=/{name}");
        self.trace
            .api(&self.server, step, "PUT", &path, Some(name.as_bytes()));
    }
}

/// The path of a purge that names the disk as it was `seen`, and its step `op`.
fn seen_purge(op: &str, fence: Option<u64>, (seq, identity): &(u64, String)) -> (String, Value) {
    let (_, path) = fenced_call("purge", fence, None);
    let step = json!({
        "op": op, "act": "purge", "fence": fence, "before": null, "now": unix_now_ms(),
        "if_seq": seq, "if_identity": identity,
    });

    (format!("{path}&if_seq={seq}&if_identity={identity}"), step)
}

/// Method and path of a delete, a purge or an undelete.
fn fenced_call(act: &str, fence: Option<u64>, before: Option<u64>) -> (&'static str, String) {
    let mut query = String::new();
    for (name, value) in [("fence", fence), ("before", before)] {
        if let Some(value) = value {
            query.push_str(&format!("{name}={value}&"));
        }
    }
    match act {
        "undelete" => ("POST", format!("/v1/disks/f/undelete?{query}")),
        "purge" => ("DELETE", format!("/v1/disks/f?{query}purge=1")),
        _ => ("DELETE", format!("/v1/disks/f?{query}")),
    }
}

/// A live disk switched between the two rules for durable commits, and after each step a server that has
/// nothing but the store: it has exactly what the rule in force put there, as uploads wait otherwise.
#[test]
fn replay_switch() {
    let mut server = Harness::start(&["--upload-delay-ms", "600000"]);
    let mut trace = Trace::new("switch");
    let head = |server: &Harness| server.json("GET", "/v1/disks/s", None).1["head_seq"].clone();
    assert_eq!(server.json("PUT", "/v1/disks/s", None).0, 201);
    let mut written = 0;
    let mut write = |trace: &mut Trace, server: &Harness| {
        written += 1;
        let path = format!("/v1/disks/s/file?path=/{written}");
        assert_eq!(server.http("PUT", &path, Some(b"x"), &[]).0, 200);
        trace.push(
            json!({ "op": "switch_write" }),
            json!({ "head": head(server) }),
        );
    };
    let switch = |trace: &mut Trace, server: &Harness, ack: &str| {
        let step = json!({ "op": "switch_ack", "ack": ack });
        let body = json!({ "ack": ack }).to_string();
        trace.api(server, step, "PATCH", "/v1/disks/s", Some(body.as_bytes()));
    };
    let lose = |trace: &mut Trace, server: &mut Harness| {
        server.kill();
        std::fs::remove_dir_all(&server.data_dir).unwrap();
        server.restart();
        trace.push(
            json!({ "op": "switch_lose" }),
            json!({ "head": head(server) }),
        );
    };
    write(&mut trace, &server);
    write(&mut trace, &server);
    switch(&mut trace, &server, "store");
    lose(&mut trace, &mut server);
    write(&mut trace, &server);
    lose(&mut trace, &mut server);
    write(&mut trace, &server);
    switch(&mut trace, &server, "local");
    write(&mut trace, &server);
    lose(&mut trace, &mut server);
    write(&mut trace, &server);
    write(&mut trace, &server);
    switch(&mut trace, &server, "store");
    switch(&mut trace, &server, "store");
    lose(&mut trace, &mut server);
    trace.save();
}

/// What a plain disk does at one key, for every pairing of what is there, what the disk knows of it,
/// what the bucket says of a key that is not there and whether the listing that has to tell comes
/// through. Then what an empty object is taken for.
#[test]
fn replay_not_there() {
    const THEIRS: &str = "another tool's";
    let mut trace = Trace::new("not_there");
    let server = Harness::start(&ONE_LISTING);
    let endpoints = [(false, false), (false, true), (true, false), (true, true)]
        .map(|(missing, lookups)| (missing, lookups, FakeS3::start()));
    let mut asked = Vec::new();
    for (missing, lookups, s3) in &endpoints {
        for (act, known) in [("put", None), ("put", Some("old")), ("delete", Some("old"))] {
            for (there, forbidden, folder) in [
                (None, false, false),
                (None, false, true),
                (Some("old"), false, false),
                (Some("old"), true, false),
                (Some(THEIRS), false, false),
                (Some(THEIRS), true, false),
            ] {
                let disk = format!("d{}", asked.len());
                let key = format!("{disk}/x");
                s3.set(&key, known.map(str::as_bytes));
                let made = json!({ "plain": source(s3, &disk) });
                let made = server.json("PUT", &format!("/v1/disks/{disk}"), Some(made));
                assert_eq!(made.0, 201, "{}", made.1);
                s3.set(&key, there.map(str::as_bytes));
                if folder {
                    s3.set(&format!("{key}/"), Some(b""));
                }
                if forbidden {
                    s3.seal(&key, there.unwrap().as_bytes());
                }
                let step = json!({ "op": "at_a_key", "act": act, "known": known, "there": there,
                    "forbidden": forbidden, "folder": folder, "missing_denied": missing,
                    "lookup_fails": lookups });
                asked.push((s3, disk, act, step));
            }
        }
    }
    // From here on a listing of the whole disk fails, so what the first try left stays as it is.
    for (missing, lookups, s3) in &endpoints {
        s3.deny(Denies {
            missing: *missing,
            lookups: *lookups,
            listings: true,
        });
    }
    for (_, disk, act, _) in &asked {
        let path = format!("/v1/disks/{disk}/file?path=/x");
        let answered = match *act {
            "put" => server.http("PUT", &path, Some(b"mine"), &[]).0,
            _ => server.http("DELETE", &path, None, &[]).0,
        };
        assert_eq!(answered, 200);
    }
    for (s3, disk, _, step) in asked {
        let mut done = false;
        let deadline = Instant::now() + Duration::from_secs(30);
        while Instant::now() < deadline {
            let status = server.json("GET", &format!("/v1/disks/{disk}"), None).1;
            done = status["plain"]["pending"] == 0;
            if done || status["plain"]["credentials"] == "rejected" {
                break;
            }
            std::thread::sleep(Duration::from_millis(50));
        }
        let object = s3.object(&format!("{disk}/x"));
        let object = object.map(|body| String::from_utf8_lossy(&body).to_string());
        trace.push(step, json!({ "done": done, "object": object }));
    }

    for (missing, _, s3) in &endpoints[1..3] {
        s3.deny(Denies {
            missing: *missing,
            ..Denies::default()
        });
        for (file, folder) in [(true, false), (false, true), (true, true)] {
            for forbidden in [false, true] {
                let disk = format!("e{missing}-{file}-{folder}-{forbidden}");
                let key = format!("{disk}/x");
                if file {
                    s3.set(&key, Some(b""));
                }
                if folder {
                    s3.set(&format!("{key}/"), Some(b""));
                }
                if forbidden && file {
                    s3.seal(&key, b"");
                }
                let made = json!({ "plain": source(s3, &disk) });
                let made = server
                    .json("PUT", &format!("/v1/disks/{disk}"), Some(made))
                    .0;
                let status = server.json("GET", &format!("/v1/disks/{disk}"), None).1;
                let tree = server
                    .json("GET", &format!("/v1/disks/{disk}/files?path=/"), None)
                    .1;
                trace.push(
                    json!({ "op": "empty_object", "file": file, "folder": folder,
                        "forbidden": forbidden && file, "missing_denied": missing }),
                    json!({ "status": made, "kind": tree["files"][0]["kind"],
                        "left_out": status["plain"]["not_imported_count"] }),
                );
            }
        }
    }
    trace.save();
}
