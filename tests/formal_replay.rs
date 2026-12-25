//! Records the real server for the Lean replay in `formal/`. Each test drives `byeol serve`
//! through its admin API and its wire protocol and writes what it asked and what came back to
//! `formal/replay/traces/<scenario>.jsonl`, one step per line. `formal/scripts/replay.sh` then
//! runs the Lean model over the same steps and compares.

mod common;

use byeol::proto::{
    Audience, Claims, Greeting, Kind, Op, Request, Response, mint_token, read_frame, unix_now,
    write_frame,
};
use common::{ADMIN_SECRET, Harness, TOKEN_SECRET};
use serde_json::{Value, json};
use std::collections::HashMap;
use std::io::Read;
use std::net::TcpStream;
use std::path::{Path, PathBuf};
use std::time::Duration;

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
        let version = response.header("x-byeol-version").map(str::to_string);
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
                mode: byeol::proto::WriteMode::Auto,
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
            "op": "hello", "conn": conn, "disk": claims.disk, "now": unix_now(), "signed": signed, "run": run,
            "claims": { "aud": format!("{:?}", claims.aud), "exp": claims.exp, "iat": claims.iat, "write": claims.write },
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
            json!({ "op": "tree", "conn": conn, "now": unix_now() }),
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

fn claims(disk: &str, exp: u64, iat: u64, write: bool) -> Claims {
    Claims {
        aud: Audience::Mount,
        disk: disk.to_string(),
        exp: exp,
        iat: iat,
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
    let step = json!({ "op": "rename", "disk": disk, "from": from, "to": to });
    let body = json!({ "from": from, "to": to }).to_string();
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
    let step = json!({ "op": "revoke", "disk": disk, "before": before, "now": unix_now() });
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
    trace.hello(&server, "m1", &claims("aba", now + 600, now, true), true);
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
    trace.hello(&server, "m2", &claims("aba", now + 600, now, true), true);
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
    // A disk takes tokens from up to a minute before it was made.
    let cut = now - 40;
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
        &claims("tok", now - 30, now - 60, true),
        true,
    );
    trace.hello(
        &server,
        "forged",
        &claims("tok", now + 600, now, true),
        false,
    );
    trace.hello(
        &server,
        "from-the-future",
        &claims("tok", now + 700, now + 120, true),
        true,
    );
    let mut files = claims("tok", now + 600, now, true);
    files.aud = Audience::Files;
    trace.hello(&server, "files-aud", &files, true);
    trace.hello(
        &server,
        "reader",
        &claims("tok", now + 600, now, false),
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
    trace.hello(&server, "m1", &claims("ed", now + 600, now, true), true);
    trace.hello(&server, "ro", &claims("ed", now + 600, now, false), true);
    trace.commit("m1", 1, false, vec![file_op(1, "new")]);
    trace.replace("ro", 1, "new", "f", &first);
    trace.replace("m1", 2, "new", "f", &first);
    let second = read(&mut trace, &server, "ed", "/f");
    trace.commit("m1", 3, false, vec![file_op(1, "late")]);
    trace.bye("m1");
    write_file(&mut trace, &server, "ed", "/f", "api", None);
    trace.hello(&server, "m2", &claims("ed", now + 600, now, true), true);
    trace.replace("m2", 1, "late", "f", &second);
    trace.replace("m2", 2, "late", "gone", &second);
    trace.bye("m2");
    let third = read(&mut trace, &server, "ed", "/f");
    delete_file(&mut trace, &server, "ed", "/f");
    write_file(&mut trace, &server, "ed", "/f", "api", None);
    trace.hello(&server, "m3", &claims("ed", now + 600, now, true), true);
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
    let writes = claims("held", now + 600, now, true);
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
    trace.hello(&server, "m1", &claims("dur", now + 600, now, true), true);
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
    trace.hello(&server, "m1", &claims("dur", now + 600, now, true), true);
    trace.commit("m1", 5, false, vec![numbered("again", first + 2)]);
    trace.commit("m1", 6, false, vec![numbered("lost", end + 1)]);
    trace.commit("m1", 7, true, vec![file_op(1, "new")]);
    // Twice more, the second time from a disk that is in the store. One mount misses a run of the two.
    trace.hello(&server, "m2", &claims("dur", now + 600, now, false), true);
    server.kill();
    trace.conns.clear();
    trace.push(json!({ "op": "restart" }), Value::Null);
    server.restart_with(&["--upload-delay-ms", "50"]);
    status(&mut trace, &server, "dur");
    trace.hello(&server, "m1", &claims("dur", now + 600, now, true), true);
    server.wait_uploaded("dur");
    server.kill();
    trace.conns.clear();
    trace.push(json!({ "op": "restart" }), Value::Null);
    server.restart();
    status(&mut trace, &server, "dur");
    trace.hello(&server, "m1", &claims("dur", now + 600, now, true), true);
    trace.hello(&server, "m2", &claims("dur", now + 600, now, false), true);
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
    trace.hello(&server, "m1", &claims("base", now + 600, now, true), true);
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
        .arg(env!("CARGO_BIN_EXE_byeol"))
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
        .env("BYEOL_TOKEN_SECRET", TOKEN_SECRET)
        .env("BYEOL_ADMIN_SECRET", ADMIN_SECRET)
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
    trace.hello(&server, "m1", &claims("ex", now + 600, now, true), true);
    trace.commit("m1", 1, false, vec![dir_op(1, "top")]);
    trace.commit("m1", 2, false, vec![file_op(1, "chat")]);
    list(&mut trace, &server, "ex", "/chat");
    trace.bye("m1");
    change_exclude(&mut trace, &server, "ex", &[], &["chat/b/", "deep/x/y/"]);
    write_file(&mut trace, &server, "ex", "/chat/b/x", "now yes", None);
    trace.save();
}
