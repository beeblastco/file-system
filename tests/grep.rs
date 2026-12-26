//! `POST /v1/disks/{id}/grep` against the real server: matching options, filters, context,
//! stop reasons, a large disk and a plain disk.

mod common;

use common::{Harness, create, write};
use file_system::proto::{Kind, ROOT_INO};
use serde_json::{Value, json};
use std::time::{Duration, Instant};

/// Puts `files` on disk `disk` through the file API.
fn put(server: &Harness, disk: &str, files: &[(&str, &str)]) {
    for (path, body) in files {
        let query = format!("/v1/disks/{disk}/file?path={path}");
        let (status, _) = server.http("PUT", &query, Some(body.as_bytes()), &[]);
        assert!(status == 200 || status == 201, "{path}: {status}");
    }
}

fn grep(server: &Harness, disk: &str, body: Value) -> Value {
    let (status, answer) = server.json("POST", &format!("/v1/disks/{disk}/grep"), Some(body));
    assert_eq!(status, 200, "{answer}");

    answer
}

/// `(path, line)` of every match.
fn hits(answer: &Value) -> Vec<(String, u64)> {
    let matches = answer["matches"].as_array().unwrap().iter();

    matches
        .map(|found| {
            (
                found["path"].as_str().unwrap().to_string(),
                found["line"].as_u64().unwrap(),
            )
        })
        .collect()
}

#[test]
fn grep_matches_filters_and_context() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/code?mode=511", None).0, 201);
    put(
        &server,
        "code",
        &[
            (
                "/src/main.rs",
                "fn main() {\n    let Answer = 42;\n    println!(\"{answer}\");\n}\n",
            ),
            ("/src/lib.py", "answer = 41\n"),
            (
                "/docs/notes.md",
                "one\ntwo\nanswer here\nthree\nfour\nfive\nanswer again\nsix",
            ),
            ("/top.txt", "answer at the top\n"),
            ("/blob.bin", "answer\0binary"),
        ],
    );

    let all = grep(
        &server,
        "code",
        json!({"directory": "/", "pattern": "answer", "recursive": true}),
    );
    assert_eq!(
        hits(&all),
        [
            ("/docs/notes.md".to_string(), 3),
            ("/docs/notes.md".to_string(), 7),
            ("/src/lib.py".to_string(), 1),
            ("/src/main.rs".to_string(), 3),
            ("/top.txt".to_string(), 1),
        ]
    );
    assert_eq!(all["stopped_reason"], "completed");
    assert_eq!(all["files_skipped"], 1, "the binary file");
    let flat = grep(
        &server,
        "code",
        json!({"directory": "", "pattern": "answer"}),
    );
    assert_eq!(
        hits(&flat),
        [("/top.txt".to_string(), 1)],
        "not recursive by default"
    );

    let ignoring = json!({"directory": "/src", "pattern": "ANSWER", "ignore_case": true});
    assert_eq!(
        grep(&server, "code", ignoring)["matches"]
            .as_array()
            .unwrap()
            .len(),
        3
    );
    let excluded = json!({"directory": "/", "pattern": "answer", "recursive": true, "globs": ["!*.md", "!src/*.py"]});
    assert_eq!(hits(&grep(&server, "code", excluded)).len(), 2);
    let included =
        json!({"directory": "/", "pattern": "answer", "recursive": true, "globs": ["*.md"]});
    assert_eq!(hits(&grep(&server, "code", included)).len(), 2);
    let typed =
        json!({"directory": "/", "pattern": "answer", "recursive": true, "types": ["rust"]});
    assert_eq!(
        hits(&grep(&server, "code", typed)),
        [("/src/main.rs".to_string(), 3)]
    );
    let untyped = json!({"directory": "/", "pattern": "answer", "recursive": true, "types_not": ["rust", "markdown"]});
    assert_eq!(hits(&grep(&server, "code", untyped)).len(), 2);
    let unknown = json!({"directory": "/", "pattern": "x", "types": ["no-such-type"]});
    assert_eq!(
        server.json("POST", "/v1/disks/code/grep", Some(unknown)).0,
        400
    );
    let missing = json!({"directory": "/nowhere", "pattern": "x"});
    assert_eq!(
        server.json("POST", "/v1/disks/code/grep", Some(missing)).0,
        404
    );

    let spanning =
        json!({"directory": "/src", "pattern": "main\\(\\) \\{\\n\\s+let", "multiline": true});
    let found = &grep(&server, "code", spanning)["matches"][0];
    assert_eq!(
        (found["line"].as_u64(), found["end_line"].as_u64()),
        (Some(1), Some(2))
    );
    assert_eq!(found["text"], "fn main() {\n    let Answer = 42;");

    let context =
        json!({"directory": "/docs", "pattern": "answer", "context_before": 1, "context_after": 1});
    let groups = grep(&server, "code", context)["groups"].clone();
    let lines = |group: &Value| -> Vec<(u64, bool)> {
        let lines = group["lines"].as_array().unwrap().iter();
        lines
            .map(|line| {
                (
                    line["line"].as_u64().unwrap(),
                    line["match"].as_bool().unwrap(),
                )
            })
            .collect()
    };
    assert_eq!(lines(&groups[0]), [(2, false), (3, true), (4, false)]);
    assert_eq!(lines(&groups[1]), [(6, false), (7, true), (8, false)]);

    let capped =
        json!({"directory": "/", "pattern": "answer", "recursive": true, "max_results": 2});
    let capped = grep(&server, "code", capped);
    assert_eq!(capped["stopped_reason"], "max_results");
    assert_eq!(capped["matches"].as_array().unwrap().len(), 2);
}

/// Only with the `faults` feature: the server sleeps 2 s before the first file it searches.
#[test]
#[cfg_attr(not(feature = "faults"), ignore)]
fn grep_stops_at_its_deadline() {
    let server = Harness::start_with_env(&[], &[("FILE_SYSTEM_FAULT", "slow-grep")]);
    assert_eq!(server.json("PUT", "/v1/disks/slow?mode=511", None).0, 201);
    put(
        &server,
        "slow",
        &[("/a", "x\n"), ("/b", "x\n"), ("/c", "x\n")],
    );
    let body =
        json!({"directory": "/", "pattern": "x", "max_duration_seconds": 1, "concurrency": 1});
    let answer = grep(&server, "slow", body);
    assert_eq!(answer["stopped_reason"], "deadline");
    assert!(answer["matches"].as_array().unwrap().len() < 3);
}

/// 100,000 files of 100 bytes in 100 directories, two of them matching.
#[test]
fn grep_of_a_hundred_thousand_files() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/wide", None).0, 201);
    let mut client = server
        .connect(&server.token("wide", true), "maker")
        .unwrap();
    let line = "lorem ipsum dolor sit amet ".repeat(4);
    for dir in 0..100u64 {
        let dir_ino = client.numbers().0;
        let mut ops = vec![create(ROOT_INO, &format!("d{dir}"), dir_ino, Kind::Dir)];
        for file in 1..=1000u64 {
            let ino = dir_ino + file;
            ops.push(create(dir_ino, &format!("f{file}"), ino, Kind::File));
            let body = match (dir, file) {
                (7, 7) | (93, 500) => "the needle is here\n".to_string(),
                _ => format!("{line}\n"),
            };
            ops.push(write(ino, 0, body.as_bytes()));
        }
        client.commit(ops, false);
    }
    let started = Instant::now();
    let body = json!({"directory": "/", "pattern": "needle", "recursive": true, "concurrency": 50});
    let answer = grep(&server, "wide", body);
    let took = started.elapsed();
    println!("grep of 100,000 files: {took:?}, {answer}");
    assert_eq!(
        hits(&answer),
        [("/d7/f7".to_string(), 1), ("/d93/f500".to_string(), 1)]
    );
    assert_eq!(answer["files_scanned"], 100_000);
    assert!(took < Duration::from_secs(20), "{took:?}");
}

#[test]
fn grep_reads_a_plain_disks_bucket() {
    let server = Harness::start(&["--plain-quiet-secs", "1", "--plain-relist-secs", "2"]);
    let bucket = tempfile::tempdir().unwrap();
    let root = bucket.path().join("prefix");
    std::fs::create_dir_all(root.join("logs")).unwrap();
    std::fs::write(root.join("logs/one.log"), "ok\nerror: disk full\nok\n").unwrap();
    std::fs::write(root.join("logs/two.log"), "ok\n").unwrap();
    let plain = json!({"plain": {"store": format!("file://{}", root.display())}});
    let (status, body) = server.json("PUT", "/v1/disks/own?mode=511", Some(plain));
    assert_eq!(status, 201, "{body}");
    let answer = grep(
        &server,
        "own",
        json!({"directory": "/logs", "pattern": "^error"}),
    );
    assert_eq!(hits(&answer), [("/logs/one.log".to_string(), 2)]);
}
