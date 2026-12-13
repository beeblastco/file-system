//! Measurements, not assertions. Run with
//! `cargo test --release --test bench -- --ignored --nocapture --test-threads 1`.

mod common;
mod support;

use byeol::proto::{Kind, Op, ROOT_INO, Request, Response};
use common::{Harness, create, write};
use std::time::{Duration, Instant};
use support::Mount;

fn percentile(sorted: &[Duration], percent: usize) -> Duration {
    sorted[(sorted.len() * percent / 100).min(sorted.len() - 1)]
}

#[test]
#[ignore]
fn disk_create_and_small_durable_commits() {
    let server = Harness::start(&[]);
    let mut creates: Vec<Duration> = (0..50)
        .map(|index| {
            let started = Instant::now();
            assert_eq!(
                server
                    .json("PUT", &format!("/v1/disks/bench-{index}"), None)
                    .0,
                201
            );
            started.elapsed()
        })
        .collect();
    creates.sort();
    println!(
        "disk create over 50: p50 {:?}, p95 {:?}",
        percentile(&creates, 50),
        percentile(&creates, 95)
    );

    let mut client = server
        .connect(&server.token("bench-0", true), "bench")
        .unwrap();
    client.commit(vec![create(ROOT_INO, "file", 2, Kind::File)], true);
    let block = vec![0xabu8; 4096];
    let mut commits: Vec<Duration> = (0..500u64)
        .map(|index| {
            let started = Instant::now();
            client.commit(vec![write(2, index * 4096, &block)], true);
            started.elapsed()
        })
        .collect();
    commits.sort();
    println!(
        "4 KiB durable commit over 500: p50 {:?}, p95 {:?}",
        percentile(&commits, 50),
        percentile(&commits, 95)
    );
}

#[test]
#[ignore]
fn sequential_write_of_one_gibibyte() {
    for chunk_mib in [4u64, 32] {
        let server = Harness::start(&[]);
        assert_eq!(server.json("PUT", "/v1/disks/big", None).0, 201);
        let mut client = server.connect(&server.token("big", true), "bench").unwrap();
        client.commit(vec![create(ROOT_INO, "file", 2, Kind::File)], true);
        let chunk = chunk_mib << 20;
        let commits = (1 << 30) / chunk;
        let mut request = Request::Commit {
            id: 0,
            seen: 0,
            ops: vec![write(2, 0, &vec![0x5au8; chunk as usize])],
            durable: false,
        };
        let mut frame = Vec::new();
        let started = Instant::now();
        for index in 0..commits {
            if let Request::Commit {
                id, ops, durable, ..
            } = &mut request
            {
                (*id, *durable) = (index + 2, index == commits - 1);
                if let Op::Write { offset, .. } = &mut ops[0] {
                    *offset = index * chunk;
                }
            }
            frame.clear();
            frame.extend([0u8; 4]);
            bincode::serialize_into(&mut frame, &request).unwrap();
            let length = (frame.len() - 4) as u32;
            frame[..4].copy_from_slice(&length.to_le_bytes());
            assert!(matches!(client.send(&frame), Response::Committed { .. }));
        }
        let elapsed = started.elapsed();
        println!(
            "1 GiB in {chunk_mib} MiB commits, last one durable: {elapsed:?}, {:.0} MiB/s",
            1024.0 / elapsed.as_secs_f64()
        );
        let started = Instant::now();
        server.wait_uploaded("big");
        println!(
            "then {:?} more until the store had all of it",
            started.elapsed()
        );
        assert_eq!(client.read(2, (1 << 30) - 4, 100), vec![0x5a; 4]);
    }
}

#[test]
#[ignore]
fn snapshot_and_branch_with_fifty_thousand_files() {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/many", None).0, 201);
    let mut client = server
        .connect(&server.token("many", true), "bench")
        .unwrap();
    let started = Instant::now();
    for batch in 0..50u64 {
        let dir = 2 + batch * 1001;
        let mut ops = vec![create(ROOT_INO, &format!("dir-{batch}"), dir, Kind::Dir)];
        for file in 1..=1000u64 {
            ops.push(create(dir, &format!("file-{file}"), dir + file, Kind::File));
            ops.push(write(
                dir + file,
                0,
                format!("content of file {file} in batch {batch}").as_bytes(),
            ));
        }
        client.commit(ops, false);
    }
    println!("50,000 files in 50 commits: {:?}", started.elapsed());
    server.wait_uploaded("many");
    let mut snapshots: Vec<Duration> = (1..=9)
        .map(|index| {
            let started = Instant::now();
            let name = serde_json::json!({ "name": format!("s{index}") });
            assert_eq!(
                server
                    .json("POST", "/v1/disks/many/snapshots", Some(name))
                    .0,
                201
            );
            started.elapsed()
        })
        .collect();
    snapshots.sort();
    println!(
        "snapshot with 50,000 files over 9: p50 {:?}, slowest {:?}",
        snapshots[4], snapshots[8]
    );
    let started = Instant::now();
    assert_eq!(
        server
            .json(
                "POST",
                "/v1/disks/many/branches",
                Some(serde_json::json!({ "new_disk": "many-fork" }))
            )
            .0,
        201
    );
    println!("branch with 50,000 files: {:?}", started.elapsed());
    let started = Instant::now();
    assert_eq!(
        server.json("DELETE", "/v1/disks/many/snapshots/s1", None).0,
        204
    );
    println!("snapshot delete: {:?}", started.elapsed());
    let started = Instant::now();
    assert_eq!(
        server.json("GET", "/v1/disks/many-fork", None).1["inodes"],
        50_051
    );
    println!("first open of the branch: {:?}", started.elapsed());
    let started = Instant::now();
    assert_eq!(client.tree().len(), 50_051);
    println!("Tree of 50,051 inodes: {:?}", started.elapsed());
}

/// Cold reads: the server lost its data dir and serves a 5 MB file from the store. Run against
/// a real bucket with `BYEOL_TEST_STORE`. `after_checkpoint` decides whether recovery has to
/// replay the file's segment or finds it behind a checkpoint.
fn cold_read(after_checkpoint: bool) {
    let mut server = Harness::start(&["--checkpoint-secs", "1"]);
    assert_eq!(server.json("PUT", "/v1/disks/cold", None).0, 201);
    let mut client = server
        .connect(&server.token("cold", true), "bench")
        .unwrap();
    let body: Vec<u8> = (0..5_000_003u32).map(|index| (index % 251) as u8).collect();
    client.commit(
        vec![
            create(ROOT_INO, "file", 2, Kind::File),
            write(2, 0, &body),
            create(ROOT_INO, "tick", 3, Kind::File),
        ],
        true,
    );
    server.wait_uploaded("cold");
    while after_checkpoint
        && server.json("GET", "/v1/disks/cold", None).1["gc_horizon"]
            .as_u64()
            .unwrap()
            < 1
    {
        client.commit(vec![write(3, 0, b"tick")], true);
        server.wait_uploaded("cold");
        std::thread::sleep(Duration::from_millis(400));
    }
    server.kill();
    std::fs::remove_dir_all(&server.data_dir).unwrap();
    server.restart();
    let started = Instant::now();
    let mut client = server
        .connect(&server.token("cold", false), "reader")
        .unwrap();
    let opened = started.elapsed();
    let mut read = Vec::new();
    let mut first = None;
    let started = Instant::now();
    while read.len() < body.len() {
        read.extend(client.read(2, read.len() as u64, 1 << 20));
        first.get_or_insert(started.elapsed());
    }
    let elapsed = started.elapsed();
    assert!(read == body);
    println!(
        "cold read, segment {} a checkpoint: open {opened:?}, first 1 MiB {:?}, all 5 MB {elapsed:?}, {:.1} MB/s",
        if after_checkpoint { "behind" } else { "after" },
        first.unwrap(),
        5.0 / elapsed.as_secs_f64()
    );
}

#[test]
#[ignore]
fn cold_read_of_five_megabytes() {
    cold_read(false);
    cold_read(true);
}

/// Mount time, the mount's memory and its first look into one directory, for a disk of `dirs`
/// directories of 1,000 empty files each. Needs /dev/fuse and fusermount3.
fn mount_of(dirs: u64) {
    let server = Harness::start(&[]);
    assert_eq!(server.json("PUT", "/v1/disks/wide", None).0, 201);
    let mut client = server
        .connect(&server.token("wide", true), "bench")
        .unwrap();
    let started = Instant::now();
    for first in (0..dirs).step_by(20) {
        let mut ops = Vec::new();
        for batch in first..(first + 20).min(dirs) {
            let dir = 2 + batch * 1001;
            let mut mkdir = create(ROOT_INO, &format!("dir-{batch}"), dir, Kind::Dir);
            if let Op::Create { mode, .. } = &mut mkdir {
                *mode = 0o755;
            }
            ops.push(mkdir);
            for file in 1..=1000u64 {
                ops.push(create(dir, &format!("file-{file}"), dir + file, Kind::File));
            }
        }
        client.commit(ops, false);
    }
    client.bye();
    println!("{} files made in {:?}", dirs * 1000, started.elapsed());
    let started = Instant::now();
    let mount = Mount::start(&server.mounts_address(), &server.token("wide", true), &[])
        .expect("needs /dev/fuse");
    let mounted = started.elapsed();
    let after_mount = memory_kib(mount.pid(), "VmRSS");
    let started = Instant::now();
    let listed = std::fs::read_dir(mount.path().join(format!("dir-{}", dirs / 2)))
        .unwrap()
        .count();
    let first_listing = started.elapsed();
    assert_eq!(listed, 1000);
    let started = Instant::now();
    let found = std::fs::metadata(mount.path().join("dir-3/file-7")).unwrap();
    let first_stat = started.elapsed();
    assert!(found.is_file());
    let peak = memory_kib(mount.pid(), "VmHWM");
    let (clean, printed) = mount.stop();
    assert!(clean, "{printed}");
    println!(
        "mount of {} files: up in {mounted:?}, {} MiB after mount, first listing of 1,000 {first_listing:?}, \
         first stat in another directory {first_stat:?}, peak {} MiB",
        dirs * 1000,
        after_mount / 1024,
        peak / 1024
    );
}

/// A `VmRSS` or `VmHWM` line of /proc/<pid>/status, in KiB.
fn memory_kib(pid: u32, field: &str) -> u64 {
    let status = std::fs::read_to_string(format!("/proc/{pid}/status")).unwrap();
    let line = status.lines().find(|line| line.starts_with(field)).unwrap();

    line.split_whitespace().nth(1).unwrap().parse().unwrap()
}

#[test]
#[ignore]
fn mount_of_a_hundred_thousand_files() {
    mount_of(100);
}

#[test]
#[ignore]
fn mount_of_a_million_files() {
    mount_of(1000);
}
