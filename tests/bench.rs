//! Measurements, not assertions. Run with
//! `cargo test --release --test bench -- --ignored --nocapture --test-threads 1`.
//! docs/limits.md holds the latest numbers next to Archil's published ones.

mod common;
mod support;

use common::{Harness, TOKEN_SECRET, create, write};
use file_system::proto::{
    Audience, Claims, Kind, Op, ROOT_INO, Request, Response, mint_token, unix_now, unix_now_ms,
};
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Write};
use std::os::unix::fs::{FileExt, OpenOptionsExt};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};
use support::{Mount, Server};

/// Larger than the 4 MiB a mount fetches whole, so a 4 KiB miss brings one 128 KiB chunk.
const LARGE_FILE_BYTES: u64 = 5 << 20;
/// Protocol clients on one disk in `many_clients`, as Archil's limit of connected clients.
const MANY_CLIENTS: usize = 5_000;
/// Commits `many_clients` waits to see on every client.
const MANY_CLIENTS_ROUNDS: usize = 20;
/// Samples per latency in the small-disk and FUSE benches.
const SAMPLES: usize = 50;

fn percentile(sorted: &[Duration], percent: usize) -> Duration {
    sorted[(sorted.len() * percent / 100).min(sorted.len() - 1)]
}

/// Prints p50 and p95 of `samples` under `label`.
fn report(label: &str, mut samples: Vec<Duration>) {
    samples.sort();
    println!(
        "{label} over {}: p50 {:.2} ms, p95 {:.2} ms",
        samples.len(),
        millis(percentile(&samples, 50)),
        millis(percentile(&samples, 95))
    );
}

fn millis(duration: Duration) -> f64 {
    duration.as_secs_f64() * 1000.0
}

/// Runs `step` `SAMPLES` times and returns how long each run took.
fn timed(mut step: impl FnMut(usize)) -> Vec<Duration> {
    (0..SAMPLES)
        .map(|index| {
            let started = Instant::now();
            step(index);
            started.elapsed()
        })
        .collect()
}

/// A token for `disk` that may write or only read.
fn token(disk: &str, write: bool) -> String {
    mint_token(
        TOKEN_SECRET.as_bytes(),
        &Claims {
            aud: Audience::Mount,
            disk: disk.to_string(),
            exp: unix_now() + 3600,
            iat_ms: unix_now_ms(),
            write: write,
            sub: None,
            root: None,
            once: false,
            anywhere: false,
        },
    )
}

/// Admin API latencies on small disks: create, new disk to first durable write, checkpoint,
/// branch from a checkpoint and delete, and the 4 KiB durable commit over the wire.
#[test]
#[ignore]
fn disk_operations() {
    let server = Harness::start(&[]);
    let put = |path: &str, body: Option<serde_json::Value>, wanted: u16| {
        let (status, answer) = server.json("PUT", path, body);
        assert_eq!(status, wanted, "{path}: {answer}");
    };
    let post = |path: &str, body: serde_json::Value| {
        let (status, answer) = server.json("POST", path, Some(body));
        assert_eq!(status, 201, "{path}: {answer}");
    };
    report(
        "disk create",
        timed(|index| put(&format!("/v1/disks/bench-{index}"), None, 201)),
    );
    let block = vec![0xabu8; 4096];
    report(
        "new disk to first durable 4 KiB write",
        timed(|index| {
            put(&format!("/v1/disks/first-{index}"), None, 201);
            let disk = format!("first-{index}");
            let mut client = server.connect(&token(&disk, true), "bench").unwrap();
            client.commit(
                vec![create(ROOT_INO, "file", 2, Kind::File), write(2, 0, &block)],
                true,
            );
        }),
    );
    let mut client = server.connect(&token("bench-0", true), "bench").unwrap();
    client.commit(
        vec![create(ROOT_INO, "file", 2, Kind::File), write(2, 0, &block)],
        true,
    );
    client.bye();
    report(
        "checkpoint (snapshot) of a one-file disk",
        timed(|index| {
            post(
                "/v1/disks/bench-0/snapshots",
                serde_json::json!({ "name": format!("s{index}") }),
            )
        }),
    );
    report(
        "branch from a checkpoint",
        timed(|index| {
            post(
                "/v1/disks/bench-0/branches",
                serde_json::json!({ "new_disk": format!("fork-{index}"), "from_snapshot": format!("s{index}") }),
            )
        }),
    );
    report(
        "disk delete (to the trash)",
        timed(|index| {
            let path = format!("/v1/disks/first-{index}");
            assert_eq!(server.json("DELETE", &path, None).0, 204, "{path}");
        }),
    );
    let mut client = server.connect(&token("bench-0", true), "bench").unwrap();
    let commits: Vec<Duration> = (0..500u64)
        .map(|index| {
            let started = Instant::now();
            client.commit(vec![write(2, index * 4096, &block)], true);
            started.elapsed()
        })
        .collect();
    report("4 KiB durable commit over the wire", commits);
}

/// The 4 KiB durable commit over the wire on a disk of each ack mode: `local` answers once the
/// log is synced in the data dir, `store` once the store holds the segment. Set
/// `FILE_SYSTEM_TEST_STORE` to measure against a real store.
#[test]
#[ignore]
fn durable_commit_by_ack() {
    let server = Harness::start(&[]);
    let block = vec![0xabu8; 4096];
    for ack in ["local", "store"] {
        let body = serde_json::json!({ "ack": ack });
        let (status, answer) = server.json("PUT", &format!("/v1/disks/{ack}"), Some(body));
        assert_eq!(status, 201, "{answer}");
        let mut client = server.connect(&token(ack, true), "bench").unwrap();
        client.commit(vec![create(ROOT_INO, "file", 2, Kind::File)], true);
        let commits: Vec<Duration> = (0..200u64)
            .map(|index| {
                let started = Instant::now();
                client.commit(vec![write(2, index * 4096, &block)], true);
                started.elapsed()
            })
            .collect();
        report(&format!("4 KiB durable commit, ack {ack}"), commits);
    }
}

/// Through a real FUSE mount on one host: mount, 4 KiB cache-miss read, 4 KiB O_SYNC write,
/// create+write+fsync+close, a second mount reading what the first just wrote, and 1 GiB
/// sequential write and read. Skips without /dev/fuse.
#[test]
#[ignore]
fn fuse_latency_and_throughput() {
    let server = Server::start(false);
    let Some(first) = Mount::start(&server.mounts, &server.token(), &[]) else {
        return;
    };
    let (mut mounts, mut logged) = (Vec::new(), Vec::new());
    for _ in 0..SAMPLES {
        let started = Instant::now();
        let mount = Mount::start(&server.mounts, &server.read_token(), &[]).unwrap();
        mounts.push(started.elapsed());
        let (_, printed) = mount.stop();
        logged.extend(mounted_ms(&printed));
    }
    report("mount, wall time with process start", mounts);
    report("mount, as the client logs it", logged);

    let root = first.path();
    fs::create_dir(root.join("small")).unwrap();
    let block = vec![0x5au8; 4096];
    report(
        "create + write 4 KiB + fsync + close",
        timed(|index| {
            let mut file = File::create(root.join(format!("small/{index}"))).unwrap();
            file.write_all(&block).unwrap();
            file.sync_all().unwrap();
        }),
    );

    fs::create_dir(root.join("large")).unwrap();
    let chunk = vec![0x6bu8; 128 << 10];
    for index in 0..SAMPLES {
        let mut file = File::create(root.join(format!("large/{index}"))).unwrap();
        file.write_all(&chunk).unwrap();
        file.set_len(LARGE_FILE_BYTES).unwrap();
        file.sync_all().unwrap();
    }
    let fresh = Mount::start(&server.mounts, &server.read_token(), &[]).unwrap();
    let mut buffer = vec![0u8; 4096];
    report(
        "open + 4 KiB read of a small file on a fresh mount, neighbours prefetched",
        timed(|index| {
            let file = File::open(fresh.path().join(format!("small/{index}"))).unwrap();
            assert_eq!(file.read_at(&mut buffer, 0).unwrap(), 4096);
        }),
    );
    let (mut opens, mut reads) = (Vec::new(), Vec::new());
    for index in 0..SAMPLES {
        let started = Instant::now();
        let file = File::open(fresh.path().join(format!("large/{index}"))).unwrap();
        opens.push(started.elapsed());
        let started = Instant::now();
        assert_eq!(file.read_at(&mut buffer, 0).unwrap(), 4096);
        reads.push(started.elapsed());
    }
    report("4 KiB read that misses the mount cache", reads);
    report("open on a fresh mount", opens);

    report(
        "second mount opens and reads what the first just wrote and fsynced",
        timed(|index| {
            let name = format!("small/seen-{index}");
            let mut file = File::create(root.join(&name)).unwrap();
            file.write_all(&block).unwrap();
            file.sync_all().unwrap();
            let started = Instant::now();
            while fs::read(fresh.path().join(&name)).ok().as_deref() != Some(&block[..]) {
                assert!(
                    started.elapsed() < Duration::from_secs(10),
                    "{name} never showed up"
                );
            }
        }),
    );

    let target = root.join("random");
    File::create(&target).unwrap().set_len(64 << 20).unwrap();
    let file = OpenOptions::new()
        .write(true)
        .custom_flags(libc::O_SYNC)
        .open(&target)
        .unwrap();
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let writes: Vec<Duration> = (0..500)
        .map(|_| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            let offset = (seed >> 33) % ((64 << 20) / 4096) * 4096;
            let started = Instant::now();
            file.write_at(&block, offset).unwrap();
            started.elapsed()
        })
        .collect();
    report("4 KiB O_SYNC random write, one at a time", writes);

    let chunk = vec![0x33u8; 1 << 20];
    let started = Instant::now();
    let mut big = File::create(root.join("big")).unwrap();
    for _ in 0..1024 {
        big.write_all(&chunk).unwrap();
    }
    big.sync_all().unwrap();
    let elapsed = started.elapsed();
    println!(
        "1 GiB sequential write + fsync: {:.0} MB/s",
        1073.741824 / elapsed.as_secs_f64()
    );
    drop(fresh);
    let reader = Mount::start(&server.mounts, &server.read_token(), &[]).unwrap();
    let started = Instant::now();
    let mut big = File::open(reader.path().join("big")).unwrap();
    let mut buffer = vec![0u8; 1 << 20];
    let mut total = 0usize;
    loop {
        let read = big.read(&mut buffer).unwrap();
        if read == 0 {
            break;
        }
        total += read;
    }
    assert_eq!(total, 1 << 30);
    println!(
        "1 GiB sequential read on a fresh mount: {:.0} MB/s",
        1073.741824 / started.elapsed().as_secs_f64()
    );
}

/// `MANY_CLIENTS` read-only clients on one disk, each with its mount connection and its
/// notification connection, as a mount has. A writer commits `MANY_CLIENTS_ROUNDS` times;
/// each client pulls when told and the time from commit to pull answered is reported.
#[test]
#[ignore]
fn many_clients() {
    let limit = (MANY_CLIENTS * 2 + 16).to_string();
    let server = Harness::start(&[
        "--max-connections",
        &limit,
        "--max-disk-connections",
        &limit,
        "--idle-secs",
        "3600",
    ]);
    assert_eq!(server.json("PUT", "/v1/disks/crowd", None).0, 201);
    let mut writer = server.connect(&token("crowd", true), "writer").unwrap();
    writer.commit(vec![create(ROOT_INO, "file", 2, Kind::File)], true);
    let round_started = Arc::new(Mutex::new(Instant::now()));
    let seen = Arc::new(AtomicUsize::new(0));
    let samples = Arc::new(Mutex::new(Vec::with_capacity(
        MANY_CLIENTS * MANY_CLIENTS_ROUNDS,
    )));
    let started = Instant::now();
    let reader_token = token("crowd", false);
    let readers: Vec<_> = (0..MANY_CLIENTS)
        .map(|index| {
            let id = format!("reader-{index}");
            let mut client = server.connect(&reader_token, &id).unwrap();
            let mut watcher = server.watch(&reader_token, &id);
            let (round_started, seen, samples) =
                (round_started.clone(), seen.clone(), samples.clone());
            std::thread::Builder::new()
                .stack_size(128 << 10)
                .spawn(move || {
                    let mut head = client.head_seq;
                    for _ in 0..MANY_CLIENTS_ROUNDS {
                        loop {
                            match watcher.listen() {
                                Some(Response::Notify { head_seq, .. }) if head_seq > head => break,
                                Some(Response::Notify { .. }) => {}
                                other => panic!("expected Notify, got {other:?}"),
                            }
                        }
                        client.pull(head, false);
                        head = client.head_seq;
                        let elapsed = round_started.lock().unwrap().elapsed();
                        samples.lock().unwrap().push(elapsed);
                        seen.fetch_add(1, Ordering::SeqCst);
                    }
                })
                .unwrap()
        })
        .collect();
    println!(
        "{MANY_CLIENTS} clients connected, two connections each, in {:?}",
        started.elapsed()
    );
    for round in 1..=MANY_CLIENTS_ROUNDS {
        *round_started.lock().unwrap() = Instant::now();
        writer.commit(vec![write(2, 0, format!("round {round}").as_bytes())], true);
        let deadline = Instant::now() + Duration::from_secs(60);
        while seen.load(Ordering::SeqCst) < round * MANY_CLIENTS {
            assert!(
                Instant::now() < deadline,
                "round {round} never reached every client"
            );
            std::thread::sleep(Duration::from_millis(1));
        }
    }
    for reader in readers {
        reader.join().unwrap();
    }
    let mut samples = samples.lock().unwrap().clone();
    samples.sort();
    println!(
        "commit to visible on {MANY_CLIENTS} clients over {} samples: p50 {:.1} ms, p99 {:.1} ms, max {:.1} ms",
        samples.len(),
        millis(percentile(&samples, 50)),
        millis(percentile(&samples, 99)),
        millis(samples[samples.len() - 1])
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
/// a real bucket with `FILE_SYSTEM_TEST_STORE`. `after_checkpoint` decides whether recovery has to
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

/// The milliseconds in the line a mount prints once it is up.
fn mounted_ms(printed: &str) -> Option<Duration> {
    let line = printed
        .lines()
        .find(|line| line.contains("file-system: mounted"))?;
    let (_, after) = line.split_once(" in ")?;
    let ms: u64 = after.split_whitespace().next()?.parse().ok()?;

    Some(Duration::from_millis(ms))
}

/// A cold 1 GiB sequential read through a fresh mount over TLS on this host, with one
/// connection and with four (`--connections`): the median of three passes each.
#[test]
#[ignore]
fn sequential_read_with_parallel_connections() {
    let server = Server::start(true);
    let ca = server.cert.clone().unwrap();
    let tls = ["--tls", "--ca", ca.to_str().unwrap()];
    let Some(writer) = Mount::start(&server.mounts, &server.token(), &tls) else {
        return;
    };
    let chunk = vec![0x33u8; 1 << 20];
    let mut big = File::create(writer.path().join("big")).unwrap();
    for _ in 0..1024 {
        big.write_all(&chunk).unwrap();
    }
    big.sync_all().unwrap();
    drop(big);
    writer.stop();
    for connections in ["1", "4"] {
        let mut rates = Vec::new();
        for _ in 0..3 {
            let mut args = tls.to_vec();
            args.extend(["--connections", connections]);
            let reader = Mount::start(&server.mounts, &server.read_token(), &args).unwrap();
            let started = Instant::now();
            let mut big = File::open(reader.path().join("big")).unwrap();
            let mut buffer = vec![0u8; 1 << 20];
            let mut total = 0usize;
            while let read @ 1.. = big.read(&mut buffer).unwrap() {
                total += read;
            }
            assert_eq!(total, 1 << 30);
            rates.push(1073.741824 / started.elapsed().as_secs_f64());
            drop(big);
            reader.stop();
        }
        rates.sort_by(f64::total_cmp);
        println!(
            "1 GiB cold sequential read over TLS, {connections} connection(s): {:.0} MB/s median of {rates:.0?}",
            rates[1]
        );
    }
}
