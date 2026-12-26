# Limits and performance

What one server of the Broods file system and one disk can hold, and how fast it is, next to the numbers Archil publishes. Every number here comes from a script in this repository, and the ones the file system loses are kept.

Measured 2026-12-13 on version `0.1.0` at commit `97027e1`, on one 4-core, 15 GiB Linux 7.0 machine that other build jobs shared (load average 14 to 26). Server, mounts and benchmark ran on that one host, over loopback, with a `file://` store. Archil measured on a c7gn.2xlarge in us-east-1, across the network, on 2026-10-27, client 0.9.2. So this is not a like-for-like comparison: we have no network round trip and a busy, smaller machine.

## Limits

| What                               | File system                                                                                                                    | Archil                                     | Where our number comes from                                                  |
| ---------------------------------- | ------------------------------------------------------------------------------------------------------------------------ | ------------------------------------------ | ------------------------------------------------------------------------- |
| Disk id                            | 1 to 64 of `a-z`, `0-9`, `-`                                                                                             | up to 100 of letters, digits, `-`, `_`     | `src/server/mod.rs` `MAX_ID_BYTES`                                        |
| File name                          | 255 bytes                                                                                                                | not stated                                 | `src/server/table.rs` `MAX_NAME_BYTES`                                    |
| Path                               | 4,096 bytes                                                                                                              | not stated                                 | `MAX_PATH_BYTES`                                                          |
| Symlink target                     | 4,095 bytes                                                                                                              | not stated                                 | `MAX_TARGET_BYTES`                                                        |
| File size                          | 2^63 - 1 bytes (the kernel's limit for FUSE; the server counts in u64)                                                   | 1 PiB                                      | `table.rs` write refuses past u64 with `EFBIG`; not tested near the limit |
| File size on a plain disk's bucket | about 156 GiB: 10,000 parts of 16 MiB, S3's part limit                                                                   | bucket's own limit                         | `src/server/plain.rs` `PART_BYTES`; from the code, not tested             |
| Files per directory                | no limit in the code; largest measured 50,000 files on one disk                                                          | unlimited, 80K+ seen                       | `tests/bench.rs` `snapshot_and_branch_with_fifty_thousand_files`          |
| Mounts per disk                    | 5,000 by default: a mount holds 2 connections and `--max-disk-connections` is 10,240; measured below | 5,000 connected clients                    | `--max-disk-connections`, `--max-connections` (16,384 per server); the server raises its open-file limit to match |
| Memory for requests as they arrive | `--max-receive-bytes`: a quarter of the memory available at the start (the cgroup's limit when that is less), at least 260 MiB; one disk gets an eighth of it, or one request of the largest size. A mount's commit waits for room, an HTTP request waits 5 s and then gets 503 with `Retry-After`; a body without a length takes room as it arrives. A sender that brings less than 256 KiB in 30 s of waiting (`--idle-secs` when less) loses its connection, an upload with 408 | not stated | `src/server/budget.rs` |
| Memory for answers until they are sent | `--max-send-bytes`: an eighth of that memory, at least 64 MiB; one disk gets an eighth of it, at least 32 MiB. A read waits for room | not stated | `src/server/budget.rs` |
| One commit | 64 MiB of data, and 65 MiB counting 512 bytes for each operation | not stated | `src/server/conn.rs` `decoded_bytes` |
| Open disks per server              | 1,024 at once (`--max-open-disks`); a disk closes after 600 s idle (`--disk-idle-secs`). No limit on disks in the store  | not stated                                 | `src/server/mod.rs`                                                       |
| Data sources per disk              | 1: a plain disk mirrors one bucket prefix                                                                                | 1                                          |                                                                           |
| Servers per store prefix           | exactly 1: all of a disk's reads and writes go through one server                                                        | metadata and data spread over many servers | README, Requirements                                                      |
| Inode numbers                      | 64 bits, never given out twice: they go on 2^28 or more further each time a server opens the disk, so after about 16 opens a 32-bit program built without large file support gets EOVERFLOW from `stat` (known of Linux, not tested) | not stated | `src/server/disk.rs` `INO_STEP` |
| New files made while the server is away | 65,536 per mount: the range of inode numbers it holds. The next one waits for the server, 30 s at most, and then fails with EIO; what was made before stays queued | not stated | `src/server/disk.rs` `INO_POOL` |
| Ranges of inode numbers while the store is down | about 4,096 for all mounts of a disk, as the server gives out 2^28 numbers before it has to note more in the store. A mount that asks for ranges on purpose can use them up: new files on that disk then fail with EAGAIN until the store answers. Nothing is lost | not stated | `src/server/disk.rs` `INO_STEP` |
| Mounts that come back after a long absence | the inode numbers of 10,000 mounts that the server has forgotten (gone for `--evict-after-secs`) stay theirs. What an older one made and had not sent is refused and named | not stated | `src/server/disk.rs` `POOLS_KEPT` |
| Disk size and inode quota          | set per disk by the operator, none by default; a mount refuses what does not fit with EDQUOT                              | not stated                                 | admin API `limits`                                                        |
| Folders a plain disk leaves out by name | 16 patterns (`exclude_patterns`); the status names the first 1,000 folders | not stated | `src/server/plain.rs` `MAX_EXCLUDE_PATTERNS`, `MAX_LISTED` |
| Snapshot name, disk label          | 1 to 64 bytes; up to 255 bytes                                                                                           | branch names up to 100 chars               | `src/server/admin.rs`                                                     |
| Named checkpoints per disk | no limit by default (`--max-snapshots`) | not stated | `src/server/disk.rs` `admits_snapshot` |
| File locks | 10,000 per mount, 100,000 per disk | not stated | `src/server/locks.rs` |
| Objects one bucket listing takes in | 1,000,000 new ones (`--max-listed-objects`), 600 s (`--listing-secs`) | not stated | `src/server/plain.rs` `ListingCaps` |
| Deleted disk kept in the trash     | 7 days (`--trash-days`)                                                                                                  | not stated                                     |                                                                           |
| Commit acknowledged                | durable in the server's data dir; in the store within `--upload-delay-ms` (200 ms). Per disk `ack: store`: in the store | after replication across zones             | README                                                                    |

## Latency

Median of three runs of `cargo test --release --test bench -- --ignored --nocapture --test-threads 1`, each p50 and p95 over 50 samples (500 for the two write rows). Every run is in [`bench/results/2026-12-13-bench.txt`](../bench/results/2026-12-13-bench.txt). Archil's are p50 / p95 from its latency benchmark.

| Operation                                                  | File system p50 / p95 | Archil p50 / p95                  | Our bench line                           |
| ---------------------------------------------------------- | --------------------- | --------------------------------- | ---------------------------------------- |
| Create a disk (admin API)                                  | 14.2 / 24.6 ms        | 9.3 / 11 ms                       | `disk create`                            |
| Delete a disk (to the trash)                               | 1.3 / 6.1 ms          | 8.1 / 10 ms                       | `disk delete`                            |
| New disk to first durable 4 KiB write                      | 19.9 / 40.1 ms        | 340 ms                            | `new disk to first durable 4 KiB write`  |
| Mount, wall time with process start                        | 49.2 / 81.6 ms        | 50 / 58 ms                        | `mount, wall time`                       |
| Mount, as the client logs it                               | 42 / 71 ms            | 41 / 49 ms                        | `mount, as the client logs it`           |
| Checkpoint (snapshot) of a small disk                      | 4.9 / 7.8 ms          | 13 / 19 ms (CLI)                  | `checkpoint (snapshot)`                  |
| Branch from a checkpoint                                   | 11.7 / 22.7 ms        | 33 / 36 ms (CLI)                  | `branch from a checkpoint`               |
| 4 KiB O_SYNC random write, one at a time, through FUSE     | 4.9 / 13.4 ms         | 2.0 / 8.2 ms                      | `4 KiB O_SYNC random write`              |
| 4 KiB durable commit over the wire, no FUSE                | 4.0 / 9.6 ms          |                                   | `4 KiB durable commit over the wire`     |
| Create + write 4 KiB + fsync + close                       | 5.7 / 20.3 ms         | 4.2 ms p50                        | `create + write 4 KiB + fsync + close`   |
| 4 KiB read that misses the mount cache (one 128 KiB fetch) | 0.89 / 6.9 ms         | 0.50 / 0.75 ms (`--read-ahead 0`) | `4 KiB read that misses the mount cache` |
| Open + 4 KiB read of a small file on a fresh mount         | 0.05 / 1.4 ms         | 0.54 ms p50 warm small-file read  | `open + 4 KiB read of a small file`      |
| Second mount sees and reads a file the first just fsynced  | 20.9 / 31.1 ms        | 1.2 ms (open and read only)       | `second mount opens and reads`           |

`durable_commit_by_ack` (200 commits each, 2026-12-13, this host) times the 4 KiB durable commit on a disk of each ack mode. With `ack: store` a durable commit is answered once its segment is in the store and the server read the owner record after the put: one PUT and one GET.

| Store                                                           | `ack: local` p50 / p95 | `ack: store` p50 / p95            |
| --------------------------------------------------------------- | ---------------------- | --------------------------------- |
| MinIO in a container on this host                               | 0.57 / 0.72 ms         | 6.4 / 8.0 ms                      |
| S3 eu-west-1 from this host (Netherlands, 17 ms ping), two runs | 0.60 / 1.18 ms         | 96.6 / 125.0 ms, 93.0 / 109.1 ms  |

The PUT alone (owner read left out in a throwaway build) was 45.3 / 61.5 ms against S3 from here, so the owner read costs as much again. In the bucket's own region both round trips are shorter; that was not measured.

What these show:

- The write path is slower than Archil's here: 4 KiB O_SYNC and create+fsync. One earlier single run on a quieter machine gave 0.96 ms for the O_SYNC write, 1.0 ms for create+fsync, 12 ms for mount and 0.38 ms for the cache miss, so the machine load weighs heavily. Run the bench on a dedicated host before reading more into it.
- A small file on a fresh mount reads in 0.05 ms because the first read in a directory brings the small files that follow it. Archil's 0.50 ms miss is with read-ahead off; the file system has no switch to turn its prefetch off, so its miss row reads from 5 MiB files, where a miss fetches one 128 KiB chunk.
- A second mount sees a new file after about 20 ms while another mount keeps committing: a mount waits `CATCH_UP_GAP` (20 ms, `src/client/shared.rs`) between pulls so a busy writer elsewhere does not make it pull on every commit. Archil's 1.2 ms is open and read only, not the wait to see the file.

## Throughput

| Workload                                                         | File system                                                         | Archil                                                      |
| ---------------------------------------------------------------- | ------------------------------------------------------------------- | ----------------------------------------------------------- |
| 1 GiB sequential write + fsync through FUSE                      | 70 MB/s                                                             | 194 MB/s (vs EFS benchmark), 620 MB/s highest seen per disk |
| 1 GiB sequential read on a fresh mount                           | 63 MB/s                                                             | 902 MB/s (vs Mountpoint), 1,197 MB/s cold (vs EFS)          |
| 1 GiB written over the wire in 4 MiB and 32 MiB commits          | 147 and 153 MiB/s, then 0.2 s until in the store                    |                                                             |
| 5 MB cold read after losing the data dir, from a `file://` store | 160 MB/s replaying a segment, 58 MB/s behind a checkpoint (one run) |                                                             |

The file system loses here by a wide margin. All reads and writes of a disk go through one server, and the mount reads ahead only 4 chunks. Work items BS-02 (server prefetch), BC-02 (read-ahead knob) and BC-03 (parallel connections) are where this gets better.

## Large trees

One run of `snapshot_and_branch_with_fifty_thousand_files`:

| Operation                              | File system                                                           |
| -------------------------------------- | --------------------------------------------------------------- |
| Write 50,000 small files in 50 commits | 0.34 s                                                          |
| Snapshot of the 50,000-file disk       | 4.4 ms p50; one of the 9 took 4.9 s, not looked into |
| Branch of it                           | 66 ms                                                           |
| First open of the branch               | 0.20 s                                                          |
| Full tree of 50,051 inodes to a client | 91 ms                                                           |

## Many mounts on one disk

`many_clients` connects 5,000 read-only protocol clients to one disk, each with its mount connection and its notification connection (10,000 connections), with `--max-connections` and `--max-disk-connections` raised. A writer commits 20 times; each client pulls when told and the time from the commit to its pull answered is one sample (100,000 samples).

|                                   | File system, median of 3 runs            | Archil        |
| --------------------------------- | ---------------------------------- | ------------- |
| Clients connected                 | 5,000 in 7 s (sequential connects) | up to 5,000   |
| Commit to visible on every client | p50 577 ms, p99 2.3 s              | not published |
| Server memory with 10,000 connections | 197 MiB peak, 13 MiB before: about 19 KiB a connection (one run, 2026-12-13) | not published |

The 5,000 client threads ran on the same 4 cores as the server, so this is an upper bound on what the server needs.

## Application workloads

`bench/workloads.sh` runs each workload three times on a mount of the file system and in a directory on the local disk of the same host, and writes a dated TSV with every run and the median. `npm ci` runs with a warm npm cache and `git clone` from a local mirror, so both time the file system, not the network. Times are until the command returns, not until the data is in the store.

Median of 3 runs. Archil's are medians of 3 from its Amazon EFS comparison (react repository, `create-next-app`).

| Workload | File system mount | Local disk, same host | Archil | Amazon EFS (Archil's run) |
| - | - | - | - | - |
| `git clone` of react from a local mirror | 25.3 s | 13.0 s | 9.8 s | 81.5 s |
| `git status` in it | 1.07 s | 0.78 s | 0.55 s | 2.6 s |
| `git checkout` of tag v15.0.0 | 1.55 s | 1.02 s | 1.06 s | 46.9 s |
| `npm ci`, Next.js app, 466 packages | 23.6 s | 31.6 s | 7.6 s (598 packages) | 86.3 s |
| `rm -rf node_modules` | 1.27 s | 0.90 s | 1.5 s | 83.3 s |
| SQLite, 10,000 transactions, `synchronous=full` | 237.6 s | 46.9 s | 23.9 s | 523 s |
| SQLite, 1,000,000 rows in one transaction | 3.3 s | 2.7 s | 11.0 s | 1.7 s |
| SQLite, 100,000 random point reads | 0.78 s | 1.03 s | 7.0 s | over 10 min |
| 1 GiB sequential write + fsync (`dd conv=fsync`) | 91 MB/s | 367 MB/s | 194 MB/s | 590 MB/s |
| 1 GiB sequential read, fresh mount / `O_DIRECT` | 119 MB/s | 421 MB/s | 1,197 MB/s | 1,020 MB/s |

Every run of this table is in [`bench/results/2026-12-13.tsv`](../bench/results/2026-12-13.tsv). What these show:

- The file system loses badly on SQLite with `synchronous=full`: each transaction waits for several fsyncs, and each fsync is a durable commit to the server (about 5 ms on this busy machine).
- Neither side is timed until durable. A mount keeps written data back (up to `--max-dirty-bytes`, 1 GiB) and commits it in the background, so its `npm ci` time does not include every commit. Why it came out faster than the local disk was not looked into.
- The read and write rows are where one server per disk shows most.

## Reproduce

```sh
cargo test --release --test bench -- --ignored --nocapture --test-threads 1
FILE_SYSTEM_TEST_STORE=s3://bucket/prefix cargo test --release --test bench -- --ignored --nocapture --test-threads 1  # against a real store
cargo build --release && bench/workloads.sh bench/results/$(date +%F).tsv
```

The FUSE benches skip themselves without `/dev/fuse`. `bench/workloads.sh` needs git, node and npm, python3, rsync and bc, and network once to fill `BENCH_CACHE` (default `~/.cache/file-system-bench`).

## Not measured yet

- The file system against Amazon EFS, S3 Files, JuiceFS or Mountpoint: none of them was set up.
- Across a network, and against an S3 store: every number above is one host and `file://`.
- fio random read and write IOPS: fio was not installed. `bench/workloads.sh` runs it when it is.
