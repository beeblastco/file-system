# POSIX and application conformance

CI runs both suites on every push and pull request (`posix` job in `.github/workflows/ci.yml`) against a real `byeol mount` of a `byeol serve` on the same runner, and uploads `posix-results.tsv`. The job fails on any failure that is not in [`tests/posix/known-skips.tsv`](../tests/posix/known-skips.tsv).

Last run: 2026-12-13, Linux 7.0, pjdfstest commit `85a8aea`. The applications ran as a non-root user in an Ubuntu 24.04 container with PostgreSQL 16; pjdfstest ran as root on the host.

| Suite | Pass | Skip | Fail |
| - | - | - | - |
| pjdfstest, 238 test files | 134 | 104 | 0 |
| Applications, 6 checks | 6 | 0 | 0 |

## Run it

```sh
cargo build --release
tests/posix/apps.sh                       # as yourself
sudo env "PATH=$PATH" tests/posix/run.sh  # pjdfstest needs root
sudo tests/posix/overlay.sh               # overlayfs upper dir on a --xattrs mount, root
```

`BYEOL` picks the binary (default `target/release/byeol`), `RESULTS` the result file (default `posix-results.tsv`, appended to), `PJDFSTEST_DIR` a built pjdfstest checkout. Each script starts its own server on a `file://` store in a temporary directory and mounts one disk.

## Applications

All on one mount.

| Check | Result | What it does |
| - | - | - |
| `git_clone_status_commit` | pass | clone a 1,000-file repository, `git status` clean, commit, check out a tag and back, `git gc`, `git fsck --full` |
| `npm_ci` | pass | `npm ci` of express and typescript (69 packages), then load both and run `tsc` |
| `sqlite_one_mount` | pass | 4 processes insert 250 rows each in their own transactions, `synchronous=full`, in rollback-journal and WAL mode; `integrity_check` ok and 1,000 rows |
| `rsync_round_trip` | pass | `rsync -aH` a tree with a symlink, a hard link and modes in, compare by checksum, copy back out and `diff -r`; the hard link stays one inode |
| `tar_round_trip` | pass | `tar czf` onto the mount, extract on the mount, `diff -r`; tar from the mount back out, `diff -r` |
| `postgres_kill_mid_run` | pass | PostgreSQL 16: `initdb` and `pgbench -i -s 2` on the mount, SIGKILL the server during `pgbench`, restart, recovery must leave 200,000 accounts. Skipped when no PostgreSQL binaries are found (`PG_BIN`) |

## pjdfstest known failures

Every failure has one cause. The list of files is in `tests/posix/known-skips.tsv`.

| Cause | Files | Fix |
| - | - | - |
| Byeol makes no device nodes: `mknod` of a block or character device gets `EPERM`, as mounts are `nodev`. Every later step on that file fails too. FIFOs and Unix sockets work. | 33 (the block and character device loops in `chmod`, `chown`, `link`, `mkdir`, `mkfifo`, `mknod`, `open`, `rename`, `rmdir`, `symlink`, `unlink`, `utimensat`) | None planned: a device node on a shared disk would reach devices of whichever host mounts it. |

The other 71 skips are files pjdfstest runs no checks for on Linux or on FUSE: `chflags`, NFSv4 ACLs, FreeBSD-only cases, birth time. `run.sh` marks a file so when its whole output is pjdfstest's one-line early exit.

## Not run

- xfstests. Its `generic` group mounts the file system under test itself with `mount -t <type>`, which needs the `mount.byeol` helper of work item BP-02. Add it to this job once that helper exists.
