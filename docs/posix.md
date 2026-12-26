# POSIX and application conformance

CI runs both suites on every push and pull request (`posix` job in `.github/workflows/ci.yml`) against a real `file-system mount` of a `file-system serve` on the same runner, and uploads `posix-results.tsv`. The job fails on any failure that is not in [`tests/posix/known-skips.tsv`](../tests/posix/known-skips.tsv).

Last run: 2026-12-13, Linux 7.0, pjdfstest commit `85a8aea`. The applications ran as a non-root user in an Ubuntu 24.04 container with PostgreSQL 16; pjdfstest ran as root on the host.

| Suite | Pass | Skip | Fail |
| - | - | - | - |
| pjdfstest, 238 test files | 134 | 104 | 0 |
| Applications, 6 checks | 6 | 0 | 0 |
| xfstests `-g quick`, 652 tests (2026-12-13, not in CI) | 143 | 487 | 22 |

## Run it

```sh
cargo build --release
tests/posix/apps.sh                       # as yourself
sudo env "PATH=$PATH" tests/posix/run.sh  # pjdfstest needs root
sudo tests/posix/overlay.sh               # overlayfs upper dir on a --xattrs mount, root
```

`FILE_SYSTEM` picks the binary (default `target/release/file-system`), `RESULTS` the result file (default `posix-results.tsv`, appended to), `PJDFSTEST_DIR` a built pjdfstest checkout. Each script starts its own server on a `file://` store in a temporary directory and mounts one disk.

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
| The file system makes no device nodes: `mknod` of a block or character device gets `EPERM`, as mounts are `nodev`. Every later step on that file fails too. FIFOs and Unix sockets work. | 33 (the block and character device loops in `chmod`, `chown`, `link`, `mkdir`, `mkfifo`, `mknod`, `open`, `rename`, `rmdir`, `symlink`, `unlink`, `utimensat`) | None planned: a device node on a shared disk would reach devices of whichever host mounts it. |

The other 71 skips are files pjdfstest runs no checks for on Linux or on FUSE: `chflags`, NFSv4 ACLs, FreeBSD-only cases, birth time. `run.sh` marks a file so when its whole output is pjdfstest's one-line early exit.

## xfstests

`tests/posix/xfstests.sh <file-system binary> <out dir> [check arguments]` runs xfstests (commit `7164121`) in a privileged debian container: `FSTYP=fuse`, `FUSE_SUBTYP=.file-system`, the test and scratch devices two disks of one `file-system serve`, mounted by `mount.fuse.file-system` with `--xattrs`. It is not in CI: the quick group took 20 minutes here and needed a hand to get past one hang (generic/478, below). Last run: 2026-12-13, Linux 7.0, 143 passed, 487 not run, 22 failed of the 652 tests of `-g quick`. After the run `mount.file-system` learned the atime options and `remount`, and generic/452 passed on its own.

Not run, mostly for what a FUSE file system cannot offer: reflink and dedupe (153), a block device for the scratch disk (81), `fpunch`, `fzero` and `fiemap` (40), encryption (23), quotas (23), `exchangerange` (16), shutdown (15), swapfiles (13), device nodes (10), fs-verity (10), `_scratch_mkfs_sized` (8).

| Cause | Tests | What fails |
| - | - | - |
| File handles: `open_by_handle_at` answers ESTALE | 426, 467, 477, 756, 777 | The mount exports no handles the kernel can open again. |
| OFD locks | 504 | FUSE locks are not in `/proc/locks`. 478 hung in this run (a closed descriptor kept its OFD lock, and a waiter ignored SIGKILL); it passes since 2026-12-19. |
| ACLs and setgid | 099, 319, 375, 444, 683 | Listings of default ACLs and inherited masks differ; setgid is not cleared by `chmod`, `setfacl` or `fallocate` as the kernel's own file systems clear it, and a subdirectory made by a non-member keeps it. |
| atime | 003 | strictatime and an atime moved by the first read; and the ctime changes after a remount. |
| Directory reads | 471 | Names added after `opendir` do not show after `rewinddir`. |
| Two mounts of one disk on one host | 732 | A rename on one mount is not seen at once through the other's cached names. |
| Sizes and offsets | 213, 525, 634, 706 | `fallocate` past the space left does not answer ENOSPC; a write at offset 2^63-2 fails; timestamps beyond year 2038 or before 1901 come back clamped; `SEEK_DATA` on a 1-byte file. |
| ioctls | 169, 633 | `FS_IOC_GETXATTR` is not served; idmapped mounts with setid binaries. |
