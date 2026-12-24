# Byeol

A shared POSIX filesystem for agent sandboxes, backed by object storage. One binary:

- `byeol serve` is the file server. It owns the file tree of every disk, answers mounts over its wire protocol and operators over an HTTP admin API, and keeps the data in an object store.
- `byeol mount` is the FUSE client.
- `byeol token` mints mount tokens.

## When the server says no

A mount tells a server that is away from one that refuses it.

- A server that does not answer is waited for: reads give up after 30 s, an fsync waits as long as it takes, and what was written is kept and sent once the server is back.
- A server that says no for 5 s, from one answer to a later one with none missing in between, fails what needs it: ENODEV when the workspace was deleted, EACCES when the token or the address is refused (30 s for a token that only expired, as the next one may be on its way). A read of the kernel's says EIO for both. New changes are refused as well, except for an expired token. What was answered before is kept and tried again every second, so a mount goes on by itself after an undelete once it has a new token. A write that waited because too much was unsent fails as well. `byeol status` says why under `refused`.
- A no for good (the session was revoked, the disk was purged or made again) drops what is held and names it. `byeol mount` in the foreground then unmounts and exits 1.
- Asked to end while the server says no, a mount ends at once, in use or not, names what it could not save and exits 1. With an expired token and a `--token-file` it waits for a new token instead while it holds changes: a second kind of end is SIGKILL.
- A mount and a server have to speak the same protocol revision (`PROTOCOL` in `src/proto.rs`), and the one that does not says which side to upgrade. A mount from before there were revisions (0.1) that lives through an upgrade of its server hears that its session is over: it names what it had not sent, answers programs with errors and has to be mounted again with the new version. So let mounts save what they hold before the server is upgraded.

### A full disk

- A write, create, append or truncate that takes more room than the disk's limits leave fails with EDQUOT when it is made. A mount knows what the disk holds from the server, at most a second late, plus its own changes. The server decides: its answer to a commit is the rule.
- What was answered and then does not fit, because others filled the disk or the limit went down, is dropped: the open file's fsync and close fail with EDQUOT, and so does the next fsync of it by anyone, once. `byeol status` names the file under `not_saved`, the log and `byeol session` name it too, and `byeol mount` exits 1 at the end. Everything else is saved, in the order it was made, and the mount goes on: the server takes each change by itself, and only where its names still lead to the files they led to when the program made it. A change that builds on a refused one is refused with it and hits no other file.
- A delete, a truncate and a write that takes no more room always work and are saved, also behind changes that do not fit.
- A file that was half sent keeps the part that fits. A file emptied and written again after its data was refused is saved again.
- A rename over another file, or an exchange with one, does not happen while the renamed file misses data: the old file stays, the new data's file is named, and the next fsync of the name fails once. A rename to a new name happens. Emptied and written again the file is whole.
- When the connection breaks before the server said what it took of such a queue, its files are named with the words that nobody knows whether they were saved.
- An append is dropped whole, never cut.
- Without inodes left a directory is refused with everything made in it, each named.
- Two mounts that fill the disk at once each keep what the server took first; a file whose fsync succeeded is there.
- With the kernel's writeback cache (a lone `byeol mount` without `--no-writeback-cache`) the kernel answers a write before the mount sees it. Within 64 MiB of the limit an empty file opened only to write goes past that cache; a write to any other hears of the limit at its fsync or close, and the file is named under `not_saved`.
- The mount's own cache can be full too: the write fails with ENOSPC, and what was answered before is kept. A server whose data dir is nearly full takes no commit from anyone: mounts keep what they hold and try again, as for a server that is away, and say so under `ship_error`.

## Commands to a running mount

`byeol status <mountpoint>` prints what the mount is doing as JSON: its lease, whether it is read-only and why, whether it lost changes, and its counters. `refused` is why the server does not take the mount now (the workspace was deleted, its token was revoked), `unsaved` names files with changes the server does not have yet, `not_saved` the latest files it had to give up while it went on, `ship_error` why the last try to save failed, and `frozen` says that the disk is immutable. It asks the server first, for at most a second (`checked` is false when no answer came), so a mount that was paused says at once that it lost its place. `byeol delegations <mountpoint>` lists the directories it changes alone. `byeol invalidate <mountpoint>` ships what it kept back, drops its cached file data and the kernel's, and in shared mode loads its table again. `byeol speed-test <mountpoint>` times 20 round trips to the server. `byeol update-token <mountpoint>` reads a new token from stdin and uses it from then on; a read-only token turns the mount read-only after it shipped what it kept back. A mount works under one session (`sub`) and disk for as long as it lives: a token of another one, from `--token-file` or `update-token`, is not used, because the server would take the mount for a new writer and drop what it had not shipped. The mount keeps its own token while that lives, says so in its log, and shows why under `token_refused` in `byeol status`. A mount answers these on a Unix socket in a directory only its user can enter (`$XDG_RUNTIME_DIR/byeol`, else `/tmp/byeol-<uid>`; beside the mount point for one that `byeol session` started). `byeol --version` prints the version. A token may carry `root` (a directory path, `byeol token <disk> <ttl> root=/dir` mints one): the mount then sees that directory as its root, and the server refuses every read, listing and change outside it, renames and links out included; the root's `..` leaves the mount. Confined, a removed file still open reads only what the mount cached. `BYEOL_TOKEN=<token> byeol revoke-self --server <host:port> [--tls [--ca <pem>]]` (or `--token-file`) ends the session (`sub`) of that mount token on its server, with no admin secret: its connections end within the 5 s grace and its tokens are refused from then on. It reaches no other session, and a token without a session cannot use it.

`byeol prefetch <mountpoint> [<path on the disk>]` reads every file under that path (the whole disk without one) into the mount's cache and answers how many files and bytes; those files then read without the server while the cache keeps them. The cache keeps at most `--max-cache-bytes` of file data that reached the server, dropping the least recently used files first; bytes not shipped yet always stay. Without the flag the limit is half the free space of `--cache-dir`'s filesystem, and on tmpfs also at most a quarter of the cgroup's memory limit. `--read-ahead <bytes>` sets how far ahead a file read in order is fetched at most (default 64 MiB, 0 for only what each read touches): the window starts at 4 MiB and doubles while reads go on in order, and is fetched in the background while the kernel reads what is cached. `--connections <n>` (1 to 16, default 1) opens n - 1 more connections that only read file data (a `Reader` frame instead of `Hello`: no lease, not listed as a mount, each counts against `--max-disk-connections`); read-ahead fetches go over them side by side. A file keeps its atime: utimensat sets it, and a read that reaches the mount moves it as relatime does (when it is not after the mtime or ctime, or a day old), shipped with the mount's next batch about once a second, so reads never commit one by one and never change the ctime or the file's version. Other mounts see a read's atime with the next change to the file. Reads the kernel answers from its page cache do not reach the mount and leave it; a read-only mount never moves it. O_APPEND is atomic across mounts: a shared mount ships appends, which the server puts at the end of the file as it has it then, so appends from several mounts never overwrite each other. A mount that started as the only writer uses the kernel's writeback cache, which turns appends into plain writes; start it with `--no-writeback-cache` when other mounts will append to the same files (each write then costs a round trip into the mount, about 13 µs instead of 1.2 µs). An open sees what another mount renamed over or removed at once, as NFS's close-to-open does: when the kernel opens a file another mount removed by a name it still caches, the mount answers ESTALE and the kernel looks the name up again. Every open asks the mount for that, about 4 µs. FIFOs and Unix sockets work on a mount: the disk keeps their names and owners, and what passes through them stays on one host; a plain disk keeps them out of its bucket, S3 does not list them, and a tar export leaves sockets out. Device nodes are refused with EPERM, as mounts are `nodev`, except an overlayfs whiteout (a character device 0/0). `renameat2` takes `RENAME_NOREPLACE`, `RENAME_EXCHANGE` and `RENAME_WHITEOUT`. `fallocate` grows a file with zeros, or with `FALLOC_FL_KEEP_SIZE` changes nothing; other modes answer EOPNOTSUPP. A file made in a setgid directory takes its group, and a directory made there its setgid bit too. `--xattrs` turns on extended attributes: `user.*`, `trusted.*` (root only), `security.*`, and POSIX ACLs (`system.posix_acl_access` and `_default`), which the kernel enforces and a new file or directory inherits from its directory's default ACL. They are off by default, as Archil's `--enable-xattrs` is, because with them the kernel asks the mount for `security.capability` on every write. The disk keeps them, up to 64 KiB per inode, in its checkpoints and log (checkpoint format 10), never in a plain disk's bucket; a diff lists their change as `xattrs`. A mount with `--xattrs` serves as the upper and work dir of a kernel overlayfs mounted by root (`tests/posix/overlay.sh`). fcntl and flock locks hold across mounts: the server keeps them in memory (a restart forgets them) and grants one only when no lock of another owner, on any mount, is in the way. Giving a lock up or turning it into a read lock first has the kernel write back what it holds (syncfs) and ships what the mount kept back; a mount that takes a lock first catches up with what others committed. flock locks the whole file and so also conflicts with fcntl locks on it, which Linux keeps apart. Open file description locks (`F_OFD_SETLK`) belong to the open file and go when its last descriptor closes. A lock that waits (`F_SETLKW`, `F_OFD_SETLKW`, a blocking flock) answers EINTR within about 50 ms of its thread getting a signal, so a killed waiter ends, and it stops asking the server. A mount's locks go when it unmounts, and 5 s after its connection ended unless it comes back. SQLite runs on several mounts at once in rollback-journal mode, on mounts without the writeback cache (`--no-writeback-cache`); WAL keeps its index in shared memory, which mounts do not share, so a WAL database is for one mount at a time.

### A mount in a sandbox

`byeol session up|flush|status|down|exec` starts, saves and ends a mount for a program that runs sandboxes. Each command knows whether the mount is up, cut off, frozen or dead and whether writes were lost, says so in its exit code, and never ends a mount that could still save. See [docs/session.md](docs/session.md).

### A mount that lost its place

A mount that is silent for 5 s while another writer wants the disk, such as one in a paused sandbox, loses its place. If it held nothing back it joins again by itself. If it did, those changes are dropped and listed in its log, and it stays read-only until the disk is mounted again: writes answer EROFS, fsync answers EIO, and `byeol status` says `"lost": true` from then on, with or without a server. That is on purpose, as whoever wrote those changes was told they were taken. So whatever keeps a mount for others (a wrapper, a sandbox's start script) has to look at `lost`, before each command it runs or after each resume, then unmount, mount again and tell its user that the latest writes were lost:

```sh
if byeol status /mnt/disk | grep -q '"lost": true'; then
  fusermount3 -u /mnt/disk || fusermount3 -uz /mnt/disk   # the mount exits with 1 and says what it dropped
  byeol mount --server "$SERVER" /mnt/disk &
fi
```

### Edits that lose nobody's change

An editor that reads a file, writes the new content beside it and renames that over it loses whatever another mount or the file API wrote in between. Two commands close that gap, from a shell or any script:

```sh
v=$(byeol file-version notes.md) || exit 1      # before reading it
sed 's/old/new/' notes.md >.notes.md.new
byeol replace --if-version "$v" .notes.md.new notes.md   # 0 replaced, 3 changed meanwhile, 1 anything else
```

- `byeol file-version <file>` ships what the mount and the kernel hold of its changes, has every other mount that may write ship what it holds, catches up, and prints the file's version, `<inode>-<ctime>`: the one the file API answers in `x-byeol-version` and takes as `if_version`. What is read after it is that version or a later one.
- `byeol replace --if-version <version> <new file> <file>` renames the new file over the other only while that still has the version. The server checks it in the commit, so a write, append, rename, mode change or delete by another mount, the API or this mount itself refuses it: exit code 3, nothing replaced, the new file still there. Exit code 0 means the server has it durably. A symlink stands for the file it names.
- A mount answers a write before it sends it, so before a replace is committed the server has every other mount send what it holds and keep back the answer to any write to that file until the replace is done. A write that returned before the replace is in the version it checks, or refuses it; one that returns after it was made to the file that went, as on a local disk. The same holds for every file API call with `if_version` and an S3 PutObject with `If-Match`. A GET does not wait for mounts: a conditional write made on what it answered is refused when a mount held more. A disk with one mount pays nothing for this; with more, an edit takes one more round trip to the slowest of them. What it cannot see: a write that another mount's kernel answered from its writeback cache, or made through a shared `mmap`, after that mount was asked (use `--no-writeback-cache` on mounts whose files others edit).
- A mount that is connected and does not answer for 5 s fails the edit with "try again" (exit code 1, 503 from the file API): nothing is replaced and nothing the mount holds is lost. That goes on until it answers or its connection ends (`--idle-secs`, 120 s, and 5 s more). A mount that is heard from but owes the server what it holds for 120 s without sending any of it loses its place too, as after `leases/release`: it lists what it could not send, turns read-only, and its fsyncs say EIO. One that keeps sending, however slowly, keeps its place, and edits wait for it. A mount that comes back after that and still holds writes to a file replaced meanwhile gets EIO from fsync and close of it, and says which file in its log. The server remembers the last 4,096 such files, until it restarts.
- Both files are named by path and must be on the same mount. The commands reach the mount through the files (`ioctl`), not its socket, so any user, container or mount namespace that may read both files and rename in the directory may use them. No lock is needed.

## Install

Each release has a `.deb`, `.rpm` and `.apk` per arch (x86_64, aarch64), a static musl binary, `SHA256SUMS` and `install.sh`. Every file has a GitHub build provenance attestation. The packages need `fuse3` and `ca-certificates` and pull them in.

`install.sh` holds the release's version and the SHA-256 of every file, and refuses a download whose hash differs. It picks apt, dnf, microdnf, yum, zypper or apk, or installs the static binary in `/usr/local/bin` (`BYEOL_STATIC=1` forces that). Check the script itself before running it:

```sh
curl -fsSLO https://github.com/beeblastco/byeol/releases/download/v0.2.0/install.sh
gh attestation verify install.sh --repo beeblastco/byeol
sh install.sh
```

The packages and `install.sh` also install `mount.byeol`, so a disk mounts from fstab or with `mount -t byeol`, and the systemd unit `byeol-mount@.service`: see [docs/platforms/linux.md](docs/platforms/linux.md) for both, IPv6 included, and [docs/platforms/containers.md](docs/platforms/containers.md) for Docker Compose and sandbox platforms. `--fsname <name>` sets the source `/proc/mounts` shows (`byeol` by default; `mount.byeol` passes its first argument).

Running a newer release's `install.sh` upgrades. `packaging/test.sh` installs each package in debian:stable, AL2023 minimal and alpine, runs `install.sh` in ubuntu and AL2023 minimal, and does a mount round trip in each; the release workflow runs it before publishing.

## Running `byeol serve` in production

```sh
BYEOL_TOKEN_SECRET=... BYEOL_ADMIN_SECRET=... byeol serve \
  --listen 0.0.0.0:7070 --admin 127.0.0.1:7071 \
  --data-dir /var/lib/byeol --store s3://bucket/prefix \
  --tls-cert /etc/byeol/tls.crt --tls-key /etc/byeol/tls.key
```

Both secrets are at least 32 bytes. While rotating the token secret, put the old one in `BYEOL_TOKEN_SECRET_PREVIOUS`. Store credentials, region and endpoint come from the provider's usual environment variables (`AWS_*` for `s3://`, `GOOGLE_*` for `gs://`).

### Why the requirements below

The server acknowledges a commit once it is durable in its data dir, and uploads it to the store after, within `--upload-delay-ms`. The log in the data dir is zeroed ahead of its records, so the fdatasync behind an fsync flushes the record alone and not a new file size (on ext4 about 0.5 ms instead of 1 ms); recovery stops at the first record whose check fails, which the zeros always do. A plain disk (a workspace in the customer's own bucket) keeps its whole log in the data dir and mirrors files to the bucket seconds later.

A managed disk can ask for more: `"ack": "store"` in `PUT /v1/disks/{id}` or `PATCH /v1/disks/{id}` acknowledges a durable commit (an fsync, a file API write) only once its log segment is in the store. The uploader puts what the log holds at once, so one put answers every fsync that queued behind it; with S3 that is multi-AZ durable before the fsync returns. Losing the server's data dir then loses no acknowledged write, and a standby server with an empty data dir takes the disk over from the store alone: it opens the disk, which claims it. Every segment is put on the condition that no object has its name, and the server reads the owner record after the put: a server that lost the disk acknowledges nothing more, and two servers never both acknowledge a commit at one seq (`formal/Byeol/StoreAck.lean`). The cost is a PUT and a GET per fsync (see `docs/limits.md`). A store that does not take the put within 30 s answers the fsync with EIO; the commit still goes to the store later. The disk status shows `"ack"`; a branch starts with the local ack. A plain disk refuses `ack: store` (400 at create, 409 on a change). Ownership of a disk moves to whichever server opens it last: the previous server notices at its next upload and stops, and what it acknowledged but had not uploaded is lost. A `file://` store has no conditional put, so there two servers can both believe they own a disk.

### Requirements

- One server per store prefix: exactly one replica, never two processes on the same `--store`.
- The data dir on a persistent volume that survives restarts and rescheduling. Not tmpfs, not an `emptyDir`.
- Updates stop the old server before the new one starts. In Kubernetes use a Deployment with `replicas: 1` and `strategy: Recreate`, or a StatefulSet with one replica. Keep `terminationGracePeriodSeconds` at 30 or more: on SIGTERM the server spends up to 20 s pushing what is left to the store.
- TLS on any port reachable from outside the host. `--tls-cert` and `--tls-key` cover both the mount port and the admin port. Mounts then connect with `byeol mount --tls` (and `--ca` for a private CA). Without TLS, mount tokens, the admin secret and file data travel in the clear.
- The admin port is for the operator only: bind it to a private address.
- Admin calls wait for each other only when they are about the same disk. Listing a customer's bucket is capped: `--max-listed-objects` (default 1,000,000) objects the disk does not know yet, else 413, and for a call that waits for it `--listing-secs` (default 600), else 504. A create goes on when its caller hangs up; asked again it waits for that.
- `GET /v1/disks?prefix=<text>` lists the disks whose id starts with it. `&usage=1` adds `usage`: per disk `bytes`, `owned_bytes`, `shared_bytes` and `inodes`, trashed disks included, without opening one. An open disk answers as it is now, another as it was when it closed; after a server crash that may be as old as its last checkpoint, and a disk never measured is left out.
- `GET /v1/disks/{id}/files?path=/dir&recursive=1` lists everything below a directory, each entry with its `path`, a directory before what is in it. `limit` (1 to 10,000, default 1,000) and `cursor` page through it: `next_cursor` is null on the last page. `at=<checkpoint>` lists one state whatever changes between pages.
- `DELETE /v1/disks/{id}/file?path=/dir&recursive=1` deletes a directory with everything in it and answers `deleted`, how many entries went. Up to 10,000 go in one commit; a larger tree goes from its leaves up in several. It takes no `if_version`.
- `--max-snapshots <n>` caps the named checkpoints of one disk: one more is refused with 507, also one a restore would save. Off (0) by default. The disk status has `checkpoint_bytes`, the stored bytes that only checkpoints still read, once a garbage collection measured it.
- File locks: a read-only mount takes no write lock (EROFS), and one mount holds at most 10,000 locks and one disk 100,000 (ENOLCK).
- The admin port lists the mounts of a disk at `/v1/disks/{id}/clients` and its leases at `/v1/disks/{id}/leases`; `POST /v1/disks/{id}/leases/release` with `{"client": "..."}` takes the leases of a stuck writer away: a writer that kept changes back drops them, lists them and turns read-only; one that kept nothing back joins again.
- `byeol mount --exclusive` holds the disk alone, as Archil's default mount does: it gets the whole lease only when no other mount writes (else it is refused), it is never recalled, a writable mount made meanwhile joins read-only and says so in `byeol status`, and file API writes are refused (409; S3 answers `SlowDown`). It holds the disk until it unmounts, has been gone for 5 s, or an operator releases it. `--exclusive --force` first takes the place of every other writer, as `leases/release` does: a writer that kept changes back drops them, lists them and turns read-only, and its fsyncs answer EIO. A reconnect never forces. Without either flag mounts share the disk as before.
- `GET /v1/disks/{id}/delegations` lists the directories mounts change alone (`dir`, `path`, `holder`, `recalled`) and the mount that holds the disk exclusively (`exclusive`). `DELETE /v1/disks/{id}/delegations?path=/dir` takes one back: its holder ships what it made inside and gives it up, as for a change from another mount, and the call answers 204 once it has (or the holder was silent for 5 s), 503 after 45 s, 404 when nobody holds one there. `&force=1` takes the holder's place at once instead, as `leases/release` does.
- `POST /v1/disks/{id}/grep` searches a disk next to its data, with no mount: `{"directory": "/src", "pattern": "fn main", "recursive": true}`, plus `ignore_case`, `multiline`, `globs` (ripgrep `-g`, `!` excludes), `types` and `types_not` (ripgrep type names), `context_before`/`context_after` (0 to 10), `max_results` (1 to 10,000, default 1,000), `max_duration_seconds` (1 to 30) and `concurrency` (up to 100, at most 16 files at once). The answer lists `matches` (path, line, `end_line` in multiline mode, text), context `groups`, `stopped_reason` (`completed`, `max_results`, `deadline`, `incomplete`) and counts and timings. Binary files are skipped, as ripgrep does.
- `POST /v1/disks/{id}/prefetch` with `{"ranges": [{"path": "/model.bin", "offset": 0, "length": 1048576}]}` (up to 1,000 ranges; `offset` 0 and `length` to the end of the file when left out) brings those bytes into the server's read cache without a mount, and answers per range `found`, `bytes_requested`, `bytes_warmed` and `error` (`retry` when the store did not give everything, `failed` for a path that is not a file). The read cache under `--data-dir` holds copies of stored segments and, for a plain disk, 1 MiB blocks of its bucket objects keyed by object, etag and place, all under one size cap, least recently used out first.
- `GET /v1/disks/{id}` shows what the disk refuses under `"revoked"`: `{"before": <tokens issued before this Unix second>, "subs": [<revoked sessions>], "revoked_at": {<session>: <Unix second>}}`, for a front end that checks tokens of the disk itself. The answer of a `PUT /v1/disks/{id}` leaves it out, as the list can be long. A mount token may live at most `--max-token-life` seconds (`exp - iat`, default 86,400); a longer one is refused. A revoked session is dropped from the list once that long, the 60 s a token may be stamped ahead and the 5 s grace have passed since its revocation: every token issued for it before then has expired.
- The admin port serves Prometheus text at `/metrics`, behind the same bearer secret: per open disk its bytes, inodes, writers, connections, commits, fsync latency and upload backlog, and the server's connections, open disks and data dir free space.
- `s3://` or `gs://` for the store. `file://` is for tests and single-machine setups.
- A plain disk's bucket must be on a public endpoint: loopback, private and link-local addresses are refused at every connect unless the server runs with `--allow-private-endpoints`. A `file://` bucket needs `--allow-file-plain`.

### Plain disks

A plain disk keeps each file as an ordinary object at its path in a bucket of its own: `PUT /v1/disks/{id}` with `{"plain": {"store": ..., "credentials": {...}}}`.

- `s3://bucket/prefix` with `access_key_id`, `secret_access_key` and an optional `session_token`: AWS, or any S3-compatible store with `endpoint` (R2, MinIO, Wasabi, Backblaze B2, DigitalOcean Spaces, Tigris), path-style. GCS by HMAC keys is `s3://` with `endpoint` `https://storage.googleapis.com`. Without `region` the server asks the bucket for its region at create (`x-amz-bucket-region`) and keeps it as `bucket_region`; a store that names none is signed for `us-east-1`.
- `gs://bucket/prefix` with `service_account_key` (the JSON key), on GCS's own API.
- `az://account/container/prefix` with `account_key`, or `tenant_id`, `client_id` and `client_secret`. `endpoint` replaces `https://<account>.blob.core.windows.net`.
- `"anonymous": true` and no credentials reads a public bucket. The disk is read-only: every mount of it is, whatever its token says, every change answers EROFS (403 on the admin API), and the server only lists the bucket.
- `exclude` lists key prefixes below the store that belong to someone else, such as `chat/k1/`: the disk neither shows nor changes anything there, and a change into one answers EACCES (403). While there is one, no mount works ahead of the server, as only the server knows the list. `exclude_patterns` (up to 16) says the same by name, for folders nobody has listed yet: `*/tmp-[0-9a-f]{8}/` leaves out every directory of that name one level down, and all below it. A pattern is one name after another, each ending in `/`. In a name `*` stands for any characters or none, `[a-f0-9_]` for one of a set (letters, digits, `_`, `.`, and `-` at the end), `{8}` for eight of the set or character before it, and anything else for itself; the whole name has to match. A pattern that says anything else, or could match no name, is refused with 400. It counts from the disk's own root, so a disk on such a folder shows it, and leaves out only what matches inside it.
  - It holds from the create on: at the first listing, at every later one, for every change of a mount, the file API and S3, and after a restart. Mounts are told the patterns and refuse such a change themselves, so they work ahead as on any disk: whoever may mount the disk can read its patterns, so put no secret in one.
  - What is left out stays in the bucket and is never deleted there. The status names the folders with keys that only a pattern left out of the latest listing under `plain.hidden` (sorted, each ending in `/`, at most 1,000) and counts them in `plain.hidden_count`.
  - `POST /v1/disks/{id}/exclude` with `{"add": [...], "remove": [...], "add_patterns": [...], "remove_patterns": [...]}`, each optional, changes both lists in one step and answers `{"exclude": [...], "exclude_patterns": [...]}`. What it hides is gone from the disk when it answers, in one step: folders, links, pipes and all, and a folder left empty by that. Mounts send what they hold first and writes wait meanwhile, at most 5 s. It answers 503 when a file below is not in the bucket by then: ask again. It answers 409 for a file that can never be in the bucket (see below), which would be nowhere: rename or remove it first. A write into a hidden file fails with EACCES, and one that a mount had answered and not sent is named as lost. After a crash a disk that has the rule shows nothing of what it hides. A `PUT` of the disk replaces `exclude` with what it says, and `exclude_patterns` only when it has some.
- Only `s3://` keeps empty directories, as `dir/` objects. A zero-byte `dir/` placeholder that `gs://` or `az://` lists above other keys is skipped. Symlinks are objects with the metadata `byeol-symlink: 1` on every scheme but `file://`.
- Files over 64 MiB go up in parts of 16 MiB, larger for files over 156 GiB so 10,000 parts reach S3's 5 TiB, with at most 64 MiB of parts (or one part) in memory per upload. The object appears only when the last part is in; a failed upload is aborted. A crash mid-upload leaves the parts in the bucket: add a lifecycle rule that aborts incomplete multipart uploads after a day. Reads of bucket bytes are ranged, 1 MiB blocks.
- A name that cannot be an object key (not UTF-8, a control character, a key over 1,024 bytes) stays on the disk and out of the bucket; a bucket key the tree cannot take (below a key that is a file, an empty or `.` segment) stays in the bucket and out of the disk. The disk status lists both under `plain.not_mirrored` and `plain.not_imported` (`key`, `reason`, at most 1,000 each, with `not_mirrored_count` and `not_imported_count`).
- Another tool may write the bucket too. An upload replaces, and a delete removes, only the object the server last saw at the key; when it finds another one it lists the bucket and starts over. When a file changed on the disk and its object in the bucket, the newer change, by the file's ctime and the object's `Last-Modified`, takes the name, and the other is kept beside it, on the disk and then in the bucket, as `<name>.conflict-<UTC time of that change>`; the server's log names both. An empty file or object is not kept. A file deleted on the disk whose object changed since comes back.
  - On AWS S3, R2, GCS and Azure a PUT carries the condition itself, so nothing can come in between. On any other S3-compatible store, for files over 64 MiB, for renames made with a copy inside the bucket and for deletes, the server asks with a HEAD just before: a change another tool makes between that HEAD and the write (one request; for a large file its last part too) is overwritten. The bucket's versioning keeps such an object.
  - A file that still read some of its bytes from an object that was replaced has lost them, as an append to a file never read whole can: it steps aside whatever the times say, those bytes read as EIO, it stays out of the bucket, and the status lists it under `not_mirrored`.
  - After a server crash in the middle of an upload, an object at that key is taken for that upload.
- The disk status shows the keys under `plain.credentials`: `valid`, `missing`, `expired`, or `rejected` while the bucket answers 401 or 403 to its latest request. A rejected key is still tried. `GET /v1/disks/{id}/file` answers 502 before any byte when the bucket has to give some and the keys are missing or expired, or it refuses the first of them; what the server's read cache holds still reads. S3 answers 503 for missing and expired keys.
- `POST /v1/disks/{id}/relist` lists the bucket now, brings what changed there in, and answers the disk status (409 for a disk that is not plain).

### Importing an existing bucket

A managed disk can start from what a bucket prefix already holds, the way Archil adds a disk over an existing bucket: `PUT /v1/disks/{id}` with `{"import": {"store": ..., "credentials": {...}}}`, the same fields as `plain`. `exclude` leaves key prefixes such as `chat/k1/` out, and `exclude_patterns` folders by name, as on a plain disk: they are not listed, copied, counted or deleted. `import.hidden` and `import.hidden_count` name what the patterns left out. The disk keeps its files in Byeol's own format; the bucket is only the source.

- The create lists the prefix and commits every object as a file (names, sizes, mtimes, empty `dir/` objects and symlinks as for a plain disk) before it answers, so the files show at once. A file reads its bytes from its object, by 1 MiB ranges through the read cache, on the condition that the object still has the etag listed. An object listed without an etag is left out, under `import.not_imported`. New writes go to the disk as for any managed disk.
- A create whose listing failed or went over a cap leaves the disk in state `listing`: the same `PUT` lists again, and may name another `exclude` or other `exclude_patterns`. Once a listing is taken in, those of a later `PUT` are ignored. Only a server that stopped while it committed the listing leaves a disk that has to be purged and made again (409).
- A copier then puts each listed object whole into the server's store (`disks/<id>/import/obj/`, multipart above 16 MiB) with the SHA-256 of what it read (`import/sum/`), 8 at a time. A copied file reads from there; once every file is copied the import is `complete` and the disk no longer reads the bucket, nor needs its credentials. The disk stays open while the copy is under way. Credentials live in memory as for a plain disk: after a restart the copy waits until `PUT /v1/disks/{id}/credentials` sends them again.
- `GET /v1/disks/{id}` shows `import`: `state` (`listing`, `copying`, `complete`), `files` and `bytes` listed, `files_done` and `bytes_done`, `errors` with `error_count`, `not_imported`, `credentials`, and `verified_at` and `source_deleted` once those happened.
- Changes in the bucket after the listing are ignored: new keys never show, and the disk keeps the files as listed. An object changed or removed before its copy cannot be read any more: its file reads EIO, it is listed in `errors`, and the import does not complete.
- Snapshots and branches taken during the import read the files they hold through the disk the import belongs to, from the copy once it is made, so they keep reading after the bucket's objects are gone. A branch reads a file not copied yet only while that disk is open with credentials.
- `POST /v1/disks/{id}/import/verify` (409 until `complete`) checks every listed file: its checksum is recorded for the etag listed, its copy hashes to that checksum, and the bucket still holds the object with that etag and size. It answers `verified`, `matched`, `mismatched` (key and reason, at most 1,000) and `mismatched_count`.
- `POST /v1/disks/{id}/import/delete-source` deletes the listed objects from the bucket, and nothing else under the prefix (`dir/` objects and symlink objects stay). It runs the verification first and refuses with 409 and the report unless every file matches; Byeol never deletes them otherwise. It answers `deleted`, and may be asked again after a delete that stopped half way. A write to one of those keys between its verification and its delete is lost with it: stop writers to the prefix first.

At startup `byeol serve` prints a warning when the store is `file://` and when the data dir is on tmpfs or ramfs.

### Checkpoints, diffs and export

- `GET /v1/disks/{id}/file?path=...&at=<checkpoint>` and `GET /v1/disks/{id}/files?path=...&at=<checkpoint>` read and list a file as a checkpoint holds it; `at=head` or no `at` is the live disk. An unknown checkpoint answers 404, a disk in its own bucket 409.
- `GET /v1/disks/{id}/diff?from=<checkpoint>&to=<checkpoint or head>` lists what differs, sorted by path. Each entry has `path`, `change` (`added`, `changed`, `removed`, `renamed`), `kind`, `old` and `new` (`mode`, `size`, a symlink's `target`), `changed` (`data`, `metadata` or both) and, for a rename, `from`. An inode removed at one path and added at another is one `renamed` entry. `path=/dir` keeps what is at or under it. `max_keys` (1 to 10,000) and `cursor` page through it: an answer with more after it has `next_cursor`. Without `max_keys` one answer holds up to 100,000 entries and says `truncated`.
- `format=patch` answers the same page as a patch in git's format that `git apply` takes: content changes, new and removed files, renames (`similarity index 100%` when only the path moved) and the owner execute bit. Directories, owners and other mode bits are left out, and a file over 64 MiB or with a NUL byte shows as binary, as git shows one. The next page's cursor is in the `x-byeol-next-cursor` header.
- A branch shares the parent's file data until it changes it. `GET /v1/disks/{id}` shows `bytes` (the sum of the file sizes), `owned_bytes` (file data in the disk's own segments, or its bucket for a plain disk: what it added to the store) and `shared_bytes` (file data it still reads from the segments of the disk it branched from, which that disk owns). A branch of a 1 GiB disk that overwrote 1 MiB owns 1 MiB and shares 1023 MiB; the parent owns its 1 GiB. Summing `owned_bytes` over disks counts shared data once. Data a parent removed or overwrote after the branch is no longer in any disk's `owned_bytes`, though the branch's `shared_bytes` keeps it in the store; holes count in neither.
- `GET /v1/disks/{id}` and the change feed show the disk's `identity`. A disk made again under the same id has another: an index built from the old one starts over.
- `GET /v1/disks/{id}/changes?since=<seq>[&limit=<n>]` is a change feed for a caller that keeps an index of a disk (search, sync): the paths the commits after `since` created, changed and removed, each with `path`, `change` (`created`, `changed`, `removed`), `kind` and, for a path that is there, `version` as it is now. A directory whose entries changed is `changed`; a removed or renamed-away directory took everything under its old path with it. It answers about `limit` paths (1 to 10,000, default 1,000) and `to`, the seq to pass as `since` next, with `more` while commits after `to` wait; `head_seq` is the disk's head. The server keeps the last 4,096 commits in memory (fewer when they touched over a million inodes): for an older `since`, after a restart or a restore, it answers 410 with `oldest`, and the caller walks the disk again (`files`, or `archive`) and goes on from `head_seq`. A `since` after the head is 400.
- `GET /v1/disks/{id}/archive[?at=<checkpoint>][&prefix=/dir]` streams the disk, or the directory at `prefix`, as a tar archive: directories, files and symlinks with their mode, owner, mtime and target, paths relative to the disk's root, long paths and large sizes in pax headers. A live export is the disk at one seq.

### Access beyond the token

- `PATCH /v1/disks/{id}` with `{"immutable": true}` makes a disk immutable: every writer ships what it holds first, then loses its lease, and every change from a mount (EROFS, when it is made), the file API (403) or S3 (`AccessDenied`) is refused. Snapshots and reads go on. `{"immutable": false}` lets changes in again, within about a second also from mounts that were there before or were made meanwhile. The flag is kept in the disk's store and survives restarts; the disk status shows `"immutable": true`.
- `PUT /v1/disks/{id}/network` with `{"allowed_ips": ["10.0.0.0/8", "192.168.1.7"]}` (at most 100, empty allows any) lets mounts in only from those networks. A live mount outside a new list ends at once. A token with the claim `anywhere` mounts from any address: Broods mints those for its sandboxes, whose addresses their provider picks. `GET /v1/disks/{id}/network` answers the list.
- A token with the claim `once` (and a session `sub`) mounts once: the first mount that uses it takes the session, durably in the disk's store before it gets in, and from then on only that mount's connections (reconnects, readers, notifications) get in with it, also after a restart. The server keeps the session id, never the token. The disk status lists `consumed` sessions with their mount and time until their token expires. `byeol token <disk> <ttl> sub=<id> once` mints one; `anywhere` adds that claim.
- A mount says its protocol revision and its version in its first frame. `--min-client-version x.y.z` refuses older clients with a message to upgrade; `--warn-client-version x.y.z` lets them in and the mount prints a warning that its version is deprecated.
- Without `--ca`, `byeol mount --tls` trusts the system's certificates (`SSL_CERT_FILE` and `SSL_CERT_DIR` when set), and the built-in Mozilla roots only when the system has none.

### Workload identity mounts

A disk can trust workload identities, so a mount needs no Byeol token: `PUT /v1/disks/{id}/principals` with `{"principals": [...]}` (at most 100, replacing the list; `GET` answers it). It is kept in the disk's store with the allowlist and survives restarts. A trusted identity gets the claims of a mount token for that disk: read-only unless its principal says `"write": true`, no session, and the address allowlist, immutability and a revocation by issue time (`before`) apply as for tokens. It reaches no other disk.

- `{"type": "oidc", "issuer": "https://...", "audience": "byeol", "subject": "system:serviceaccount:ns:agent", "jwks": {"keys": [...]}, "write": true}` trusts ID tokens with that `iss`, `sub` and an `aud` that holds `audience`, signed RS256 or ES256 by one of the keys (the issuer's JWKS as its `jwks_uri` serves it; send them again when the issuer rotates its keys). The token must not have expired; the connection ends 5 s after its `exp`. `byeol mount --disk <id> --oidc-token-file <path>` reads the token from the file on every connect, so a Kubernetes projected service account token or a GitHub Actions ID token written there keeps working as it is renewed.
- `{"type": "aws", "arn": "arn:aws:iam::<account>:role/<name>", "write": true}` trusts every session of that IAM role (or an IAM user by its ARN). `byeol mount --disk <id> --aws-iam` signs an STS `GetCallerIdentity` request with the keys in `AWS_ACCESS_KEY_ID`, `AWS_SECRET_ACCESS_KEY` and `AWS_SESSION_TOKEN`, for STS in `AWS_REGION`, with the disk id in the signed header `x-byeol-disk`. The server checks that the request names the disk, was signed within 5 minutes, and goes to an STS host, sends it to STS (`--sts-endpoint <url>` replaces STS, for tests) and matches the ARN STS answers. The connection lives an hour; the mount signs again when it reconnects.

### Encryption at rest

Byeol does not encrypt data itself. It keeps data in three places, and each is encrypted by what holds it:

- The store. S3 and GCS encrypt every object. Byeol sends no encryption header by default, so the bucket's default encryption applies, SSE-KMS included. `--sse-kms-key <key id, alias or ARN>` makes every put to an `s3://` store ask for SSE-KMS with that key, whatever the bucket default is. The server's role then needs `kms:GenerateDataKey` (to write) and `kms:Decrypt` (to read) on the key. For GCS, set a customer-managed key as the bucket's default key.
- The data dir. It holds commits not yet uploaded, the segment cache, and the whole log of every plain disk. Put it on an encrypted volume: an encrypted EBS volume or StorageClass, or LUKS.
- The mount cache. `byeol mount --cache-dir` holds the file data the mount has read or written. Put it on an encrypted disk too.

A plain disk writes to the customer's bucket with no encryption header, so that bucket's default encryption applies. When that default is an SSE-KMS key, the credentials given for the bucket need `kms:GenerateDataKey` and `kms:Decrypt` on it.

### S3-compatible endpoint

`--s3-listen <addr>` serves every disk as an S3 bucket named by its id, over the same TLS certificate as the other ports (plaintext only on loopback or with `--insecure`). Path-style requests always work; with `--s3-domain <name>`, `<disk>.<name>` is a virtual-hosted request for that disk. The protocol layer is the [s3s](https://github.com/s3s-project/s3s) crate (SigV4 headers, presigned URLs, aws-chunked bodies with checksum trailers), which needs rustc 1.92 or newer.

Keys are per disk and made through the admin API:

- `POST /v1/disks/{id}/s3-keys` with `{"read_only": true, "ttl_secs": 86400}` (both optional; no expiry by default, at most a year) answers `access_key_id` and `secret_access_key`. The secret is shown this once: the server stores no secret and derives it again from the key id, as the HMAC of the id under the token secret. A key made under a token secret stops working once that secret is neither `BYEOL_TOKEN_SECRET` nor `BYEOL_TOKEN_SECRET_PREVIOUS`.
- `DELETE /v1/disks/{id}/s3-keys/{access_key_id}` revokes a key for good: its session (`session` in the create answer) joins the disk's revoked sessions. A `POST /v1/disks/{id}/revoke` with `before` also ends the keys made before then, and deleting a disk ends its keys, after an undelete too.
- A key reaches only its own disk (`AccessDenied` otherwise). A read-only key may only call Get, Head and List operations.

```sh
aws s3 cp ./data s3://my-disk/data --recursive --endpoint-url https://byeol.internal:7072
```

How it behaves:

- A key is a path without the leading `/`. A key ending in `/` is a directory: a PUT with no body makes it, a DELETE removes it when empty (400 otherwise), Head and Get answer it as `application/x-directory`. Keys with empty parts, `.` or `..` are refused.
- Writes commit the way the file API's do: mounts see them at once, and a mount's write is readable over S3 right after its fsync. Quotas answer 507 `QuotaExceeded`, an excluded prefix of a plain disk 403, a mount that keeps a delegation past the recall deadline 503 `SlowDown`, and so does a server without memory for the body (`--max-receive-bytes`), after 5 s and with `Retry-After`.
- An object up to 16 MiB is one commit. A larger PUT, a copy and a multipart complete are written into `.byeol/tmp/` a chunk per commit and renamed into place in one commit, so a reader sees the old object or all of the new one. Uploads in progress live in `.byeol/uploads/<id>/`; mounts see `.byeol/`, S3 neither lists, reads nor writes it.
- PutObject up to 5 GiB, with `If-None-Match: *` and `If-Match`; Content-MD5 and `x-amz-checksum-*` (header or trailer) are checked. `x-byeol-mode` (octal, at most 777), `x-byeol-uid` and `x-byeol-gid` set the owner, as Archil's `x-archil-*` headers do; what is not named follows a file API PUT: a new file gets the read and write bits of the disk's root (0644 under 0755, 0666 under 0777) and its directory's owner, an overwrite keeps the file's.
- GetObject with `Range`, `If-Match`, `If-None-Match` (304) and the `response-*` overrides. `versionId=<checkpoint name>` reads a checkpoint of a managed disk. The ETag is the file API version `<inode>-<ctime>`, not an MD5. Content-Type comes from the key's extension.
- ListObjectsV2 with `prefix`, `delimiter` (`/` only), `max-keys` (at most 1000), `continuation-token`, `start-after` and `encoding-type=url`, in S3 key order. Directories are not objects, and a common prefix is listed only with an object below it, so a tree emptied over S3 lists as empty. Symbolic links list as zero-byte objects; Get, Head and Copy of one answer 501.
- Multipart: create, upload part (1 to 10,000), complete (every part but the last at least 5 MiB), abort, list parts, list uploads. DeleteObject is idempotent; DeleteObjects takes up to 1,000 keys in one commit and answers per key. CopyObject stays within one disk, up to 5 GiB; its source can name a checkpoint as `versionId`. A disk id that is not a valid S3 bucket name (3 to 63 characters) cannot be a copy source, and SDKs use path-style for it.
- Not served: ListObjects v1, UploadPartCopy, date conditions (501), versioning, ACLs, tags, lifecycle, bucket policies, form (POST) uploads, CORS, bucket create and delete, append, share links.

`tests/s3/aws-cli.sh` runs the AWS CLI (`ls`, `cp`, multipart, `sync`, `presign`, virtual-hosted style, `rm`) against the endpoint next to a FUSE mount of the same disk; CI runs it in the `posix` job.

### Kubernetes: the Helm chart

`deploy/helm/byeol` installs the server and the CSI driver. The server runs as one replica with `strategy: Recreate`, its data dir on a PersistentVolumeClaim, TLS from a Secret, as a non-root user with a read-only root filesystem. The mount port has its own Service; the admin port has a ClusterIP Service of its own.

```sh
kubectl create secret generic byeol-tls --from-file=tls.crt --from-file=tls.key --from-file=ca.crt
helm install byeol deploy/helm/byeol --namespace byeol \
  --set server.store=s3://bucket/prefix --set server.tls.secretName=byeol-tls \
  --set server.envFrom[0].secretRef.name=byeol-aws
```

Each `v*` tag pushes the images `ghcr.io/beeblastco/byeol` and `ghcr.io/beeblastco/byeol-csi` for linux/amd64 and linux/arm64, tagged with the version (no `v`), with build provenance and an SBOM in the image and a GitHub attestation: `gh attestation verify oci://ghcr.io/beeblastco/byeol:0.2.0 --repo beeblastco/byeol`.

The certificate names both Services: `<release>.<namespace>.svc` and `<release>-admin.<namespace>.svc` (the release name gets a `-byeol` suffix when it does not contain `byeol`).

| Value | Default | What |
| - | - | - |
| `secrets.existingSecret` | `""` | Secret with `token-secret`, `admin-secret` and optionally `token-secret-previous`. Empty: the chart makes one with random values and keeps it across upgrades and uninstall. |
| `server.enabled` | `true` | Install the server. |
| `server.image.repository`, `.tag`, `.pullPolicy` | `ghcr.io/beeblastco/byeol`, appVersion, `IfNotPresent` | Server image. |
| `server.store` | required | `s3://bucket/prefix` or `gs://bucket/prefix`. |
| `server.tls.secretName` | required | Secret with `tls.crt` and `tls.key` for both ports, and `ca.crt` for a private CA. |
| `server.insecure` | `false` | Serve without TLS. For test clusters only. |
| `server.extraArgs` | `[]` | More `byeol serve` flags, such as `--sse-kms-key` or `--trash-days`. |
| `server.env`, `server.envFrom` | `[]` | Store credentials and region (`AWS_*`, `GOOGLE_*`). |
| `server.persistence.existingClaim` | `""` | Use your own claim for the data dir. |
| `server.persistence.storageClassName`, `.size` | cluster default, `20Gi` | The chart's data dir claim. It is kept on uninstall. |
| `server.service.type`, `.port`, `.adminPort` | `ClusterIP`, `7070`, `7071` | The mount Service's type and ports. The admin Service is always ClusterIP. |
| `server.resources`, `.nodeSelector`, `.tolerations`, `.affinity`, `.podAnnotations` | empty | Pod scheduling and resources. |
| `server.terminationGracePeriodSeconds` | `45` | SIGTERM gives the server up to 20 s to push what is left to the store. |
| `csi.enabled` | `true` | Install the CSI driver `byeol.csi.beeblast.co`. |
| `csi.image.repository`, `.tag`, `.pullPolicy` | `ghcr.io/beeblastco/byeol-csi`, appVersion, `IfNotPresent` | Driver image; it holds `byeol` too. |
| `csi.server`, `csi.adminUrl` | this release's Services | Where nodes mount and where the controller calls the admin API, for a server outside the chart. |
| `csi.tls` | on when `server.tls.secretName` is set | Mount and call the admin API over TLS. |
| `csi.caSecretName` | `server.tls.secretName` | Secret whose `ca.crt` the driver trusts. |
| `csi.kubeletDir` | `/var/lib/kubelet` | The kubelet's root dir on the nodes. |
| `csi.storageClass.create`, `.name`, `.isDefault` | `true`, `byeol`, `false` | The StorageClass. |
| `csi.storageClass.reclaimPolicy` | `Delete` | Delete moves the disk to the server's trash for `--trash-days`; `Retain` keeps it. |
| `csi.storageClass.volumeBindingMode` | `Immediate` | When the disk is made. |
| `csi.storageClass.parameters` | `{}` | `mode` (octal), `uid` and `gid` of each new disk's root directory. |
| `csi.controller.enabled`, `.resources`, `.nodeSelector`, `.tolerations`, `.affinity` | `true`, empty | The controller (dynamic provisioning). Static PVs need only the nodes. |
| `csi.node.resources`, `.nodeSelector`, `.tolerations` | empty, tolerate all | The node plugin DaemonSet. |
| `csi.node.updateStrategy` | `OnDelete` | A node plugin restart ends the mounts it runs. Drain a node, then delete its plugin pod. |
| `csi.sidecars.provisioner.image`, `csi.sidecars.registrar.image` | csi-provisioner v6.4.1, node-driver-registrar v2.18.1 | Kubernetes CSI sidecars. |

How the driver behaves:

- Every access mode works, ReadWriteMany included: Byeol's leases keep one file tree across any number of writers. ReadWriteOnce is not an exclusive mount. Raw block volumes are refused.
- Each pod's volume is its own `byeol mount`, with a token for that pod: its `sub` is the pod uid, it lasts 24 h and the node plugin renews it after 12 h. The node plugin holds the token secret to mint them, so it can mount any disk.
- When the pod goes, the node plugin stops its mount and revokes the pod's session on the disk (a `RevokeSelf` frame on the mount port with a token for the pod's session, as `byeol revoke-self` sends), so a copy of its token no longer works. The node plugin holds no admin secret.
- A volume is read-only when the pod or PV says `readOnly`, the access mode is a reader mode, or the volume attribute `readOnly` is `"true"`. The token is read-only then, so the server refuses writes.
- The volume attribute `subdir` (for example `users/42` on a static PV) mounts only that directory of the disk: the pod's token is confined to it and the server refuses anything outside, so a pod with `subdir` cannot reach the rest of the disk. The directory must exist.
- A static PV names an existing disk as its `volumeHandle`, with `csi.driver: byeol.csi.beeblast.co`.
- Capacity is not enforced: a disk grows as needed.

`deploy/helm/test-kind.sh` installs the chart on a kind cluster with TLS, mounts an RWX PVC in two pods on two nodes that read each other's writes, checks a read-only pod, a static PV, that deleting a pod revokes its session and that deleting the PVC trashes the disk, then deletes the cluster.
