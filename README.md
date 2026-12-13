# Byeol

A shared POSIX filesystem for agent sandboxes, backed by object storage. One binary:

- `byeol serve` is the file server. It owns the file tree of every disk, answers mounts over its wire protocol and operators over an HTTP admin API, and keeps the data in an object store.
- `byeol mount` is the FUSE client.
- `byeol token` mints mount tokens.

## Commands to a running mount

`byeol status <mountpoint>` prints what the mount is doing as JSON: its lease, whether it is read-only and why, whether it lost changes, and its counters. `byeol delegations <mountpoint>` lists the directories it changes alone. `byeol invalidate <mountpoint>` ships what it kept back, drops its cached file data and the kernel's, and in shared mode loads its table again. `byeol speed-test <mountpoint>` times 20 round trips to the server. `byeol update-token <mountpoint>` reads a new token from stdin and uses it from then on; a read-only token turns the mount read-only after it shipped what it kept back. A mount answers these on a Unix socket in a directory only its user can enter (`$XDG_RUNTIME_DIR/byeol`, else `/tmp/byeol-<uid>`). `byeol --version` prints the version. `BYEOL_TOKEN=<token> byeol revoke-self --server <host:port> [--tls [--ca <pem>]]` (or `--token-file`) ends the session (`sub`) of that mount token on its server, with no admin secret: its connections end within the 5 s grace and its tokens are refused from then on. It reaches no other session, and a token without a session cannot use it.

`byeol prefetch <mountpoint> [<path on the disk>]` reads every file under that path (the whole disk without one) into the mount's cache and answers how many files and bytes; those files then read without the server while the cache keeps them. The cache keeps at most `--max-cache-bytes` of file data that reached the server, dropping the least recently used files first; bytes not shipped yet always stay. Without the flag the limit is half the free space of `--cache-dir`'s filesystem, and on tmpfs also at most a quarter of the cgroup's memory limit. `--read-ahead <bytes>` sets how far ahead a file read in order is fetched at most (default 64 MiB, 0 for only what each read touches): the window starts at 4 MiB and doubles while reads go on in order, and is fetched in the background while the kernel reads what is cached. O_APPEND is atomic across mounts: a shared mount ships appends, which the server puts at the end of the file as it has it then, so appends from several mounts never overwrite each other. A mount that started as the only writer uses the kernel's writeback cache, which turns appends into plain writes; start it with `--no-writeback-cache` when other mounts will append to the same files (each write then costs a round trip into the mount, about 13 µs instead of 1.2 µs).

## Running `byeol serve` in production

```sh
BYEOL_TOKEN_SECRET=... BYEOL_ADMIN_SECRET=... byeol serve \
  --listen 0.0.0.0:7070 --admin 127.0.0.1:7071 \
  --data-dir /var/lib/byeol --store s3://bucket/prefix \
  --tls-cert /etc/byeol/tls.crt --tls-key /etc/byeol/tls.key
```

Both secrets are at least 32 bytes. While rotating the token secret, put the old one in `BYEOL_TOKEN_SECRET_PREVIOUS`. Store credentials, region and endpoint come from the provider's usual environment variables (`AWS_*` for `s3://`, `GOOGLE_*` for `gs://`).

### Why the requirements below

The server acknowledges a commit once it is durable in its data dir, and uploads it to the store after, within `--upload-delay-ms`. A plain disk (a workspace in the customer's own bucket) keeps its whole log in the data dir and mirrors files to the bucket seconds later. Ownership of a disk moves to whichever server opens it last: the previous server notices at its next upload and stops, and what it acknowledged but had not uploaded is lost. A `file://` store has no conditional put, so there two servers can both believe they own a disk.

### Requirements

- One server per store prefix: exactly one replica, never two processes on the same `--store`.
- The data dir on a persistent volume that survives restarts and rescheduling. Not tmpfs, not an `emptyDir`.
- Updates stop the old server before the new one starts. In Kubernetes use a Deployment with `replicas: 1` and `strategy: Recreate`, or a StatefulSet with one replica. Keep `terminationGracePeriodSeconds` at 30 or more: on SIGTERM the server spends up to 20 s pushing what is left to the store.
- TLS on any port reachable from outside the host. `--tls-cert` and `--tls-key` cover both the mount port and the admin port. Mounts then connect with `byeol mount --tls` (and `--ca` for a private CA). Without TLS, mount tokens, the admin secret and file data travel in the clear.
- The admin port is for the operator only: bind it to a private address.
- The admin port lists the mounts of a disk at `/v1/disks/{id}/clients` and its leases at `/v1/disks/{id}/leases`; `POST /v1/disks/{id}/leases/release` with `{"client": "..."}` takes the leases of a stuck writer away: a writer that kept changes back drops them, lists them and turns read-only; one that kept nothing back joins again.
- `POST /v1/disks/{id}/grep` searches a disk next to its data, with no mount: `{"directory": "/src", "pattern": "fn main", "recursive": true}`, plus `ignore_case`, `multiline`, `globs` (ripgrep `-g`, `!` excludes), `types` and `types_not` (ripgrep type names), `context_before`/`context_after` (0 to 10), `max_results` (1 to 10,000, default 1,000), `max_duration_seconds` (1 to 30) and `concurrency` (up to 100, at most 16 files at once). The answer lists `matches` (path, line, `end_line` in multiline mode, text), context `groups`, `stopped_reason` (`completed`, `max_results`, `deadline`, `incomplete`) and counts and timings. Binary files are skipped, as ripgrep does.
- `POST /v1/disks/{id}/prefetch` with `{"ranges": [{"path": "/model.bin", "offset": 0, "length": 1048576}]}` (up to 1,000 ranges; `offset` 0 and `length` to the end of the file when left out) brings those bytes into the server's read cache without a mount, and answers per range `found`, `bytes_requested`, `bytes_warmed` and `error` (`retry` when the store did not give everything, `failed` for a path that is not a file). The read cache under `--data-dir` holds copies of stored segments and, for a plain disk, 1 MiB blocks of its bucket objects keyed by object, etag and place, all under one size cap, least recently used out first.
- `GET /v1/disks/{id}` shows what the disk refuses under `"revoked"`: `{"before": <tokens issued before this Unix second>, "subs": [<revoked sessions>], "revoked_at": {<session>: <Unix second>}}`, for a front end that checks tokens of the disk itself. A mount token may live at most `--max-token-life` seconds (`exp - iat`, default 86,400); a longer one is refused. A revoked session is dropped from the list once that long and the 5 s grace have passed since its revocation: every token issued for it before then has expired.
- The admin port serves Prometheus text at `/metrics`, behind the same bearer secret: per open disk its bytes, inodes, writers, connections, commits, fsync latency and upload backlog, and the server's connections, open disks and data dir free space.
- `s3://` or `gs://` for the store. `file://` is for tests and single-machine setups.
- A plain disk's bucket must be on a public endpoint: loopback, private and link-local addresses are refused at every connect unless the server runs with `--allow-private-endpoints`. A `file://` bucket needs `--allow-file-plain`.

At startup `byeol serve` prints a warning when the store is `file://` and when the data dir is on tmpfs or ramfs.

### Encryption at rest

Byeol does not encrypt data itself. It keeps data in three places, and each is encrypted by what holds it:

- The store. S3 and GCS encrypt every object. Byeol sends no encryption header by default, so the bucket's default encryption applies, SSE-KMS included. `--sse-kms-key <key id, alias or ARN>` makes every put to an `s3://` store ask for SSE-KMS with that key, whatever the bucket default is. The server's role then needs `kms:GenerateDataKey` (to write) and `kms:Decrypt` (to read) on the key. For GCS, set a customer-managed key as the bucket's default key.
- The data dir. It holds commits not yet uploaded, the segment cache, and the whole log of every plain disk. Put it on an encrypted volume: an encrypted EBS volume or StorageClass, or LUKS.
- The mount cache. `byeol mount --cache-dir` holds the file data the mount has read or written. Put it on an encrypted disk too.

A plain disk writes to the customer's bucket with no encryption header, so that bucket's default encryption applies. When that default is an SSE-KMS key, the credentials given for the bucket need `kms:GenerateDataKey` and `kms:Decrypt` on it.

### Kubernetes sketch

```yaml
apiVersion: apps/v1
kind: Deployment
metadata:
  name: byeol
spec:
  replicas: 1
  strategy:
    type: Recreate
  selector:
    matchLabels: { app: byeol }
  template:
    metadata:
      labels: { app: byeol }
    spec:
      terminationGracePeriodSeconds: 30
      containers:
        - name: byeol
          image: byeol:latest
          args:
            [
              serve,
              --listen,
              "0.0.0.0:7070",
              --admin,
              "0.0.0.0:7071",
              --data-dir,
              /data,
              --store,
              "s3://bucket/prefix",
              --tls-cert,
              /tls/tls.crt,
              --tls-key,
              /tls/tls.key,
            ]
          volumeMounts:
            - { name: data, mountPath: /data }
            - { name: tls, mountPath: /tls, readOnly: true }
      volumes:
        - name: data
          persistentVolumeClaim: { claimName: byeol-data }
        - name: tls
          secret: { secretName: byeol-tls }
```

Expose only port 7070 outside the cluster. Keep 7071 on a cluster-internal Service.
