# Byeol

A shared POSIX filesystem for agent sandboxes, backed by object storage. One binary:

- `byeol serve` is the file server. It owns the file tree of every disk, answers mounts over its wire protocol and operators over an HTTP admin API, and keeps the data in an object store.
- `byeol mount` is the FUSE client.
- `byeol token` mints mount tokens.

## Install

Each release has a `.deb`, `.rpm` and `.apk` per arch (x86_64, aarch64), a static musl binary, `SHA256SUMS` and `install.sh`. Every file has a GitHub build provenance attestation. The packages need `fuse3` and `ca-certificates` and pull them in.

`install.sh` holds the release's version and the SHA-256 of every file, and refuses a download whose hash differs. It picks apt, dnf, microdnf, yum, zypper or apk, or installs the static binary in `/usr/local/bin` (`BYEOL_STATIC=1` forces that). Check the script itself before running it:

```sh
curl -fsSLO https://github.com/beeblastco/byeol/releases/download/v0.1.0/install.sh
gh attestation verify install.sh --repo beeblastco/byeol
sh install.sh
```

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

The server acknowledges a commit once it is durable in its data dir, and uploads it to the store after, within `--upload-delay-ms`. A plain disk (a workspace in the customer's own bucket) keeps its whole log in the data dir and mirrors files to the bucket seconds later. Ownership of a disk moves to whichever server opens it last: the previous server notices at its next upload and stops, and what it acknowledged but had not uploaded is lost. A `file://` store has no conditional put, so there two servers can both believe they own a disk.

### Requirements

- One server per store prefix: exactly one replica, never two processes on the same `--store`.
- The data dir on a persistent volume that survives restarts and rescheduling. Not tmpfs, not an `emptyDir`.
- Updates stop the old server before the new one starts. In Kubernetes use a Deployment with `replicas: 1` and `strategy: Recreate`, or a StatefulSet with one replica. Keep `terminationGracePeriodSeconds` at 30 or more: on SIGTERM the server spends up to 20 s pushing what is left to the store.
- TLS on any port reachable from outside the host. `--tls-cert` and `--tls-key` cover both the mount port and the admin port. Mounts then connect with `byeol mount --tls` (and `--ca` for a private CA). Without TLS, mount tokens, the admin secret and file data travel in the clear.
- The admin port is for the operator only: bind it to a private address.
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
