# Security

## Reporting a vulnerability

Report it privately through a GitHub security advisory on this repository: Security tab, then "Report a vulnerability".
Do not open a public issue for a vulnerability.

## Supported versions

Only the latest release gets security fixes.

## Security model

- Mount tokens are HMAC-SHA256, with a `kid` so the secret can rotate: the server accepts the current secret (`BYEOL_TOKEN_SECRET`) and the previous one (`BYEOL_TOKEN_SECRET_PREVIOUS`).
- A token has audience `mount` and an expiry. An expired token is refused at connect; a live connection ends at most 5 s after its token expires or is revoked.
- Tokens can be revoked by issue time and by session (`sub`). A holder of a mount token can revoke its own session with `byeol revoke-self` (a `RevokeSelf` frame on the mount port), and no other. A token may live at most `--max-token-life` (default 24 h); a revoked session is forgotten once every token issued for it before its revocation has expired.
- Deleting a disk moves it to the trash and revokes every token issued so far; an undelete keeps them revoked. The trash is purged after `--trash-days` (default 7).
- A token can be read-only: the server refuses every write from that mount.
- A token can be confined to a directory (`root`): the server maps the mount's root to it and refuses every read, listing and change that reaches outside it, renames and hard links out included. The rule is modelled in `formal/Byeol/Confine.lean`. Disks remain the isolation unit Broods uses between tenants; a confined token adds a boundary inside one disk.
- The admin API needs a bearer secret (`BYEOL_ADMIN_SECRET`) and belongs on a private port.
- S3 access keys (`--s3-listen`) are made per disk through the admin API. A key reaches only its disk, a read-only key only reads, and a key can expire. Its secret is the HMAC of the key id under the token secret: answered once, never stored or logged. Revoking a key revokes its session on the disk; deleting a disk ends its keys.
- Every secret is at least 32 bytes.
- A bind to a non-loopback address, the S3 port included, needs TLS (`--tls-cert` and `--tls-key`) unless `--insecure` is passed.
- A plain disk only reaches public endpoints, checked at every connect for `s3://`, `gs://` and `az://` (token endpoints included), unless `--allow-private-endpoints` is passed. A `file://` bucket needs `--allow-file-plain`. Bucket credentials never reach the server's environment, are never logged, and are cut out of every error text; a `gs://` key's base URL is replaced by the configured endpoint. An anonymous bucket gets no credentials and its disk refuses every change.
- An import's source bucket gets the same checks and handling of credentials as a plain disk's bucket. Byeol only reads it, but for `POST /v1/disks/{id}/import/delete-source`, which deletes only the keys it imported and refuses until every copy matches the checksum of its object and the object is unchanged. The rule is modelled in `formal/Byeol/Import.lean`.
- `/metrics` sits on the admin port behind the admin secret, and its only label is the disk id.
- Test fault hooks (`BYEOL_FAULT`) exist only in builds with the `faults` cargo feature; release builds have none.
- Quotas and connection limits bound what one client can use.
- A mount takes commands (`byeol status`, `update-token`, ...) only on a Unix socket in a directory private to its user, mode 0700, socket 0600. `update-token` reads the token from stdin, never from the command line.
- Data at rest is encrypted by the store and the volumes that hold it, not by Byeol. `--sse-kms-key` asks S3 for SSE-KMS with a given key on every put. See "Encryption at rest" in the README.
- The Kubernetes CSI node plugin runs privileged and holds the token secret: it mints each pod a token of its own (`sub` is the pod uid, 24 h, renewed after 12 h) and keeps it in memory-backed storage. A node that runs it can mount any disk. When a pod's volume is unpublished, the node plugin revokes that pod's session on the disk with a `RevokeSelf` frame signed for that session, so it needs no admin secret; only the controller holds it.
