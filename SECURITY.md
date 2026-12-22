# Security

## Reporting a vulnerability

Report it privately through a GitHub security advisory on this repository: Security tab, then "Report a vulnerability".
Do not open a public issue for a vulnerability.

## Supported versions

Only the latest release gets security fixes.

## Security model

- Mount tokens are HMAC-SHA256, with a `kid` so the secret can rotate: the server accepts the current secret (`BYEOL_TOKEN_SECRET`) and the previous one (`BYEOL_TOKEN_SECRET_PREVIOUS`).
- A token has audience `mount` and an expiry. An expired token is refused at connect, and so is one issued more than 60 s in the future, which would outlive a revocation; a live connection ends at most 5 s after its token expires or is revoked.
- Tokens can be revoked by issue time and by session (`sub`). A holder of a mount token can revoke its own session with `byeol revoke-self` (a `RevokeSelf` frame on the mount port), and no other. A token may live at most `--max-token-life` (default 24 h); a revoked session is forgotten once every token issued for it before its revocation has expired, one stamped 60 s ahead included.
- Deleting a disk moves it to the trash and revokes every token issued so far; an undelete keeps them revoked. The trash is purged after `--trash-days` (default 7).
- A token can be read-only: the server refuses every write from that mount.
- A token can be one-use (`once`, with a session `sub`): the first mount takes the session, kept durably as the session id (never the token), and no other mount gets in with it, also after a restart.
- A disk can carry an address allowlist: mounts from outside it are refused and a live one outside a new list ends at once. A token with `anywhere` (for sandboxes whose provider picks the address) is not held to it. The rules are modelled in `formal/Byeol/Access.lean`.
- A disk can be immutable: every writer ships first, then joins again read-only, and every change from a mount, the file API or S3 is refused.
- A server can refuse mount clients older than `--min-client-version`, and clients that do not say their version. Without `--ca`, a mount trusts the system's certificates.
- A token can be confined to a directory (`root`): the server maps the mount's root to it and refuses every read, listing and change that reaches outside it, renames and hard links out included. The rule is modelled in `formal/Byeol/Confine.lean`. Disks remain the isolation unit Broods uses between tenants; a confined token adds a boundary inside one disk.
- A disk can trust workload identities (`PUT /v1/disks/{id}/principals`): OIDC ID tokens of one issuer, audience and subject, checked against the issuer's keys the operator gave (RS256, ES256), and AWS IAM roles or users, checked by sending the workload's signed STS `GetCallerIdentity` request to STS. An ID token must say when it was issued. The STS request may have only the headers the server knows, each once, must name the disk and its time in signed headers and be at most 5 minutes old, so it opens only that disk; the server sends it only to an `sts.*.amazonaws.com` host. An identity is read-only unless its principal says it may write, has no session, and the allowlist, immutability and revocation by issue time apply. A disk trusts no identity by default. The rule is modelled in `formal/Byeol/Identity.lean`.
- The admin API needs a bearer secret (`BYEOL_ADMIN_SECRET`) and belongs on a private port.
- S3 access keys (`--s3-listen`) are made per disk through the admin API. A key reaches only its disk, a read-only key only reads, and a key can expire. Its secret is the HMAC of the key id under the token secret: answered once, never stored or logged. Revoking a key revokes its session on the disk; deleting a disk ends its keys.
- With `--xattrs` a mount refuses `trusted.*` attributes to every user but root, on top of the kernel's own check. The attributes are stored in the disk like file metadata, readable by whoever can mount it.
- Every secret is at least 32 bytes.
- A bind to a non-loopback address, the S3 port included, needs TLS (`--tls-cert` and `--tls-key`) unless `--insecure` is passed.
- A plain disk only reaches public endpoints, checked at every connect for `s3://`, `gs://` and `az://` (token endpoints included) for names and on the URL of every request for addresses, unless `--allow-private-endpoints` is passed. An IPv6 address that stands for an IPv4 one (mapped, NAT64, 6to4) is judged as that one. A region, bucket, storage account or container name, or an Azure tenant or client id, with a character none can have is refused with 400 before anything is sent. No request to a bucket follows a redirect. A `file://` bucket needs `--allow-file-plain`. Bucket credentials never reach the server's environment, are never logged, and are cut out of every error text; a `gs://` key's base URL is replaced by the configured endpoint. An anonymous bucket gets no credentials and its disk refuses every change.
- An import's source bucket gets the same checks and handling of credentials as a plain disk's bucket. Byeol only reads it, but for `POST /v1/disks/{id}/import/delete-source`, which deletes only the keys it imported and refuses until every copy matches the checksum of its object and the object is unchanged. The rule is modelled in `formal/Byeol/Import.lean`.
- `/metrics` sits on the admin port behind the admin secret, and its only label is the disk id.
- Test fault hooks (`BYEOL_FAULT`) exist only in builds with the `faults` cargo feature; release builds have none.
- File locks are capped per mount and per disk, and a read-only mount takes no write lock.
- `byeol file-version` and `byeol replace` reach the mount through the files, so the kernel's permission checks on them and their directory apply: whoever may rename there may replace. A mount that may write can make the others send what they hold and hold their writes to one file back, for at most 5 s at a time; one that may only read cannot. A mount that never answers loses its place as a writer after 120 s.
- Quotas and connection limits bound what one client can use. The S3 port, and the admin port with TLS, count among the same connections and handshakes as the mount port; a connection there is a handshake until its first request is in. The admin port has no cap per address, as its few callers may open many connections at once.
- Requests over 64 KiB take room in one memory budget (`--max-receive-bytes`) before they are read, and one disk takes at most an eighth of it: half of that for its mounts and half for its uploads, or one request of the largest size in each when that is more. A small request never waits. What the budget does not bound: answers on their way to a client, up to 64 MiB for a read; the ops of a commit once decoded, which take several times their size on the wire when they carry no data; and a client that has many disks, or sends a large request slowly, which can keep other large requests waiting (small ones go on).
- A mount takes commands (`byeol status`, `update-token`, ...) only on a Unix socket in a directory private to its user, mode 0700, socket 0600. `update-token` reads the token from stdin, never from the command line.
- Data at rest is encrypted by the store and the volumes that hold it, not by Byeol. `--sse-kms-key` asks S3 for SSE-KMS with a given key on every put. See "Encryption at rest" in the README.
- The Kubernetes CSI node plugin runs privileged and holds the token secret: it mints each pod a token of its own (`sub` is the pod uid, 24 h, renewed after 12 h) and keeps it in memory-backed storage. A node that runs it can mount any disk. When a pod's volume is unpublished, the node plugin revokes that pod's session on the disk with a `RevokeSelf` frame signed for that session, so it needs no admin secret; only the controller holds it.
