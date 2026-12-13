# Security

## Reporting a vulnerability

Report it privately through a GitHub security advisory on this repository: Security tab, then "Report a vulnerability".
Do not open a public issue for a vulnerability.

## Supported versions

Only the latest release gets security fixes.

## Security model

- Mount tokens are HMAC-SHA256, with a `kid` so the secret can rotate: the server accepts the current secret (`BYEOL_TOKEN_SECRET`) and the previous one (`BYEOL_TOKEN_SECRET_PREVIOUS`).
- A token has audience `mount` and an expiry, checked with a 5 s grace for clock skew.
- Tokens can be revoked by issue time and by session (`sub`).
- A token can be read-only: the server refuses every write from that mount.
- The admin API needs a bearer secret (`BYEOL_ADMIN_SECRET`) and belongs on a private port.
- Every secret is at least 32 bytes.
- A bind to a non-loopback address needs TLS (`--tls-cert` and `--tls-key`) unless `--insecure` is passed.
- A plain disk only reaches public endpoints unless `--allow-private-endpoints` is passed.
- Quotas and connection limits bound what one client can use.
