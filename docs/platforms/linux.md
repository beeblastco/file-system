# Linux hosts and VMs: fstab, systemd, packages

The `.deb`, `.rpm` and `.apk` packages install `/usr/bin/byeol`, the mount helper `/usr/sbin/mount.byeol` (a link to it) and the systemd unit `byeol-mount@.service`. `install.sh` without a package manager links `/sbin/mount.byeol` to `/usr/local/bin/byeol`. Mounting needs `fusermount3` from `fuse3`, which the packages pull in.

## fstab

mount(8) runs `mount.byeol` for the type `byeol`. The first field is the server, the options are `byeol mount`'s flags without the dashes:

```
byeol.internal:7070  /mnt/data  byeol  token_file=/etc/byeol/data.token,tls,cache_dir=/var/cache/byeol,_netdev,nofail  0 0
```

`mount -a` (or boot) then starts `byeol mount` in the background and returns once the disk is mounted; `umount /mnt/data` ships what the mount kept back and ends it. The mount writes its log to `<cache_dir>/mount-<mountpoint>.log` (`log=<path>` moves it). Options:

| Option                                                                | `byeol mount` flag                                                           |
| --------------------------------------------------------------------- | ---------------------------------------------------------------------------- |
| `token_file=<path>`                                                   | `--token-file`: read again on every reconnect, so a refresher can replace it |
| `tls`, `ca=<pem>`                                                     | `--tls`, `--ca`                                                              |
| `cache_dir=<dir>`                                                     | `--cache-dir`, default `/var/cache/byeol`                                    |
| `ro`                                                                  | `--read-only`                                                                |
| `exclusive`, `force`                                                  | `--exclusive`, `--force`                                                     |
| `xattrs`, `no_writeback_cache`                                        | `--xattrs`, `--no-writeback-cache`                                           |
| `connections=`, `read_ahead=`, `max_cache_bytes=`, `max_dirty_bytes=` | the flags of the same name                                                   |
| `disk=<id>` with `oidc_token_file=<path>` or `aws_iam`                | a workload identity in place of a token                                      |
| `server=<host:port>`                                                  | the server, in place of the first field                                      |
| `log=<path>`                                                          | where the mount's log goes                                                   |

`defaults`, `_netdev`, `nofail`, `noauto`, `rw`, `x-systemd.*` and the like are passed over; mounts are always `nosuid` and `nodev`. An unknown option is an error unless mount runs with `-s`.

## systemd

`byeol-mount@<name>.service` mounts what `/etc/byeol/<name>.env` says and keeps the mount in the foreground, so systemd restarts it when it fails:

```
BYEOL_SERVER=byeol.internal:7070
BYEOL_MOUNTPOINT=/mnt/data
BYEOL_TOKEN_FILE=/etc/byeol/data.token
BYEOL_MOUNT_FLAGS=--tls
```

`systemctl enable --now byeol-mount@data` mounts at boot. After a revoke of its session the mount stays and answers with errors: put a new token in the file and `systemctl restart` it. `systemctl stop` sends SIGTERM: the mount unmounts once nothing holds files open on it, ships everything it kept back, and exits 0 (60 s at most, then systemd kills it).

## IPv6

Servers and mounts take IPv6 addresses in brackets: `byeol serve --listen [::]:7070`, `byeol mount --server [2001:db8::7]:7070`, and the same in fstab. A name that resolves to IPv6 addresses only works as well; with TLS the certificate must name the host or address used.

## Checked

`packaging/mount-helper-test.sh <binary>` runs both in privileged debian containers: an fstab line and `mount -a` on a network with only `::1` (no IPv4 address) read a file another mount wrote, and a container running systemd starts the unit, writes 16 MiB without fsync and stops it, after which the server has every byte.
