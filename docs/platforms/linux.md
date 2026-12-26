# Linux hosts and VMs: fstab, systemd, packages

The `.deb`, `.rpm` and `.apk` packages install `/usr/bin/file-system`, the mount helper `/usr/sbin/mount.file-system` (a link to it) and the systemd unit `file-system-mount@.service`. `install.sh` without a package manager links `/sbin/mount.file-system` to `/usr/local/bin/file-system`. Mounting needs `fusermount3` from `fuse3`, which the packages pull in.

## fstab

mount(8) runs `mount.file-system` for the type `file-system`. The first field is the server, the options are `file-system mount`'s flags without the dashes:

```
file-system.internal:7070  /mnt/data  file-system  token_file=/etc/file-system/data.token,tls,cache_dir=/var/cache/file-system,_netdev,nofail  0 0
```

`mount -a` (or boot) then starts `file-system mount` in the background and returns once the disk is mounted; `umount /mnt/data` ships what the mount kept back and ends it. The mount writes its log to `<cache_dir>/mount-<mountpoint>.log` (`log=<path>` moves it). Options:

| Option                                                                | `file-system mount` flag                                                     |
| --------------------------------------------------------------------- | ---------------------------------------------------------------------------- |
| `token_file=<path>`                                                   | `--token-file`: read again on every reconnect, so a refresher can replace it |
| `tls`, `ca=<pem>`                                                     | `--tls`, `--ca`                                                              |
| `cache_dir=<dir>`                                                     | `--cache-dir`, default `/var/cache/file-system`                              |
| `ro`                                                                  | `--read-only`                                                                |
| `exclusive`, `force`                                                  | `--exclusive`, `--force`                                                     |
| `xattrs`, `no_writeback_cache`                                        | `--xattrs`, `--no-writeback-cache`                                           |
| `connections=`, `read_ahead=`, `max_cache_bytes=`, `max_dirty_bytes=` | the flags of the same name                                                   |
| `disk=<id>` with `oidc_token_file=<path>` or `aws_iam`                | a workload identity in place of a token                                      |
| `server=<host:port>`                                                  | the server, in place of the first field                                      |
| `log=<path>`                                                          | where the mount's log goes                                                   |

`defaults`, `_netdev`, `nofail`, `noauto`, `rw`, `x-systemd.*` and the like are passed over; mounts are always `nosuid` and `nodev`. An unknown option is an error unless mount runs with `-s`.

## systemd

`file-system-mount@<name>.service` mounts what `/etc/file-system/<name>.env` says and keeps the mount in the foreground, so systemd restarts it when it fails:

```
FILE_SYSTEM_SERVER=file-system.internal:7070
FILE_SYSTEM_MOUNTPOINT=/mnt/data
FILE_SYSTEM_TOKEN_FILE=/etc/file-system/data.token
FILE_SYSTEM_MOUNT_FLAGS=--tls
```

`systemctl enable --now file-system-mount@data` mounts at boot. After a revoke of its session the mount stays and answers with errors: put a new token in the file and `systemctl restart` it. `systemctl stop` sends SIGTERM: the mount unmounts once nothing holds files open on it, ships everything it kept back, and exits 0 (60 s at most, then systemd kills it).

## IPv6

Servers and mounts take IPv6 addresses in brackets: `file-system serve --listen [::]:7070`, `file-system mount --server [2001:db8::7]:7070`, and the same in fstab. A name that resolves to IPv6 addresses only works as well; with TLS the certificate must name the host or address used.

## Checked

`packaging/mount-helper-test.sh <binary>` runs both in privileged debian containers: an fstab line and `mount -a` on a network with only `::1` (no IPv4 address) read a file another mount wrote, and a container running systemd starts the unit, writes 16 MiB without fsync and stops it, after which the server has every byte.
