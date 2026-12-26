#!/bin/sh
# Checks mount.file-system, fstab and the systemd unit in privileged containers: `mount -a` with an
# fstab line, on a network with only IPv6 ([::1]), reads what another mount wrote; a container
# running systemd starts file-system-mount@ and stops it after everything reached the server.
# Usage: packaging/mount-helper-test.sh <file-system binary>. Needs docker; builds a debian:stable
# image with fuse3 and systemd once.
set -eu

BIN=$(realpath "$1")
HERE=$(cd "$(dirname "$0")" && pwd)
IMAGE=file-system-mount-test:local
SYSTEMD=file-system-mount-test-systemd
trap 'docker rm -f "$SYSTEMD" >/dev/null 2>&1 || true' EXIT

docker build --network host -q -t "$IMAGE" - >/dev/null <<'DOCKERFILE'
FROM debian:stable
RUN apt-get update && apt-get install -y --no-install-recommends fuse3 systemd systemd-sysv \
    curl iproute2 util-linux && rm -rf /var/lib/apt/lists/*
DOCKERFILE

echo "== fstab and mount -a over IPv6 only"
docker run --rm --privileged --network none \
	--sysctl net.ipv6.conf.all.disable_ipv6=0 --sysctl net.ipv6.conf.lo.disable_ipv6=0 \
	-v "$BIN:/usr/bin/file-system:ro" "$IMAGE" sh -euc '
ip addr del 127.0.0.1/8 dev lo
ln -s /usr/bin/file-system /sbin/mount.file-system
export FILE_SYSTEM_TOKEN_SECRET=$(head -c 32 /dev/urandom | base64) FILE_SYSTEM_ADMIN_SECRET=$(head -c 32 /dev/urandom | base64)
file-system serve --listen "[::1]:7070" --admin "[::1]:7071" --store file:///srv/store --data-dir /srv/data 2>/srv/serve.log &
until curl -sgf -o /dev/null "http://[::1]:7071/healthz"; do sleep 0.1; done
A="Authorization: Bearer $FILE_SYSTEM_ADMIN_SECRET"
curl -sgf -X PUT -H "$A" "http://[::1]:7071/v1/disks/main" >/dev/null
mkdir -p /etc/file-system /mnt/a /mnt/b
file-system token main 3600 >/etc/file-system/main.token
FILE_SYSTEM_TOKEN=$(cat /etc/file-system/main.token) file-system mount --server "[::1]:7070" --cache-dir /var/cache/a /mnt/a 2>/srv/a.log &
until mountpoint -q /mnt/a; do sleep 0.1; done
echo "written by mount a" >/mnt/a/hello.txt
sync /mnt/a/hello.txt
echo "[::1]:7070 /mnt/b file-system token_file=/etc/file-system/main.token,cache_dir=/var/cache/file-system,_netdev 0 0" >>/etc/fstab
mount -a -t file-system
test "$(findmnt -no SOURCE /mnt/b)" = "[::1]:7070"
test "$(cat /mnt/b/hello.txt)" = "written by mount a"
echo "written through fstab" >/mnt/b/back.txt
umount /mnt/b
test "$(curl -sgf -H "$A" "http://[::1]:7071/v1/disks/main/file?path=/back.txt")" = "written through fstab"
umount /mnt/a
echo "fstab: PASS (mount.file-system $(file-system --version), no IPv4 address in the container)"
'

echo "== systemd unit"
docker run -d --name "$SYSTEMD" --privileged --cgroupns=host -v /sys/fs/cgroup:/sys/fs/cgroup:rw \
	-v "$BIN:/usr/bin/file-system:ro" \
	-v "$HERE/file-system-mount@.service:/etc/systemd/system/file-system-mount@.service:ro" \
	"$IMAGE" /lib/systemd/systemd >/dev/null
docker exec "$SYSTEMD" sh -euc '
until systemctl is-system-running 2>/dev/null | grep -qE "running|degraded"; do sleep 0.2; done
T=$(head -c 32 /dev/urandom | base64) S=$(head -c 32 /dev/urandom | base64)
systemd-run -q --unit=file-system-serve -E FILE_SYSTEM_TOKEN_SECRET="$T" -E FILE_SYSTEM_ADMIN_SECRET="$S" \
  /usr/bin/file-system serve --listen 127.0.0.1:7070 --admin 127.0.0.1:7071 --store file:///srv/store --data-dir /srv/data
until curl -sf -o /dev/null http://127.0.0.1:7071/healthz; do sleep 0.1; done
A="Authorization: Bearer $S"
curl -sf -X PUT -H "$A" http://127.0.0.1:7071/v1/disks/data >/dev/null
mkdir -p /etc/file-system
FILE_SYSTEM_TOKEN_SECRET="$T" file-system token data 3600 >/etc/file-system/data.token
printf "FILE_SYSTEM_SERVER=127.0.0.1:7070\nFILE_SYSTEM_MOUNTPOINT=/mnt/data\nFILE_SYSTEM_TOKEN_FILE=/etc/file-system/data.token\nFILE_SYSTEM_MOUNT_FLAGS=\n" >/etc/file-system/data.env
systemctl daemon-reload
systemctl start file-system-mount@data
until mountpoint -q /mnt/data; do sleep 0.1; done
head -c 16M /dev/urandom >/mnt/data/kept.bin
want=$(sha256sum </mnt/data/kept.bin)
systemctl stop file-system-mount@data
test "$(systemctl show -p Result --value file-system-mount@data)" = success
! mountpoint -q /mnt/data
got=$(curl -sf -H "$A" "http://127.0.0.1:7071/v1/disks/data/file?path=/kept.bin" | sha256sum)
test "$got" = "$want"
journalctl -u file-system-mount@data --no-pager | grep -q "file-system: unmounted"
echo "systemd: PASS (16 MiB written without fsync reached the server by the stop)"
'
