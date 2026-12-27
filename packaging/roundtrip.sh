#!/bin/sh
# Runs in a test container once file-system is installed: checks the installed version, then writes
# a file through a mount of a local `file-system serve` and reads it back through the admin API.
# Usage: roundtrip.sh <version> <listen port> <admin port>. Needs curl and /dev/fuse. With
# FILE_SYSTEM_COMMIT set the binary has to name that commit.
set -eu

VERSION=$1
LISTEN=127.0.0.1:$2
ADMIN=127.0.0.1:$3
export FILE_SYSTEM_TOKEN_SECRET=package-test-token-secret-32-bytes-long
export FILE_SYSTEM_ADMIN_SECRET=package-test-admin-secret-32-bytes-long

if [ -f /usr/local/bin/file-system ]; then
	installed=$(file-system --version | sed 's/^file-system //; s/ .*//')
elif command -v dpkg-query >/dev/null; then
	installed=$(dpkg-query -W -f '${Version}' file-system)
elif command -v rpm >/dev/null; then
	installed=$(rpm -q --qf '%{VERSION}' file-system)
else
	installed=$(apk info -e -v file-system | sed 's/^file-system-//; s/-r[0-9]*$//')
fi
case "$installed" in
"$VERSION" | "$VERSION"-*) ;;
*)
	echo "installed file-system $installed, expected $VERSION" >&2
	exit 1
	;;
esac
if file-system --version >/dev/null 2>&1; then
	file-system --version | grep -qF "file-system $VERSION (${FILE_SYSTEM_COMMIT:+$(printf %.9s "$FILE_SYSTEM_COMMIT"))}"
fi

work=$(mktemp -d)
mkdir "$work/mnt" "$work/cache"
file-system serve --listen "$LISTEN" --admin "$ADMIN" --data-dir "$work/data" \
	--store "file://$work/store" >"$work/serve.log" 2>&1 &
for _ in $(seq 100); do
	curl -sf "http://$ADMIN/healthz" >/dev/null && break
	sleep 0.1
done
curl -sf -X PUT -H "Authorization: Bearer $FILE_SYSTEM_ADMIN_SECRET" "http://$ADMIN/v1/disks/pkg" >/dev/null
FILE_SYSTEM_TOKEN=$(file-system token pkg 600) file-system mount --server "$LISTEN" --cache-dir "$work/cache" \
	"$work/mnt" 2>"$work/mount.log" &
mount_pid=$!
for _ in $(seq 100); do
	grep -q " $work/mnt " /proc/mounts && break
	sleep 0.1
done
echo "round trip $VERSION" >"$work/mnt/hello.txt"
fusermount3 -u "$work/mnt"
wait "$mount_pid"
read_back=$(curl -sf -H "Authorization: Bearer $FILE_SYSTEM_ADMIN_SECRET" \
	"http://$ADMIN/v1/disks/pkg/file?path=hello.txt")
[ "$read_back" = "round trip $VERSION" ] || {
	echo "read back '$read_back'" >&2
	cat "$work/mount.log" "$work/serve.log" >&2
	exit 1
}
echo "file-system $installed: mount round trip ok"
