#!/bin/sh
# xfstests on Byeol FUSE mounts in a privileged debian container: FSTYP=fuse with
# FUSE_SUBTYP=.byeol, TEST_DEV and SCRATCH_DEV two disks of one server, mounted by
# mount.fuse.byeol. Writes check's summary and per-test results under <out dir>.
# Usage: tests/posix/xfstests.sh <byeol binary> <out dir> [check arguments, default -g quick].
# XFSTESTS_SECONDS caps the run (default 3 h).
# Needs docker; clones xfstests at XFSTESTS_COMMIT and builds it in an image once.
set -eu

XFSTESTS_COMMIT=71641219a506ac62bfa231592394265ca812670e
BIN=$(realpath "$1")
OUT=$(mkdir -p "$2" && realpath "$2")
shift 2
[ $# -gt 0 ] || set -- -g quick
IMAGE=byeol-xfstests:$XFSTESTS_COMMIT

if ! docker image inspect "$IMAGE" >/dev/null 2>&1; then
	docker build --network host -t "$IMAGE" - <<DOCKERFILE
FROM debian:stable
RUN apt-get update && apt-get install -y --no-install-recommends git ca-certificates make gcc \
    autoconf automake libtool-bin pkg-config xfslibs-dev uuid-dev libacl1-dev libattr1-dev \
    libaio-dev liburing-dev libgdbm-dev libgdbm-compat-dev xfsprogs e2fsprogs attr acl quota \
    gawk bc psmisc fio dbench uuid-runtime python3 sqlite3 libcap2-bin dump fuse3 curl \
    util-linux procps file sudo && rm -rf /var/lib/apt/lists/*
RUN git clone -q https://git.kernel.org/pub/scm/fs/xfs/xfstests-dev.git /xfstests \
    && git -C /xfstests checkout -q $XFSTESTS_COMMIT && make -C /xfstests -j2 >/dev/null
RUN groupadd fsgqa && useradd -m -g fsgqa fsgqa && useradd -m fsgqa2 && useradd 123456-fsgqa
DOCKERFILE
fi

docker run --rm --name byeol-xfstests --privileged -e OWNER="$(id -u):$(id -g)" \
	-e LIMIT="${XFSTESTS_SECONDS:-10800}" -v "$BIN:/usr/bin/byeol:ro" -v "$OUT:/out" \
	"$IMAGE" sh -euc '
ln -s /usr/bin/byeol /sbin/mount.fuse.byeol
export BYEOL_TOKEN_SECRET=$(head -c 32 /dev/urandom | base64) BYEOL_ADMIN_SECRET=$(head -c 32 /dev/urandom | base64)
byeol serve --listen 127.0.0.1:7070 --admin 127.0.0.1:7071 --store file:///srv/store --data-dir /srv/data 2>/out/serve.log &
until curl -sf -o /dev/null http://127.0.0.1:7071/healthz; do sleep 0.1; done
mkdir -p /etc/byeol /mnt/test /mnt/scratch
for disk in test scratch; do
  curl -sf -X PUT -H "Authorization: Bearer $BYEOL_ADMIN_SECRET" "http://127.0.0.1:7071/v1/disks/$disk?mode=511" >/dev/null
  byeol token "$disk" 86400 >/etc/byeol/$disk.token
done
options() { echo "-o server=127.0.0.1:7070,token_file=/etc/byeol/$1.token,cache_dir=/var/cache/byeol,xattrs,log=/out/mount-$1.log"; }
cat >/xfstests/local.config <<CONFIG
export FSTYP=fuse
export FUSE_SUBTYP=.byeol
export TEST_DEV=byeol-test
export TEST_DIR=/mnt/test
export SCRATCH_DEV=byeol-scratch
export SCRATCH_MNT=/mnt/scratch
export TEST_FS_MOUNT_OPTS="$(options test)"
export MOUNT_OPTIONS="$(options scratch)"
CONFIG
cd /xfstests
timeout "$LIMIT" ./check "$@" >/out/check.log 2>&1 || true
cp -r results /out/ 2>/dev/null || true
chown -R "$OWNER" /out
tail -5 /out/check.log
' sh "$@"
