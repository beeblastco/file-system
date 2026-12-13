#!/usr/bin/env bash
# A Byeol mount with --xattrs as the upper and work dir of a kernel overlayfs: a write, a
# delete (whiteout), a directory replaced (opaque) and the merged view after a remount of the
# overlay. One row is added to posix-results.tsv as in run.sh.
# Needs root (overlayfs and trusted.overlay.*), /dev/fuse, fusermount3, curl and python3.
# Usage: sudo tests/posix/overlay.sh. BYEOL: the binary (target/release/byeol).
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
source "$here/lib.sh"
[ "$(id -u)" = 0 ] || die "overlayfs needs root"
RESULTS=$(realpath "${RESULTS:-posix-results.tsv}")
WORK=$(mktemp -d "${TMPDIR:-/var/tmp}/byeol-overlay.XXXX")
trap 'cd /; umount "$WORK/merged" 2>/dev/null || true; byeol_down; rm -rf "$WORK"' EXIT

upper_dir() {
	local lower=$WORK/lower merged=$WORK/merged options
	mkdir -p "$lower/d" "$merged" "$MNT/upper" "$MNT/work"
	echo lower >"$lower/a"
	echo gone >"$lower/b"
	echo x >"$lower/d/x"
	options="lowerdir=$lower,upperdir=$MNT/upper,workdir=$MNT/work"
	mount -t overlay overlay -o "$options" "$merged"
	echo upper >"$merged/a"
	rm "$merged/b"
	rm -r "$merged/d"
	mkdir "$merged/d"
	echo new >"$merged/d/y"
	umount "$merged"
	[ "$(stat -c %F:%t:%T "$MNT/upper/b")" = "character special file:0:0" ]
	mount -t overlay overlay -o "$options" "$merged"
	[ "$(cat "$merged/a")" = upper ]
	[ ! -e "$merged/b" ]
	[ "$(ls "$merged/d")" = y ]
	umount "$merged"
}

MOUNT_ARGS=(--xattrs)
byeol_up
if output=$(upper_dir 2>&1); then
	record overlay/upper_dir pass
else
	record overlay/upper_dir fail "$(printf '%s\n' "$output" | tail -1)"
fi
check_results "$here/known-skips.tsv"
