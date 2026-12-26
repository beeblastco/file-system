#!/usr/bin/env bash
# pjdfstest on a real FUSE mount of the file system, one row per test file added to
# posix-results.tsv (remove it before a fresh run). Fails on any failure not in known-skips.tsv.
# Needs root, /dev/fuse, fusermount3, prove, curl and python3.
# Usage: sudo tests/posix/run.sh. FILE_SYSTEM: the binary (target/release/file-system).
# PJDFSTEST_DIR: a built pjdfstest checkout; cloned and built here when missing.
set -euo pipefail

PJDFSTEST_COMMIT=85a8aea9e685999ef0540392fd80535f873d7ff7
here=$(cd "$(dirname "$0")" && pwd)
source "$here/lib.sh"
[ "$(id -u)" = 0 ] || die "pjdfstest checks ownership and modes as other users: run it as root"
RESULTS=$(realpath "${RESULTS:-posix-results.tsv}")
WORK=$(mktemp -d "${TMPDIR:-/var/tmp}/file-system-posix.XXXX")
trap 'cd /; file_system_down; rm -rf "$WORK"' EXIT

PJDFSTEST_DIR=${PJDFSTEST_DIR:-$WORK/pjdfstest}
if [ ! -x "$PJDFSTEST_DIR/pjdfstest" ]; then
	git clone -q https://github.com/pjd/pjdfstest.git "$PJDFSTEST_DIR"
	git -C "$PJDFSTEST_DIR" checkout -q "$PJDFSTEST_COMMIT"
	(cd "$PJDFSTEST_DIR" && autoreconf -ifs >/dev/null 2>&1 && ./configure >/dev/null && make pjdfstest >/dev/null)
fi
PJDFSTEST_DIR=$(realpath "$PJDFSTEST_DIR")

file_system_up
mkdir "$MNT/pjdfstest"
cd "$MNT/pjdfstest"
for test in $(cd "$PJDFSTEST_DIR/tests" && find . -name '*.t' | sort); do
	name=pjdfstest/${test#./}
	if output=$(timeout 300 prove -v "$PJDFSTEST_DIR/tests/$test" 2>&1); then
		# pjdfstest prints one passing test when it has nothing to check on this OS.
		if [ "$(printf '%s\n' "$output" | grep -cE '^(1\.\.1|ok 1)$')" = 2 ] && grep -qE 'quick_exit|^require ' "$PJDFSTEST_DIR/tests/$test"; then
			record "$name" skip "pjdfstest runs no checks for it on Linux or on FUSE"
		else
			record "$name" pass
		fi
	else
		failed=$(printf '%s\n' "$output" | sed -n 's/^ *Failed tests\?: *//p' | tr '\n' ' ')
		record "$name" fail "subtests ${failed:-none: $(printf '%s\n' "$output" | tail -1)}"
	fi
done
cd /
check_results "$here/known-skips.tsv"
