#!/usr/bin/env bash
# Real applications on one FUSE mount of the file system: git, npm ci, SQLite, rsync, tar and, when
# its binaries are found, PostgreSQL killed mid-run. Rows are added to posix-results.tsv as in
# run.sh.
# Needs /dev/fuse, fusermount3, curl, python3, git, rsync, tar, node and npm. Not as root:
# PostgreSQL refuses root.
# Usage: tests/posix/apps.sh. FILE_SYSTEM: the binary (target/release/file-system).
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
source "$here/lib.sh"
RESULTS=$(realpath "${RESULTS:-posix-results.tsv}")
WORK=$(mktemp -d "${TMPDIR:-/var/tmp}/file-system-apps.XXXX")
PG_BIN=${PG_BIN:-$(ls -d /usr/lib/postgresql/*/bin 2>/dev/null | sort -V | tail -1 || true)}
SRC=$WORK/src

# Runs check $1 (a function) and records pass or fail with the last line it printed. Not in an
# `if`: bash ignores `set -e` there.
check() {
	local log=$WORK/$1.log status
	set +e
	(
		set -e
		"$1"
	) >"$log" 2>&1
	status=$?
	set -e
	if [ "$status" = 0 ]; then
		record "apps/$1" pass
	else
		record "apps/$1" fail "$(tail -1 "$log")"
	fi
}

# A tree with nested directories, executables, a symlink and a hard link.
make_tree() {
	mkdir -p "$SRC/tree"
	for dir in $(seq 20); do
		mkdir -p "$SRC/tree/d$dir/sub"
		for file in $(seq 50); do
			printf 'file %s in %s\n' "$file" "$dir" >"$SRC/tree/d$dir/f$file.txt"
		done
		head -c 70000 /dev/urandom >"$SRC/tree/d$dir/sub/blob"
	done
	printf '#!/bin/sh\necho hi\n' >"$SRC/tree/run.sh"
	chmod 755 "$SRC/tree/run.sh"
	ln -s d1/f1.txt "$SRC/tree/link"
	ln "$SRC/tree/d2/f2.txt" "$SRC/tree/hard"
}

git_clone_status_commit() {
	git init -q -b main "$SRC/repo"
	cp -r "$SRC/tree/." "$SRC/repo/"
	git -C "$SRC/repo" add -A
	git -C "$SRC/repo" -c user.name=t -c user.email=t@t commit -qm one
	git -C "$SRC/repo" tag v1
	echo changed >>"$SRC/repo/d1/f1.txt"
	git -C "$SRC/repo" -c user.name=t -c user.email=t@t commit -qam two
	git clone -q --no-hardlinks "$SRC/repo" "$MNT/repo"
	cd "$MNT/repo"
	[ -z "$(git status --porcelain)" ] || { git status --porcelain | head; exit 1; }
	echo more >>d3/f3.txt
	git -c user.name=t -c user.email=t@t commit -qam three
	git checkout -q v1
	git checkout -q main
	git gc -q
	git fsck --full --no-progress
	[ -z "$(git status --porcelain)" ]
}

npm_ci() {
	mkdir "$MNT/npm"
	cp "$here/npm/package.json" "$here/npm/package-lock.json" "$MNT/npm/"
	cd "$MNT/npm"
	npm ci --no-audit --no-fund
	node -e "require('express'); require('typescript')"
	npx tsc --version
}

sqlite_one_mount() {
	python3 - "$MNT/sqlite" <<'PY'
import multiprocessing, os, sqlite3, sys

base = sys.argv[1]
os.mkdir(base)

def writer(path, journal, worker):
    db = sqlite3.connect(path, timeout=60)
    db.execute(f"pragma journal_mode={journal}")
    db.execute("pragma synchronous=full")
    for row in range(250):
        with db:
            db.execute("insert into t values (?, ?)", (worker, row))
    db.close()

for journal in ["delete", "wal"]:
    path = os.path.join(base, f"{journal}.db")
    db = sqlite3.connect(path)
    db.execute(f"pragma journal_mode={journal}")
    db.execute("create table t (worker int, row int)")
    db.commit()
    db.close()
    # The other ways to start a process read this script again, and it came over stdin.
    fork = multiprocessing.get_context("fork")
    workers = [fork.Process(target=writer, args=(path, journal, worker)) for worker in range(4)]
    for process in workers:
        process.start()
    for process in workers:
        process.join()
        assert process.exitcode == 0, f"{journal}: a writer failed"
    db = sqlite3.connect(path)
    assert db.execute("pragma integrity_check").fetchone()[0] == "ok", journal
    count = db.execute("select count(*) from t").fetchone()[0]
    assert count == 1000, f"{journal}: {count} rows"
    print(journal, "ok", count)
PY
}

rsync_round_trip() {
	rsync -aH "$SRC/tree/" "$MNT/rsync/"
	[ -z "$(rsync -aHc --dry-run --itemize-changes "$SRC/tree/" "$MNT/rsync/")" ]
	rsync -aH "$MNT/rsync/" "$WORK/back/"
	diff -r "$SRC/tree" "$WORK/back"
	[ "$(stat -c %i "$MNT/rsync/hard")" = "$(stat -c %i "$MNT/rsync/d2/f2.txt")" ]
}

tar_round_trip() {
	tar -C "$SRC" -czf "$MNT/tree.tgz" tree
	mkdir "$MNT/untar"
	tar -C "$MNT/untar" -xzf "$MNT/tree.tgz"
	diff -r "$SRC/tree" "$MNT/untar/tree"
	mkdir "$WORK/out"
	tar -C "$MNT/untar" -cf - tree | tar -C "$WORK/out" -xf -
	diff -r "$SRC/tree" "$WORK/out/tree"
}

# initdb and pgbench on the mount, the server killed with SIGKILL mid-run, then a restart
# that has to recover. The socket stays off the mount.
postgres_kill_mid_run() {
	"$PG_BIN/initdb" -D "$PG_DATA" --auth=trust
	local socket=$WORK/pgsock
	mkdir -p "$socket"
	local options="-c listen_addresses= -c unix_socket_directories=$socket -p 55432"
	"$PG_BIN/pg_ctl" -s -w -D "$PG_DATA" -o "$options" -l "$WORK/pg.log" start
	"$PG_BIN/pgbench" -q -h "$socket" -p 55432 -i -s 2 postgres
	"$PG_BIN/pgbench" -h "$socket" -p 55432 -c 4 -T 20 postgres >"$WORK/pgbench.log" 2>&1 &
	sleep 5
	kill -9 "$(head -1 "$PG_DATA/postmaster.pid")"
	wait || true
	sleep 2
	"$PG_BIN/pg_ctl" -s -w -D "$PG_DATA" -o "$options" -l "$WORK/pg.log" start
	local rows
	rows=$("$PG_BIN/psql" -h "$socket" -p 55432 -Atc 'select count(*) from pgbench_accounts' postgres)
	[ "$rows" = 200000 ] || { echo "pgbench_accounts has $rows rows"; exit 1; }
	"$PG_BIN/pgbench" -h "$socket" -p 55432 -c 2 -t 200 postgres | tail -1
}

pg_stop() {
	if [ -f "${PG_DATA:-}/postmaster.pid" ]; then
		"$PG_BIN/pg_ctl" -s -D "$PG_DATA" -m immediate stop || true
	fi
}

trap 'cd /; pg_stop; file_system_down; rm -rf "$WORK"' EXIT
file_system_up
PG_DATA=$MNT/pg
make_tree
check git_clone_status_commit
check npm_ci
check sqlite_one_mount
check rsync_round_trip
check tar_round_trip
if [ -x "$PG_BIN/initdb" ] && [ -x "$PG_BIN/pgbench" ]; then
	check postgres_kill_mid_run
else
	record apps/postgres_kill_mid_run skip "PostgreSQL binaries not found (PG_BIN)"
fi
check_results "$here/known-skips.tsv"
