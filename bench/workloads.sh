#!/usr/bin/env bash
# Application workloads on a mount of the file system and on a local-disk directory, three runs
# each, written to a dated TSV with the median. The method follows Archil's: public interfaces and
# standard tools only, every sample kept, losses kept. Not as root.
# Needs what tests/posix/apps.sh needs, plus network once to fill $BENCH_CACHE.
# Usage: bench/workloads.sh [out.tsv]. FILE_SYSTEM: the binary (target/release/file-system).
# BENCH_REPO: the repository to clone (react). BENCH_TAG: an old tag to check out.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
source "$here/../tests/posix/lib.sh"
OUT=$(realpath -m "${1:-bench/results/$(date +%F).tsv}")
CACHE=${BENCH_CACHE:-$HOME/.cache/file-system-bench}
REPO=${BENCH_REPO:-https://github.com/facebook/react.git}
TAG=${BENCH_TAG:-v15.0.0}
RUNS=${BENCH_RUNS:-3}
WORK=$(mktemp -d "${TMPDIR:-/var/tmp}/file-system-bench.XXXX")
trap 'cd /; file_system_down; rm -rf "$WORK"' EXIT

# Seconds `$@` takes.
seconds() {
	local started
	started=$(date +%s.%N)
	"$@" >/dev/null 2>&1 || die "failed: $*"
	printf '%.3f\n' "$(echo "$(date +%s.%N) - $started" | bc)"
}

median() {
	tr ' ' '\n' | sort -g | awk '{ value[NR] = $1 } END { print value[int((NR + 1) / 2)] }'
}

# The repository mirror, the npm lockfile and a warm npm cache, so the runs time the file
# system and not the network.
prepare() {
	mkdir -p "$CACHE"
	[ -d "$CACHE/repo.git" ] || git clone -q --mirror "$REPO" "$CACHE/repo.git"
	if [ ! -f "$CACHE/npm/package-lock.json" ] || ! cmp -s "$here/npm/package.json" "$CACHE/npm/package.json"; then
		rm -rf "$CACHE/npm"
		mkdir -p "$CACHE/npm"
		cp "$here/npm/package.json" "$CACHE/npm/"
		(cd "$CACHE/npm" && npm install --package-lock-only --legacy-peer-deps --no-audit --no-fund >/dev/null)
	fi
	(cd "$CACHE/npm" && npm ci --legacy-peer-deps --no-audit --no-fund >/dev/null && rm -rf node_modules)
}

sqlite_txns() {
	python3 - "$1" <<'PY'
import sqlite3, sys
db = sqlite3.connect(sys.argv[1], isolation_level=None)
db.execute("pragma synchronous=full")
db.execute("create table t (id integer primary key, v text)")
for row in range(10_000):
    db.execute("begin")
    db.execute("insert into t (v) values (?)", (f"row {row}",))
    db.execute("commit")
PY
}

sqlite_bulk() {
	python3 - "$1" <<'PY'
import sqlite3, sys
db = sqlite3.connect(sys.argv[1])
db.execute("create table t (id integer primary key, v text)")
db.executemany("insert into t (v) values (?)", ((f"row {row}",) for row in range(1_000_000)))
db.commit()
PY
}

sqlite_reads() {
	python3 - "$1" <<'PY'
import random, sqlite3, sys
db = sqlite3.connect(sys.argv[1])
random.seed(1)
db.execute("begin")
for _ in range(100_000):
    db.execute("select v from t where id = ?", (random.randint(1, 1_000_000),)).fetchone()
PY
}

# One run of every workload in a fresh directory under $1; prints "name unit value" lines.
run_once() {
	local dir=$1 target=$2
	mkdir -p "$dir"
	cd "$dir"
	echo "git_clone s $(seconds git clone -q --no-hardlinks "$CACHE/repo.git" repo)"
	echo "git_status s $(seconds git -C repo status --porcelain)"
	echo "git_checkout_old_tag s $(seconds git -C repo checkout -q "$TAG")"
	mkdir npm
	cp "$CACHE/npm/package.json" "$CACHE/npm/package-lock.json" npm/
	echo "npm_ci s $(seconds sh -c 'cd npm && npm ci --legacy-peer-deps --prefer-offline --no-audit --no-fund')"
	echo "rm_rf_node_modules s $(seconds rm -rf npm/node_modules)"
	echo "sqlite_10k_txns_full s $(seconds sqlite_txns txns.db)"
	echo "sqlite_1m_insert_one_txn s $(seconds sqlite_bulk bulk.db)"
	echo "sqlite_100k_point_reads s $(seconds sqlite_reads bulk.db)"
	local took
	took=$(seconds dd if=/dev/zero of=big bs=1M count=1024 conv=fsync)
	echo "seq_write_1gib_fsync MB/s $(printf '%.0f' "$(echo "1073.741824 / $took" | bc -l)")"
	cd /
	if [ "$target" = file-system ]; then
		file_system_unmount
		file_system_mount
		took=$(seconds dd if="$dir/big" of=/dev/null bs=1M)
	else
		took=$(seconds dd if="$dir/big" of=/dev/null bs=1M iflag=direct)
	fi
	echo "seq_read_1gib_cold MB/s $(printf '%.0f' "$(echo "1073.741824 / $took" | bc -l)")"
	if command -v fio >/dev/null; then
		for mode in randread randwrite; do
			local iops
			iops=$(fio --name=r --directory="$dir" --rw=$mode --bs=4k --size=256m --runtime=20 --time_based \
				--ioengine=psync --fsync_on_close=1 --output-format=json | python3 -c 'import json, sys; job = json.load(sys.stdin)["jobs"][0]; print(int(job["read"]["iops"] + job["write"]["iops"]))')
			echo "fio_4k_${mode}_iops IOPS $iops"
		done
	fi
	rm -rf "$dir"
}

prepare
file_system_up
mkdir -p "$(dirname "$OUT")"
version=$("$FILE_SYSTEM" --version 2>/dev/null || git -C "$here" describe --always --dirty)
date=$(date -u +%FT%TZ)
machine="$(nproc) cpu, $(free -g | awk '/Mem/ { print $2 }') GiB, linux $(uname -r)"
: >"$OUT.rows"
for target in local file-system; do
	declare -A samples=()
	declare -A units=()
	for run in $(seq "$RUNS"); do
		case $target in
		local) dir=$WORK/local/$run ;;
		file-system) dir=$MNT/$run ;;
		esac
		run_once "$dir" "$target" >"$WORK/run.txt"
		while read -r name unit value; do
			samples[$name]="${samples[$name]:-} $value"
			units[$name]=$unit
		done <"$WORK/run.txt"
	done
	for name in "${!samples[@]}"; do
		runs=$(echo "${samples[$name]}" | xargs | tr ' ' ',')
		printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$date" "$version" "$machine" "$target" "$name" \
			"${units[$name]}" "$runs" "$(echo "${samples[$name]}" | xargs | median)" >>"$OUT.rows"
	done
	unset samples units
done
{
	printf 'date\tversion\tmachine\ttarget\tworkload\tunit\truns\tmedian\n'
	sort -t$'\t' -k5,5 -k4,4 "$OUT.rows"
} >"$OUT"
rm "$OUT.rows"
column -t -s$'\t' "$OUT"
