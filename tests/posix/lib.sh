# Sourced by tests/posix/*.sh and bench/workloads.sh: one `file-system serve` on a file:// store under
# $WORK, one `file-system mount` of its disk `bench`, and the result rows of a run.

FILE_SYSTEM=$(realpath "${FILE_SYSTEM:-target/release/file-system}")
export FILE_SYSTEM_TOKEN_SECRET=posix-token-secret-at-least-32-bytes
export FILE_SYSTEM_ADMIN_SECRET=posix-admin-secret-at-least-32-bytes
SERVE_PID=
MOUNT_PID=
MNT=

die() {
	echo "$*" >&2
	exit 1
}

free_address() {
	python3 -c 'import socket; s = socket.socket(); s.bind(("127.0.0.1", 0)); print("127.0.0.1:%d" % s.getsockname()[1])'
}

# Starts the server in $WORK, creates disk `bench` with an open root, and mounts it at $MNT.
# The array SERVE_ARGS holds more `file-system serve` flags.
file_system_up() {
	# Ubuntu 26.04 lets fusermount3 mount in /tmp, not in /var/tmp.
	MNT=$(mktemp -d /tmp/file-system-mnt.XXXX)
	LISTEN=$(free_address)
	ADMIN=$(free_address)
	"$FILE_SYSTEM" serve --listen "$LISTEN" --admin "$ADMIN" --data-dir "$WORK/data" \
		--store "file://$WORK/store" ${SERVE_ARGS[@]+"${SERVE_ARGS[@]}"} >"$WORK/serve.log" 2>&1 &
	SERVE_PID=$!
	for _ in $(seq 200); do
		curl -sf "http://$ADMIN/healthz" >/dev/null && break
		sleep 0.05
	done
	curl -sf -X PUT -H "Authorization: Bearer $FILE_SYSTEM_ADMIN_SECRET" \
		"http://$ADMIN/v1/disks/bench?mode=511" >/dev/null || die "cannot create the disk"
	file_system_mount
}

# Mounts disk `bench` at $MNT with a cache of its own, so the mount starts cold. The array
# MOUNT_ARGS holds more `file-system mount` flags.
file_system_mount() {
	local cache
	cache=$(mktemp -d "$WORK/cache.XXXX")
	FILE_SYSTEM_TOKEN=$("$FILE_SYSTEM" token bench 86400) "$FILE_SYSTEM" mount --server "$LISTEN" \
		--cache-dir "$cache" ${MOUNT_ARGS[@]+"${MOUNT_ARGS[@]}"} "$MNT" 2>>"$WORK/mount.log" &
	MOUNT_PID=$!
	for _ in $(seq 400); do
		mountpoint -q "$MNT" && return
		sleep 0.05
	done
	die "the mount did not come up: $(tail -3 "$WORK/mount.log")"
}

file_system_unmount() {
	[ -n "$MOUNT_PID" ] || return 0
	for _ in $(seq 100); do
		fusermount3 -u "$MNT" 2>/dev/null && break
		sleep 0.1
	done
	mountpoint -q "$MNT" && fusermount3 -uz "$MNT"
	wait "$MOUNT_PID" || true
	MOUNT_PID=
}

file_system_down() {
	file_system_unmount
	if [ -n "$SERVE_PID" ]; then
		kill "$SERVE_PID" 2>/dev/null || true
		wait "$SERVE_PID" 2>/dev/null || true
		SERVE_PID=
	fi
	[ -z "$MNT" ] || rmdir "$MNT"
	MNT=
}

# Appends a row to $RESULTS: name, pass|fail|skip, detail.
record() {
	printf '%s\t%s\t%s\n' "$1" "$2" "${3:-}" | tee -a "$RESULTS"
}

# Turns each failure listed in known-skips.tsv into a skip with its reason, and fails when any
# other failure is left. A listed check that passed is reported, so the list can shrink.
check_results() {
	local known=$1 failed=0 name status detail reason
	local checked
	checked=$(mktemp)
	while IFS=$'\t' read -r name status detail; do
		reason=$(awk -F'\t' -v name="$name" '$1 == name { print $2 }' "$known")
		if [ "$status" = fail ] && [ -n "$reason" ]; then
			status=skip
			detail="$reason ($detail)"
		elif [ "$status" = pass ] && [ -n "$reason" ]; then
			echo "known skip passes now, take it off $known: $name"
		elif [ "$status" = fail ]; then
			echo "FAILED: $name $detail"
			failed=1
		fi
		printf '%s\t%s\t%s\n' "$name" "$status" "$detail" >>"$checked"
	done <"$RESULTS"
	cat "$checked" >"$RESULTS"
	rm "$checked"
	awk -F'\t' '{ count[$2]++ } END { printf "pass %d, skip %d, fail %d\n", count["pass"], count["skip"], count["fail"] }' "$RESULTS"
	return "$failed"
}
