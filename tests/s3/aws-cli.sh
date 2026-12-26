#!/usr/bin/env bash
# The official AWS CLI against `file-system serve --s3-listen`, next to a FUSE mount of the same
# disk: ls, cp, multipart, sync, presign, virtual-hosted style, rm, and that the mount sees what S3
# wrote and S3 reads what the mount wrote right after fsync. Uses `aws` when installed, else a
# pinned amazon/aws-cli container. Writes s3-results.tsv and fails on any failed check.
# Needs /dev/fuse, fusermount3, curl, python3. Run from the repository root after
# `cargo build --release`.
set -euo pipefail

AWS_IMAGE=amazon/aws-cli:2.43.7@sha256:7c55c4b0a46756763006bc78766dcbcbb30f1642f26a5ec73b31af255bff12bd
WORK=$(mktemp -d)
RESULTS=$(realpath -m "${RESULTS:-s3-results.tsv}")
: >"$RESULTS"
# shellcheck source=tests/posix/lib.sh
. tests/posix/lib.sh
S3=$(free_address)
SERVE_ARGS=(--s3-listen "$S3" --s3-domain localhost)

main() {
	trap 'file_system_down; rm -rf "$WORK"' EXIT
	file_system_up
	local key
	key=$(curl -sf -X POST -H "Authorization: Bearer $FILE_SYSTEM_ADMIN_SECRET" "http://$ADMIN/v1/disks/bench/s3-keys")
	AWS_ACCESS_KEY_ID=$(field "$key" access_key_id)
	AWS_SECRET_ACCESS_KEY=$(field "$key" secret_access_key)
	export AWS_ACCESS_KEY_ID AWS_SECRET_ACCESS_KEY AWS_DEFAULT_REGION=us-east-1
	export AWS_EC2_METADATA_DISABLED=true AWS_CONFIG_FILE=$WORK/aws-config AWS_SHARED_CREDENTIALS_FILE=$WORK/none
	: >"$AWS_CONFIG_FILE"
	ENDPOINT=http://$S3
	cd "$WORK"
	aws --version >&2

	check ls-buckets ls_buckets
	check cp-up-and-down cp_up_and_down
	check multipart multipart
	check sync sync_both_ways
	check presign presign
	check virtual-hosted virtual_hosted
	check mount-sees-s3 mount_sees_s3
	check s3-reads-mount-after-fsync s3_reads_mount
	check rm-recursive rm_recursive
	cd - >/dev/null
	awk -F'\t' '{ count[$2]++ } END { printf "pass %d, fail %d\n", count["pass"], count["fail"] }' "$RESULTS"
	! grep -q "	fail	" "$RESULTS"
}

aws() {
	if command -v aws >/dev/null; then
		command aws "$@"
	else
		docker run --rm --network host -v "$WORK:$WORK" -w "$PWD" -e AWS_ACCESS_KEY_ID \
			-e AWS_SECRET_ACCESS_KEY -e AWS_DEFAULT_REGION -e AWS_EC2_METADATA_DISABLED \
			-e AWS_CONFIG_FILE -e AWS_SHARED_CREDENTIALS_FILE "$AWS_IMAGE" "$@"
	fi
}

# check <name> <function>: runs the function in a subshell that stops at its first failing
# command, and records whether it passed.
check() {
	local status=0
	(
		set -e
		"$2"
	) >"$WORK/$1.log" 2>&1 || status=$?
	if [ "$status" = 0 ]; then
		record "$1" pass
	else
		record "$1" fail "$(tail -3 "$WORK/$1.log" | tr '\n\t' '  ')"
	fi
}

cp_up_and_down() {
	echo "hello over s3" >small.txt
	aws s3 cp small.txt s3://bench/docs/small.txt --endpoint-url "$ENDPOINT"
	aws s3 cp s3://bench/docs/small.txt got.txt --endpoint-url "$ENDPOINT"
	cmp small.txt got.txt
	grep -q "small.txt" <<<"$(aws s3 ls s3://bench/docs/ --endpoint-url "$ENDPOINT")"
}

field() {
	python3 -c 'import json, sys; print(json.loads(sys.argv[1])[sys.argv[2]])' "$1" "$2"
}

ls_buckets() {
	grep -qw bench <<<"$(aws s3 ls --endpoint-url "$ENDPOINT")"
}

mount_sees_s3() {
	echo "written over s3" >from-s3.txt
	aws s3 cp from-s3.txt s3://bench/from-s3.txt --endpoint-url "$ENDPOINT"
	for _ in $(seq 100); do
		[ "$(cat "$MNT/from-s3.txt" 2>/dev/null)" = "written over s3" ] && return 0
		sleep 0.05
	done
	echo "the mount does not see from-s3.txt"
	return 1
}

multipart() {
	head -c 40000000 /dev/urandom >big.bin
	aws s3 cp big.bin s3://bench/big.bin --endpoint-url "$ENDPOINT" --debug 2>debug.log
	grep -q "CreateMultipartUpload" debug.log
	aws s3 cp s3://bench/big.bin big.out --endpoint-url "$ENDPOINT"
	cmp big.bin big.out
}

presign() {
	local url
	url=$(aws s3 presign s3://bench/docs/small.txt --expires-in 60 --endpoint-url "$ENDPOINT")
	[ "$(curl -sf "$url")" = "hello over s3" ]
	! curl -sf "${url/small.txt/other.txt}"
}

rm_recursive() {
	aws s3 rm s3://bench/tree/ --recursive --endpoint-url "$ENDPOINT"
	[ -z "$(aws s3 ls s3://bench/tree/ --recursive --endpoint-url "$ENDPOINT")" ]
}

s3_reads_mount() {
	python3 -c '
import os, sys
fd = os.open(sys.argv[1], os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o644)
os.write(fd, b"written on the mount\n")
os.fsync(fd)
os.close(fd)
' "$MNT/from-mount.txt"
	[ "$(aws s3 cp s3://bench/from-mount.txt - --endpoint-url "$ENDPOINT")" = "written on the mount" ]
}

sync_both_ways() {
	mkdir -p tree/a/b back
	echo one >tree/a/one
	echo two >tree/a/b/two
	echo three >"tree/sp ace+plus.txt"
	aws s3 sync tree s3://bench/tree --endpoint-url "$ENDPOINT"
	aws s3 sync s3://bench/tree back --endpoint-url "$ENDPOINT"
	diff -r tree back
	[ "$(cat "$MNT/tree/a/b/two")" = two ]
}

virtual_hosted() {
	printf '[default]\ns3 =\n  addressing_style = virtual\n' >virtual-config
	AWS_CONFIG_FILE=$WORK/virtual-config aws s3 cp small.txt s3://bench/virtual.txt \
		--endpoint-url "http://localhost:${S3##*:}" --debug 2>virtual.log
	grep -q "url=http://bench.localhost:" virtual.log
	[ "$(cat "$MNT/virtual.txt")" = "hello over s3" ]
}

main
