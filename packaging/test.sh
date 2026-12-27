#!/bin/sh
# Tests what is in <dist> in clean containers, with roundtrip.sh in each. `gnu`: the glibc binary
# asks for nothing newer than glibc 2.34 and runs in AL2023. `musl`: each package installs in
# debian:stable, AL2023 minimal and alpine. `install`: install.sh works in ubuntu and AL2023
# minimal against <dist> served on 127.0.0.1.
# Needs docker that may run --privileged, objdump for `gnu` and python3 for `install`.
# Usage: packaging/test.sh <dist dir> <version> <x86_64|aarch64> <gnu|musl|install>
set -eu

DIST=$(realpath "$1")
VERSION=$2
ARCH=$3
WHAT=$4
HERE=$(realpath "$(dirname "$0")")
PORT=$((20000 + $$ % 20000))
failed=0

main() {
	case "$WHAT" in
	gnu) gnu ;;
	musl) packages ;;
	install) installer ;;
	*) echo "unknown test $WHAT" >&2 && exit 1 ;;
	esac
	[ "$failed" = 0 ] || exit 1
}

gnu() {
	binary=file-system-$ARCH-unknown-linux-gnu
	newest=$(objdump -T "$DIST/$binary" | grep -o 'GLIBC_[0-9.]*' | sort -uV | tail -1)
	if [ -n "$newest" ] && [ "$(printf '%s\n' GLIBC_2.34 "$newest" | sort -V | tail -1)" = GLIBC_2.34 ]; then
		echo "pass $binary needs $newest"
	else
		echo "FAIL $binary needs ${newest:-an unknown glibc}, expected GLIBC_2.34 at most"
		failed=1
	fi
	check gnu public.ecr.aws/amazonlinux/amazonlinux:2023 \
		"dnf install -y -q fuse3 && install /dist/$binary /usr/local/bin/file-system"
}

# install.sh against <dist> served on 127.0.0.1, then against a copy whose .deb is damaged,
# which it must refuse.
installer() {
	base=http://127.0.0.1:$((PORT + 10))
	python3 -m http.server --bind 127.0.0.1 --directory "$DIST" "$((PORT + 10))" >/dev/null 2>&1 &
	server=$!
	check install.sh ubuntu:latest \
		"apt-get update -qq && apt-get install -y -qq curl && FILE_SYSTEM_BASE_URL=$base sh /dist/install.sh"
	check install.sh-microdnf public.ecr.aws/amazonlinux/amazonlinux:2023-minimal \
		"FILE_SYSTEM_BASE_URL=$base sh /dist/install.sh"
	kill "$server"
	damaged=$(mktemp -d)
	cp "$DIST"/file-system-"$VERSION"-"$ARCH".deb "$damaged/"
	printf x >>"$damaged/file-system-$VERSION-$ARCH.deb"
	python3 -m http.server --bind 127.0.0.1 --directory "$damaged" "$((PORT + 11))" >/dev/null 2>&1 &
	server=$!
	if docker run --rm --network host -v "$DIST:/dist:ro" ubuntu:latest sh -c \
		"apt-get update -qq && apt-get install -y -qq curl >/dev/null && FILE_SYSTEM_BASE_URL=http://127.0.0.1:$((PORT + 11)) sh /dist/install.sh" \
		>"$DIST/test-damaged.log" 2>&1 || ! grep -q "refusing it" "$DIST/test-damaged.log"; then
		echo "FAIL install.sh took a damaged .deb: see $DIST/test-damaged.log"
		failed=1
	else
		echo "pass install.sh refuses a damaged .deb: $(grep -o 'file-system-.*refusing it' "$DIST/test-damaged.log" | cut -c1-60)..."
	fi
	kill "$server"
	rm -rf "$damaged"
}

packages() {
	check deb debian:stable \
		"apt-get update -qq && apt-get install -y -qq curl /dist/file-system-$VERSION-$ARCH.deb"
	check rpm public.ecr.aws/amazonlinux/amazonlinux:2023-minimal \
		"microdnf install -y fuse3 ca-certificates && rpm -U /dist/file-system-$VERSION-$ARCH.rpm"
	check apk alpine:latest \
		"apk add --no-cache --allow-untrusted curl /dist/file-system-$VERSION-$ARCH.apk"
}

# Runs <install> then roundtrip.sh in a fresh <image>; prints one result line per case.
check() {
	name=$1
	image=$2
	install=$3
	PORT=$((PORT + 2))
	if docker run --rm --privileged --network host -e FILE_SYSTEM_COMMIT -v "$DIST:/dist:ro" -v "$HERE:/packaging:ro" \
		"$image" sh -c "$install >/dev/null && sh /packaging/roundtrip.sh $VERSION $PORT $((PORT + 1))" \
		>"$DIST/test-$name.log" 2>&1; then
		echo "pass $name on $image: $(tail -1 "$DIST/test-$name.log")"
	else
		echo "FAIL $name on $image: see $DIST/test-$name.log"
		failed=1
	fi
}

main
