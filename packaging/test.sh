#!/bin/sh
# Installs each package in <dist> in a clean container (debian:stable, AL2023 minimal, alpine)
# and runs roundtrip.sh there; with install.sh in <dist>, also runs it in ubuntu against <dist>
# served on 127.0.0.1. Needs docker that may run --privileged, and python3 for the server.
# Usage: packaging/test.sh <dist dir> <version> <x86_64|aarch64> [install-only]
set -eu

DIST=$(realpath "$1")
VERSION=$2
ARCH=$3
MODE=${4:-all}
HERE=$(realpath "$(dirname "$0")")
PORT=$((20000 + $$ % 20000))
failed=0

main() {
	[ "$MODE" = install-only ] || packages
	[ -f "$DIST/install.sh" ] && installer
	[ "$failed" = 0 ] || exit 1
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
	if docker run --rm --privileged --network host -v "$DIST:/dist:ro" -v "$HERE:/packaging:ro" \
		"$image" sh -c "$install >/dev/null && sh /packaging/roundtrip.sh $VERSION $PORT $((PORT + 1))" \
		>"$DIST/test-$name.log" 2>&1; then
		echo "pass $name on $image: $(tail -1 "$DIST/test-$name.log")"
	else
		echo "FAIL $name on $image: see $DIST/test-$name.log"
		failed=1
	fi
}

main
