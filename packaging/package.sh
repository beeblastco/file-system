#!/bin/sh
# Builds file-system-<version>-<arch>.deb, .rpm and .apk from a static musl binary into <out dir>.
# Usage: packaging/package.sh <binary> <version> <x86_64|aarch64> <out dir>. Needs nfpm.
set -eu

WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT
cp "$1" "$WORK/file-system"
VERSION=$2
ARCH=$3
OUT=$(realpath "$4")
case "$ARCH" in
x86_64) NFPM_ARCH=amd64 ;;
aarch64) NFPM_ARCH=arm64 ;;
*)
	echo "unknown arch $ARCH" >&2
	exit 1
	;;
esac
export VERSION NFPM_ARCH
cp "$(dirname "$0")/nfpm.yaml" "$(dirname "$0")/file-system-mount@.service" "$(dirname "$0")/../LICENSE.md" "$WORK/"
cd "$WORK"
for format in deb rpm apk; do
	nfpm package --config nfpm.yaml --packager "$format" \
		--target "$OUT/file-system-$VERSION-$ARCH.$format"
done
