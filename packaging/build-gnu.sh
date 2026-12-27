#!/bin/sh
# Builds the glibc binary in Amazon Linux 2023, so it runs wherever glibc is 2.34 or newer. test.sh
# checks that it asks for nothing newer.
# Usage: packaging/build-gnu.sh <out file>. Needs docker; builds for the arch of this machine. The
# binary names the commit in FILE_SYSTEM_COMMIT, or "unknown".
set -eu

IMAGE=public.ecr.aws/amazonlinux/amazonlinux:2023@sha256:9e9af0f7601231ecd771b27e649d6a6e857f3b527d269950c648cc5eaf4cfa1f
OUT=$(realpath "$1")
SOURCE=$(realpath "$(dirname "$0")/..")

docker run --rm --network host -v "$SOURCE:/src:ro" -v "$(dirname "$OUT"):/out" -w /src \
	-e CARGO_TARGET_DIR=/target -e FILE_SYSTEM_COMMIT "$IMAGE" sh -euc "
dnf install -y -q gcc gcc-c++ make cmake tar gzip >/dev/null
curl --proto '=https' --tlsv1.2 -fsSL -o /rustup.sh https://sh.rustup.rs
sh /rustup.sh -y -q --profile minimal --default-toolchain stable
/root/.cargo/bin/cargo build --release --locked
install -o $(id -u) -g $(id -g) -m 0755 /target/release/file-system '/out/$(basename "$OUT")'"
