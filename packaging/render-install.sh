#!/bin/sh
# Writes the install.sh of one release: its version and the SHA-256 of each file in SHA256SUMS.
# Usage: packaging/render-install.sh <version> <SHA256SUMS> > install.sh
set -eu

awk -v version="$1" -v sums="$2" '
	$0 == "@CHECKSUMS@" { while ((getline line < sums) > 0) print line; next }
	{ gsub(/@VERSION@/, version); print }
' "$(dirname "$0")/install.sh"
