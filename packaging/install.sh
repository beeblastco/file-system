#!/bin/sh
# Installs file-system from a GitHub release. The release writes its version and the SHA-256 of
# every file into this script, so a file whose hash differs is refused, mirror or not.
# FILE_SYSTEM_BASE_URL serves the files from a mirror. FILE_SYSTEM_STATIC=1 installs the static
# binary.
set -eu

VERSION="@VERSION@"
BASE_URL="${FILE_SYSTEM_BASE_URL:-https://github.com/beeblastco/file-system/releases/download/v$VERSION}"

main() {
	case "$VERSION" in
	*@*) die "this is the template: use install.sh from a release" ;;
	esac
	case "$(uname -s)" in
	Linux) ;;
	*) die "file-system runs on Linux only" ;;
	esac
	case "$(uname -m)" in
	x86_64 | amd64) arch=x86_64 ;;
	aarch64 | arm64) arch=aarch64 ;;
	*) die "no build for $(uname -m)" ;;
	esac
	sudo=""
	if [ "$(id -u)" != 0 ]; then
		command -v sudo >/dev/null || die "run as root or install sudo"
		sudo=sudo
	fi
	work=$(mktemp -d)
	trap 'rm -rf "$work"' EXIT

	if [ "${FILE_SYSTEM_STATIC:-0}" = 1 ]; then
		install_static
	elif command -v dpkg >/dev/null && command -v apt-get >/dev/null; then
		fetch "file-system-$VERSION-$arch.deb"
		$sudo apt-get update -qq
		$sudo apt-get install -y -qq "$work/file-system-$VERSION-$arch.deb"
	elif command -v rpm >/dev/null && package_tool=$(first microdnf dnf yum zypper); then
		fetch "file-system-$VERSION-$arch.rpm"
		case "$package_tool" in
		# microdnf installs only by name: dependencies first, then the file with rpm.
		microdnf) $sudo microdnf install -y fuse3 ca-certificates && $sudo rpm -U "$work/file-system-$VERSION-$arch.rpm" ;;
		zypper) $sudo zypper --non-interactive install --allow-unsigned-rpm "$work/file-system-$VERSION-$arch.rpm" ;;
		*) $sudo "$package_tool" install -y "$work/file-system-$VERSION-$arch.rpm" ;;
		esac
	elif command -v apk >/dev/null; then
		fetch "file-system-$VERSION-$arch.apk"
		$sudo apk add --no-cache --allow-untrusted "$work/file-system-$VERSION-$arch.apk"
	else
		install_static
	fi
	echo "file-system $VERSION installed at $(command -v file-system)"
}

# Puts the static binary in /usr/local/bin, and mount.file-system for mount(8) and fstab in /sbin.
# Mounting also needs fusermount3 from fuse3.
install_static() {
	fetch "file-system-$arch-unknown-linux-musl"
	$sudo install -m 0755 "$work/file-system-$arch-unknown-linux-musl" /usr/local/bin/file-system
	$sudo ln -sf /usr/local/bin/file-system /sbin/mount.file-system
	command -v fusermount3 >/dev/null || echo "file-system: install fuse3 to mount: fusermount3 is missing" >&2
}

checksums() {
	cat <<'SUMS'
@CHECKSUMS@
SUMS
}

die() {
	echo "file-system install: $*" >&2
	exit 1
}

# Downloads one release file into $work and stops unless its SHA-256 is the one written above.
fetch() {
	expected=$(checksums | awk -v name="$1" '$2 == name || $2 == "*" name { print $1 }')
	[ -n "$expected" ] || die "no checksum for $1 in this script"
	if command -v curl >/dev/null; then
		curl -fsSL --proto '=https,http' -o "$work/$1" "$BASE_URL/$1"
	elif command -v wget >/dev/null; then
		wget -q -O "$work/$1" "$BASE_URL/$1"
	else
		die "install curl or wget"
	fi
	actual=$(sha256 "$work/$1")
	[ "$actual" = "$expected" ] || die "$1 has SHA-256 $actual, expected $expected: refusing it"
}

first() {
	for tool in "$@"; do
		command -v "$tool" >/dev/null && echo "$tool" && return 0
	done
	return 1
}

sha256() {
	if command -v sha256sum >/dev/null; then
		sha256sum "$1" | awk '{ print $1 }'
	elif command -v shasum >/dev/null; then
		shasum -a 256 "$1" | awk '{ print $1 }'
	else
		openssl dgst -sha256 -r "$1" | awk '{ print $1 }'
	fi
}

main "$@"
