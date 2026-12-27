# Containers and sandbox platforms

A mount of the Broods file system is a FUSE mount, so it runs wherever the container may open `/dev/fuse` and mount: Docker with `--device /dev/fuse --cap-add SYS_ADMIN` (or `--privileged`), and sandboxes whose VM gives the guest a kernel of its own. It has no Docker volume plugin: mount inside the container, as below. Only the Linux recipes were run here (`packaging/mount-helper-test.sh`); the rest are not checked.

Every recipe has the same three parts:

1. The token as a file, from the platform's secret store, so it can be replaced without a remount (`--token-file`), or a workload identity the disk trusts (`--disk` with `--oidc-token-file` or `--aws-iam`, see the README).
2. Mount when the container starts, in the background, and wait until it is mounted.
3. Unmount on SIGTERM with `umount <mountpoint>`, as root: the mount ships what it kept back before it exits. Not with `fusermount3 -u`, which a host with Ubuntu 26.04 refuses for most folders, also in a container (see Install in the README). A platform that kills without SIGTERM loses what was not fsynced; fsync what must survive.

`entrypoint.sh` for an image with `file-system` and `fuse3` installed:

```sh
#!/bin/sh
set -e
mkdir -p /data
file-system mount --server "$FILE_SYSTEM_SERVER" --token-file /run/secrets/file-system-token \
  --cache-dir /var/cache/file-system $FILE_SYSTEM_MOUNT_FLAGS /data &
until mountpoint -q /data; do sleep 0.1; done
trap 'umount /data; wait' TERM INT
"$@" &
wait $!
```

## Docker Compose

```yaml
services:
  agent:
    image: my-agent-with-file-system
    entrypoint: ["/entrypoint.sh"]
    command: ["python", "agent.py"]
    devices: ["/dev/fuse"]
    cap_add: ["SYS_ADMIN"]
    security_opt: ["apparmor:unconfined"]
    environment:
      FILE_SYSTEM_SERVER: file-system.internal:7070
      FILE_SYSTEM_MOUNT_FLAGS: --tls
    secrets: [file-system-token]
    stop_grace_period: 30s
secrets:
  file-system-token:
    file: ./file-system.token
```

Several services may mount one disk and write at once; add `--exclusive` to the one that should write alone.

## Google Cloud Run

The second-generation execution environment allows FUSE (not checked here). Put the token in Secret Manager mounted as a file, use the entrypoint above, and keep the work within the 10 s Cloud Run gives after SIGTERM; with several instances, every instance mounts and writes the same disk.

## Modal, Blaxel and Fly.io Sprites

Install `file-system` and `fuse3` in the sandbox image (`install.sh` or the package), pass the token as a secret file, and run the entrypoint above or `mount.file-system` from the sandbox's start command. This needs a sandbox where root may open `/dev/fuse` and mount; whether each platform allows that was not checked here. A sandbox that pauses keeps its mount: while it is paused another mount that wants to write passes over it after 5 s, and it joins again when it resumes, read-only if it lost changes meanwhile.

## VMs (exe.dev, EC2, any Linux VM)

Use fstab or `file-system-mount@.service` from [linux.md](linux.md), so the disk is mounted at boot. `broods machine` mounts Broods workspaces during runs on its own.
