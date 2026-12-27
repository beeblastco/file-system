# `file-system session`: a sandbox's mount, from start to end

For a program that starts, saves and ends mounts in sandboxes it does not trust to stay up. Every command knows how the mount stands, works on one mount point at a time, and never ends a mount that could still save, unless told to with `--discard`.

```
FILE_SYSTEM_TOKEN=<token> file-system session up --server <host:port> [--tls] <mountpoint>
file-system session flush  <mountpoint> | --all <root>
file-system session status <mountpoint> | --all <root>
file-system session down [--stop-users <seconds>] [--discard] [--clear] <mountpoint> | --all <root>
file-system session exec <mountpoint> -- <command> [<argument>...]
```

A `<mountpoint>` has a name: an empty path, `.`, `..` and `/` are refused with 7, and so is an empty `<root>`.

Every command but `exec` takes `--ack <notice id>`, `--timeout <seconds>` (default 30, for each mount) and `--json`. `up` takes `--token-file <path>` instead of `FILE_SYSTEM_TOKEN`. A token is never an argument and never in a log.

- `up` leaves the mount up and gives it the new token. A mount for another server, disk, session (`sub`), root or right to write, all read from the token, saves what it holds and is replaced. So is one that lost its place or died. It makes the mount point and its parents. When it gives up (5) on a mount that is still starting, that mount may come up later: the next `up` then ends the work, so it says `fresh` and moves aside what lies under the mount.
- `flush` returns once everything written before it is on the server. Where no workspace was ever mounted it answers 7: nothing was saved.
- `status` asks the server first, for at most a second.
- `down` saves, unmounts and waits until the mount process is gone. It refuses while a process uses the mount. With `--stop-users` it first ends those processes (SIGTERM, SIGKILL after half the time), but never itself or the processes it runs under. `--clear` then removes the mount point and the folder with the token, also for a mount that is long gone, once every mount is down. It also finishes a `--clear` that was stopped half-way. A folder with files in it where no session ever was is left alone, by every `down`.
- `--all <root>` takes every file-system mount of this user on the machine (as root, of every user), wherever it is mounted, and every mount point below `<root>` where one was. A `<root>` that is not there is no error. It looks for those that are no longer mounted down to 8 directories below `<root>`, not inside other mounts. A directory that vanishes meanwhile is passed over, and so is one this user may not enter, as no mount of this user can be in it. One this user may enter and not list is an error (7).
- `--all` leaves a file-system mount alone that no session command started, or whose folder it cannot reach. It is in the answer as `foreign`, with an `error`. Below `<root>` it is a 7, elsewhere it does not count.
- A bind mount of a workspace is `foreign` too, and does not count anywhere: the workspace's own mount answers for what is written through it. It does not hold that mount busy, and `down` does not see who uses it. `down` saves what was written through it and ends the mount, after which the bind mount is still there and every use of it is an error (`ENOTCONN`). Nobody unmounts it: below `<root>`, the next `--all` finds it as a mount it knows nothing of, a 7.
- `down --discard` gives up what is not saved. It tries to save for half of `--timeout`, then ends the mount whatever it takes, also one that is frozen or in use. When something was or may have been unsent it writes the notice that says so and exits 3, else 0. Only a caller who decided to give the changes up passes it: no command does this by itself.
- `exec` becomes the command, standing in the workspace, or does not run it and exits 125. The command counts as a user of the mount until it ends, wherever it goes. It does not see `FILE_SYSTEM_TOKEN`.

## Exit codes

| Code | Means | Do |
| ---- | ----- | -- |
| 0 | Done. For `up`: the mount is up. A loss before it is in `notice`. | Read `notice`. |
| 3 | Writes are lost, and nobody has acknowledged that. Trying again saves nothing. | Tell someone, then `--ack`. |
| 4 | A process uses the mount. | Stop it, or `--stop-users`. |
| 5 | Not now. Nothing was given up: the mount still holds what it could not save. For `up` also: the server cannot be reached, or the token could not be written beside a mount that goes on. | Try again. |
| 6 | Root has to make the folders in `needs_root` and give them to this user. | Do that, then `up` again. |
| 7 | Anything else: bad arguments, the server refused the token, a folder could not be read. | Read `error`. |

With `--all` the highest code wins.

## JSON

`--json` prints one object, and with `--all` `{"mounts": [...]}` with one for each mount:

```json
{
  "mount": "/ws/a",
  "state": "up",
  "fresh": true,
  "saved": false,
  "lost": true,
  "notice": { "id": 1797932929466874, "text": "the mount ended while it held changes ..." },
  "in_use": [{ "pid": 41, "command": "node" }],
  "needs_root": [],
  "error": null
}
```

`saved` is true when at this moment nothing is unsent and no loss is unacknowledged. After a `flush` that exits 0 it can be false: something wrote again since. `state` is `up`, `down`, `dead` (killed, still mounted), `lost` (takes no more writes), `cut off` (the server does not answer the mount), `silent` (the mount does not answer), `sending` (unmounted, not done), `starting`, `foreign` (not from here, left alone) or `unknown`. `fresh` is true when this `up` made a new mount or ended the work of one that gave up on it, and false when it found one that goes on; it is false for every other command. `in_use` is filled when the code is 4.

A notice comes back with every command until `--ack <id>`, which acknowledges that loss and older ones, not newer ones. `down --clear` tells it one last time.

A notice also tells of files that were written into the bare mount point while no workspace was mounted there. They never reached the workspace, so `lost` is true. `up`, once it has made a mount, and `down`, once none is left, move them into `<name>.aside-<number>` beside the mount point. The notice says where and names the first 20. So `down` exits 3 for them until that notice is acknowledged, and not again. Nothing deletes them. `status` and `flush` do not look for them.

## Every state times every command

`tests/session.rs` brings a real mount into each state and runs each command on it. "Unsent" means it holds a change the server lacks.

| State | `status` | `flush` | `up` | `down` | `down --discard` |
| ----- | -------- | ------- | ---- | ------ | -- |
| never mounted | 0 down | 7 down | 0 up | 0 down | 0 down |
| idle | 0 up | 0 up | 0 up | 0 down | 0 down |
| just wrote | 0 up | 0 up | 0 up | 0 down | 0 down |
| in use | 0 up | 0 up | 0 up | 4 up | 0 down |
| cut off | 5 cut off | 0 up | 5 cut off | 0 down | 0 down |
| cut off, unsent | 5 cut off | 5 silent | 5 cut off | 5 silent | 3 down |
| disk deleted (in the trash), unsent | 5 cut off | 5 cut off | 5 cut off | 5 cut off | 3 down |
| disk full, unsent | 3 up, notice | 3 up, notice | 0 up, notice | 3 down | 3 down |
| lost its place, unsent | 3 lost | 3 dead | 0 up, notice | 3 down | 3 down |
| refused by the server for good (session revoked, disk purged), unsent | 3 lost | 3 dead | 0 up, notice | 3 down | 3 down |
| disk deleted and made again | 0 dead | 0 dead | 0 up | 0 down | 0 down |
| disk deleted and made again, unsent | 3 dead | 3 dead | 0 up, notice | 3 down | 3 down |
| killed | 0 dead | 0 dead | 0 up | 0 down | 0 down |
| killed, unsent | 3 dead | 3 dead | 0 up, notice | 3 down | 3 down |
| sandbox restarted | 0 down | 0 down | 0 up | 0 down | 0 down |
| sandbox restarted, unsent | 3 down | 3 down | 0 up, notice | 3 down | 3 down |
| frozen (SIGSTOP), unsent or not | 5 silent | 5 silent | 5 silent | 5 silent | 3 down |
| unmounted by hand | 0 down | 0 down | 0 up | 0 down | 0 down |
| unmounted by hand, unsent | 5 sending | 5 sending | 5 sending | 5 sending | 3 down |

A disk that is full drops only what does not fit, and names it in the notice ("the disk is over its limit"): the mount goes on, and once the notice is acknowledged every command answers 0 again. A disk in the trash can come back, so a mount of it gives nothing up: it says "the workspace was deleted" in `error`, refuses every new change with ENODEV, and after an undelete the next `up` with a new token has it save what it held. A mount made or open while the disk is immutable is `up`: it refuses changes with EROFS and writes again after the thaw.

Refused for good with nothing unsent, a mount is `5 cut off` in `status`, saves nothing and tells no loss; `up` starts a new one, and says what the server says when that fails (7). A mount unmounted by hand that cannot reach its server gives up by itself after 15 s, which is then a loss.

After every 5 the test lets the mount go on, runs `down` and finds the change on the server. An `up` after a kill takes about 5 s: the server keeps a killed writer's place that long.

## How it knows

The folder `.<name>.file-system` beside the mount point (0700) holds the token, cache, log, socket, locks, the mark and the notices.

- Alive means a lock is held. The mount process has it as its standard input for as long as it lives, so there is no pid to go stale and a restart ends it.
- `begun` is there from the start of a mount until an `up` has moved aside what lay in the mount point and says `fresh`. The mount keeps the folder it covers open, as nobody else can reach it, and moves the files when `up` asks.
- The mark says the mount holds changes. It is on disk before a write is answered, and gone once the server has everything: at most about 1.2 s later, or with the next `flush`. A dead mount with a mark becomes a notice. A mount killed within that second is reported although nothing was lost.
- A mount that loses changes while it lives writes the notice itself, with the files. So does one whose server says for good that it may never save again: its session is revoked, or its disk is purged or was never there. A lost connection, an expired token, a refused address and a disk in the trash are not that: the mount keeps what it holds and tries again every second. Programs do not wait for it: once the server has said so for 5 s (30 s for an expired token) what needs the server fails, with ENODEV for a deleted disk and EACCES otherwise. Only a server that does not answer is waited for.
- A disk made again under the id of a purged one is another disk. The mount of the old one hears that when it comes back: it writes down what it held as lost and ends, so nothing of the old disk is shown or sent, and `up` starts a new mount.
- A mount ends by itself when asked to `quit`, and only with nothing unsent, or once it is unmounted. One that is unmounted here but kept alive by a process with a copy of the mount namespace, or with a file still open, is asked too: that process gets an error from then on.
- A mount that ends and could not save what it held writes a notice that names the files.
- A mount gives up its changes to a disk that is gone only when the server says so for 5 s, as a server that has just started may not know it yet.
- No command but `down --discard` sends it a signal.

## Limits

- Files in the bare mount point that this user may not move, such as a folder root made there, or that are on another file system mounted there, make `up` and `down` answer 7 and name the file. Root has to move them.
- A mount that is frozen for good, or cut off from a server that never comes back, stays a 5 until someone passes `down --discard`.
- A user who is not root needs `fusermount3`, and `down` cannot name a process of another user, only say, at the end of `--timeout`, that there is one.
- What a program wrote through a shared `mmap` and never synced is with the kernel, not the mount: `flush` and `down` save it, but a kill can lose it without a notice.
- A machine that loses power keeps the mark only as far as its disk keeps what was synced.
