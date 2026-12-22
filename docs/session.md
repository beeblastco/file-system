# `byeol session`: a sandbox's mount, from start to end

For a program that starts, saves and ends mounts in sandboxes it does not trust to stay up. Every command knows how the mount stands, works on one mount point at a time, and never ends a mount that could still save, unless told to with `--discard`.

```
BYEOL_TOKEN=<token> byeol session up --server <host:port> [--tls] <mountpoint>
byeol session flush  <mountpoint> | --all <root>
byeol session status <mountpoint> | --all <root>
byeol session down [--stop-users <seconds>] [--discard] [--clear] <mountpoint> | --all <root>
byeol session exec <mountpoint> -- <command> [<argument>...]
```

Every command but `exec` takes `--ack <notice id>`, `--timeout <seconds>` (default 30, for each mount) and `--json`. `up` takes `--token-file <path>` instead of `BYEOL_TOKEN`. A token is never an argument and never in a log.

- `up` leaves the mount up and gives it the new token. A mount for another server, disk, session (`sub`), root or right to write, all read from the token, saves what it holds and is replaced. So is one that lost its place or died. It makes the mount point and its parents.
- `flush` returns once everything written before it is on the server.
- `status` asks the server first, for at most a second.
- `down` saves, unmounts and waits until the mount process is gone. It refuses while a process uses the mount. With `--stop-users` it first ends those processes (SIGTERM, SIGKILL after half the time), but never itself or the processes it runs under. `--clear` then removes the mount point and the folder with the token, also for a mount that is long gone. It refuses when files are left in the mount point or a directory under `<root>` cannot be read, and clears nothing until every mount is down.
- `down --discard` gives up what is not saved. It tries to save for half of `--timeout`, then ends the mount whatever it takes, also one that is frozen or in use. When something was or may have been unsent it writes the notice that says so and exits 3, else 0. Only a caller who decided to give the changes up passes it: no command does this by itself.
- `exec` becomes the command, standing in the workspace, or does not run it and exits 125. The command counts as a user of the mount until it ends, wherever it goes. It does not see `BYEOL_TOKEN`.

## Exit codes

| Code | Means | Do |
| ---- | ----- | -- |
| 0 | Done. For `up`: the mount is up. A loss before it is in `notice`. | Read `notice`. |
| 3 | Writes are lost, and nobody has acknowledged that. Trying again saves nothing. | Tell someone, then `--ack`. |
| 4 | A process uses the mount. | Stop it, or `--stop-users`. |
| 5 | Not now. Nothing was given up: the mount still holds what it could not save. | Try again. |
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

`saved` is true when at this moment nothing is unsent and no loss is unacknowledged. After a `flush` that exits 0 it can be false: something wrote again since. `state` is `up`, `down`, `dead` (killed, still mounted), `lost` (takes no more writes), `cut off` (the server does not answer the mount), `silent` (the mount does not answer), `sending` (unmounted, not done), `starting` or `unknown`. `fresh` is true when this `up` made a new mount, and false when it found one that goes on; it is false for every other command. `in_use` is filled when the code is 4.

A notice comes back with every command until `--ack <id>`, which acknowledges that loss and older ones, not newer ones. `down --clear` tells it one last time.

## Every state times every command

`tests/session.rs` brings a real mount into each state and runs each command on it. "Unsent" means it holds a change the server lacks.

| State | `status` | `flush` | `up` | `down` | `down --discard` |
| ----- | -------- | ------- | ---- | ------ | -- |
| never mounted | 0 down | 0 down | 0 up | 0 down | 0 down |
| idle | 0 up | 0 up | 0 up | 0 down | 0 down |
| just wrote | 0 up | 0 up | 0 up | 0 down | 0 down |
| in use | 0 up | 0 up | 0 up | 4 up | 0 down |
| cut off | 5 cut off | 0 up | 5 cut off | 0 down | 0 down |
| cut off, unsent | 5 cut off | 5 silent | 5 cut off | 5 silent | 3 down |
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

Refused for good with nothing unsent, a mount is `5 cut off` in `status`, saves nothing and tells no loss; `up` starts a new one, and says what the server says when that fails (7). A mount unmounted by hand that cannot reach its server gives up by itself after 15 s, which is then a loss.

After every 5 the test lets the mount go on, runs `down` and finds the change on the server. An `up` after a kill takes about 5 s: the server keeps a killed writer's place that long.

## How it knows

The folder `.<name>.byeol` beside the mount point (0700) holds the token, cache, log, socket, locks, the mark and the notices.

- Alive means a lock is held. The mount process has it as its standard input for as long as it lives, so there is no pid to go stale and a restart ends it.
- The mark says the mount holds changes. It is on disk before a write is answered, and gone once the server has everything: at most about 1.2 s later, or with the next `flush`. A dead mount with a mark becomes a notice. A mount killed within that second is reported although nothing was lost.
- A mount that loses changes while it lives writes the notice itself, with the files. So does one whose server says for good that it may never save again: its session is revoked, or its disk is purged or was never there. A lost connection, an expired token and a disk in the trash are not that.
- A disk made again under the id of a purged one is another disk. The mount of the old one hears that when it comes back: it writes down what it held as lost and ends, so nothing of the old disk is shown or sent, and `up` starts a new mount.
- A mount ends by itself when asked to `quit`, and only with nothing unsent, or once it is unmounted. No command but `down --discard` sends it a signal.

## Limits

- A mount that is frozen for good, or cut off from a server that never comes back, stays a 5 until someone passes `down --discard`.
- A user who is not root needs `fusermount3`, and `down` cannot name a process of another user, only say that there is one.
- What a program wrote through a shared `mmap` and never synced is with the kernel, not the mount: `flush` and `down` save it, but a kill can lose it without a notice.
- A machine that loses power keeps the mark only as far as its disk keeps what was synced.
