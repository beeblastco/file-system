# A Lean 4 specification of Byeol

A model of the Byeol server in Lean 4, with proofs, a replay that ties it to the real binary, and controls that show both can fail. Lean core only, no Mathlib. Toolchain `leanprover/lean4:v4.34.0`.

## How it fits together

- Lean proves properties of the model. `Audit.lean` checks that every theorem rests only on Lean's three standard axioms: no `sorry`, no `native_decide`, nothing `partial` or `unsafe`.
- The replay ties the model to the code. `tests/formal_replay.rs` drives the real `byeol serve` through its admin API and wire protocol and records every step; `ReplayMain.lean` runs the model over the same steps and compares. It is a test, not a proof.
- Controls test the tests. `Byeol/Controls.lean` proves broken variants fail the theorems (kernel-checked). The replay runs broken model variants (`--fault`) and damaged recordings, and must disagree with each.
- `FINDINGS.md` lists the bugs this found and where each was fixed.

## How to run

From `formal/`, with `~/.elan/bin` on `PATH`:

| Command                                                        | Does                                                                                                                                |
| -------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------- |
| `scripts/replay.sh`                                            | Records the binary, builds and audits, replays, runs the injected faults and the damaged recordings. Exits non-zero on any problem. |
| `lake build`                                                   | Builds the model, the proofs and the replay executable.                                                                             |
| `lake env lean Audit.lean`                                     | The audit, then every front statement as the kernel holds it (`STATEMENTS.txt`).                                                    |
| `lake exe byeol-replay [--fault <name>] replay/traces/*.jsonl` | Replays recordings.                                                                                                                 |

From the repository root: `cargo test --test findings` runs one test per finding; `cargo test --test formal_replay evidence -- --ignored --nocapture` shows with strace that a restarted server syncs the log it replays (F1).

## What is modelled

| Module                              | Code                     | What                                                                                                                                                                                |
| ----------------------------------- | ------------------------ | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `Table`, `TableProofs`              | `table.rs`               | The inode table and every op: create, link, rename, setattr, accessed (a read's atime), unlink, write, reserve; resolve; restore's ctime stamping. Logical time: a ctime is the seq of the record that set it. |
| `Api`, `Admin`                      | `admin.rs`               | Path checks (`components`), versions (`<ino>-<ctime>`), `if_version`, the ops each file call commits, HTTP status per errno.                                                        |
| `Wal`                               | `disk.rs`                | The log, its synced prefix, the store's prefix, acknowledged durable commits; process crash and power loss as inputs; recovery. The commit clock across restarts.                   |
| `Prealloc`                          | `disk.rs`, `segment.rs`  | The local log file over a tail zeroed ahead of its records, a power loss that keeps synced cells and tears or keeps later ones, and recovery up to the first record that fails its check. |
| `Lease`, `LeaseProofs`, `LeaseTree` | `lease.rs`, `disk.rs`    | Whole lease, shared writers, delegations, recall with a deadline, shipping extension, a writer that owes a flush for too long, the nest check on resume, flushes for snapshots. An operator's eviction (`evict`).                                              |
| `Replace`                           | `conn.rs`                | `Request::Replace`, what `byeol replace` sends: a rename that goes ahead only while the entry it replaces has the inode and ctime the editor saw. |
| `Hold`                              | `lease.rs`, `client/shared.rs` | A conditional edit beside mounts that hold back lines they answered: every other mount sends and holds its writes back, answers, and only then the commit checks the version; mounts that join, leave and come back meanwhile. |
| `Turns`                             | `mod.rs`, `admin.rs`     | The lock per disk id of the calls that make, change or delete disks: who waits for whom. |
| `Listing`                           | `import.rs`, `admin.rs`  | The listing an import's create makes: failing, stopped halfway, retried, with excluded prefixes. |
| `Token`                             | `proto.rs`, `conn.rs`    | Admission (signature, audience, expiry, revocation `iat < before`) and the life of a connection: the 5 s grace after expiry or revocation, read-only commits.                       |
| `Snapshot`                          | `disk.rs`                | Snapshots, restore (one record, with or without `save_as`), branches as separate disks.                                                                                             |
| `Orphans`                           | `orphans.rs`             | Removed files kept readable while a mount may hold them.                                                                                                                            |
| `Plain`                             | `plain.rs`, `exclude.rs` | The exclude check, mirror rounds against exclude changes, exclude add/remove, a listing's choice between a local change and a bucket object and what it keeps of the other, uploads on the condition of what was last seen at the key, one key during a multipart upload.     |
| `Import`                            | `import.rs`              | One file of an import: the object as listed, the bucket changing under it, the copier's conditional GET, writes over the imported bytes, a read fetching each byte from the copy or the bucket, verify and the delete of the bucket objects. |
| `Stale`                             | `disk.rs`                | `Writers::stale`, which decides whether a writer that comes back gets its lease back.                                                                                               |
| `Security`                          | `disk.rs`, `admin.rs`, `proto.rs`, `mod.rs` | Session revocation (`sub`), a token revoking its own session only, and pruning sessions revoked longer ago than the longest token life, delete into the trash (revokes every token issued so far), the quota check, key ids for secret rotation, the plaintext bind check. |
| `Confine`                           | `conn.rs`, `table.rs`    | A token confined to a directory (`Claims::root`): the check each op of such a session passes, and what an op the table applies may change. |
| `Lazy`                              | `client/shared.rs`, `client/table.rs` | A mount's lazily loaded table: fetches taken only when not older than the table, pulls that update only what it holds and drop a directory sent without its entries, the pages of one listing. |
| `Append`                            | `conn.rs`, `client/` | Appends across mounts: the server puts each commit's appends at the end of the file as it is then, so commits land whole in the order it takes them, and a write inside one commit is whole. |
| `Unsent`                            | `client/table.rs`, `client/shared.rs` | The bytes a mount wrote and the server has not confirmed, while other mounts' changes, reads and a full cache touch the same places of its cache before the commit is built. |
| `Access`                            | `disk.rs`, `conn.rs`     | One-use tokens (`Disk::consume`: the first mount takes the session, kept in the store before it gets in, read back after a restart) and the address allowlist (`Access::admits`, and `shut_out` ending a live connection a new list leaves out). |
| `S3`                                | `s3.rs`                  | S3 access keys: the kid lookup, then `admits` (own disk, not expired, not revoked by session or issue time, writes only with a read-write key); a client signs only with keys it holds. |
| `Xattr`                             | `table.rs`, `conn.rs`    | Extended attributes on the commit path: setxattr's create and replace flags, commits all or nothing, the log of applied commits and its replay. |
| `StoreAck`                          | `disk.rs`                | `Ack::Store` across any number of servers on one store: opening a disk claims it, a segment is put on the condition its name is free, the owner record is read after the put, checkpoints by any server, garbage collection that frees names, and losing a data dir. |
| `Exclusive`                         | `lease.rs`, `disk.rs`    | Exclusive mounts: a join with `WriteMode` while another mount holds the disk exclusively, `force` taking every writer's place, leaving and release, API writes refused. |
| `Identity`                          | `identity.rs`, `conn.rs` | Workload identity mounts: OIDC tokens (issuer, audience, subject, signing key, expiry) and signed AWS requests (the disk they name, their time, the caller STS answers) checked against the principals a disk trusts. |
| `Locks`                             | `locks.rs`, `fs.rs`      | File locks across mounts: the conflict check, an owner's locks cut as fcntl replaces them, unlock, goodbye, the grace after a mount left, and a lock that waits until it is granted or a signal cancels it; the caps and the read-only rule on a mount's call. |

## What is proved

The claims are in `Byeol/Theorems.lean`, one docstring each; `STATEMENTS.txt` has them as the kernel holds them. In short:

- An fsync the server acknowledged survives any crash, and recovery yields a state reachable without the crash.
- Recovery of a log written over a zeroed tail yields the synced records and maybe more of what was written, in order: never a record not written in that file, never a hole. Right after a sync of everything, exactly what was written.
- The commit clock: a new record is later than every ctime across restarts, and every record is later than all before it.
- A file whose version (`<ino>-<ctime>`) is unchanged is the very inode that was read, unchanged since but for its atime: `if_version` refuses a write after any change, and after the path came to name another file. A read moves only the atime and keeps every version.
- No path the API accepts escapes the disk: no empty, `.`, `..`, `/` or NUL name, at most 255 bytes, and a plain disk's key splits back into the same names.
- While a client holds the whole lease only its connections commit. A commit gets past `conflicts` only with no other writer's delegation in the way. Delegations never overlap between writers, resumes included.
- A recalled holder past its deadline commits nothing; over any run a holder recalled at `r` commits nothing from `r + 40 s` on, however much it ships. While the server keeps its commit waiting for memory (`stalled`), `r` moves along.
- A snapshot waits for every asked writer to ship or lose its place. A checkpoint never changes until dropped. A branch never affects its source. Restore yields exactly the checkpoint's tree, `save_as` keeps the pre-restore tree, an existing `save_as` is refused with 409, and a restore that cannot be written changes nothing.
- An edit put in place by `Replace` never loses another writer's change: when it goes ahead, the file it replaces is the one the editor saw, unchanged since but for its atime. Control: a rename after a check made before the commit.
- An edit on a version loses no line another mount answered and had not sent: when it goes ahead, every line answered so far was in the file the editor read, but for those of a mount that went away, which is told when it comes back. Controls: the version check alone, and mounts that send when asked and go on answering writes.
- An admin call waits only for calls on the same disk, and no disk is made, trashed or purged while another call has it. Control: one lock for all disks.
- A disk said to be made by an import holds what one listing of the bucket had, once, and nothing below an excluded prefix; a create whose listing failed can be asked again.
- Only a signed, unexpired, unrevoked mount token dated at most 60 s ahead gets in, and every such token does. A connection answers nothing at or after `exp + 5 s` or `5 s` after a revocation reached it, and commits nothing with a read-only token.
- A removed file stays readable while a connected mount holds it and goes once none does.
- A plain disk never writes or deletes a key under a prefix excluded at that moment; its exclude check examines every op; exclude changes compose, so two callers adding at once both land.
- A listing replaces a locally changed file only with an object stamped no earlier, and never with this server's own unsettled upload.
- A key a large file goes up to in parts never shows a part: only what it held or the whole content of an upload. A crash or a failure mid-upload leaves the object it had. Controls: completing early, and parts written in place.
- An importing disk never answers a byte of another version of an object: whatever the bucket and the copier did and whichever source each byte came from, a read answers the disk's writes over the object as listed. The delete of an import's bucket objects goes ahead only when every copy is the listed object, damaged copies included, and every byte then still reads. Controls: a read or a copier without the etag condition (a mix of two versions), a verify that does not hash the copy.
- `Writers::stale` answers what its doc says.
- A mount that loads its table lazily never misses a change: every key it holds is the server's at a seq between its table's seq and the newest answer it took, and after a pull computed once the answers before it were, it holds exactly what the eager table holds at that seq. A key a pull named without its value is dropped, not kept stale. A fetch never changes what the table holds. Pages of one listing that carry the same directory version are the directory at one seq.
- Appends from any number of mounts never overwrite each other: each commit's appended bytes sit whole after everything the server took before it, and nothing is lost. One write is whole as long as it reached the server in one commit. Control: a write in two requests with another mount's append between them.
- A commit carries what the mount wrote: a byte the server has not confirmed stays in the cache as it was last written there, whatever other mounts write, reads bring or a full cache drops. Controls: a guard on the bytes not handed over yet only, which ships another mount's byte or a hole.
- An op of a token confined to a directory that the server lets through changes only inodes inside the root, or makes new ones; a rename or a link that reaches out is refused.
- A token that revokes its own session changes what is refused for no other session.
- A revoked session dropped once `--max-token-life` and the grace have passed never lets in a token issued before its revocation. A revoked S3 key session is never dropped: a key may outlive any token.
- A revocation only grows; revoking one session refuses no other session's token; a delete refuses every token issued up to it, also after an undelete; a disk within its quota stays within it; a token is checked only against the current or previous secret its kid names; plaintext is served only on loopback or with `--insecure`.
- A one-use token lets in one mount: any two hellos of its session that got in, whatever inputs and restarts come between, came from the same mount. An empty allowlist lets any address in; a non-empty one refuses an address outside its networks unless the token says `anywhere`; a live connection a new list leaves out answers nothing more from then on.
- No two locks of different owners that overlap, one of them writing, are ever held, across mounts and between processes of one mount; the locks of a mount that left without a goodbye hold nothing once the grace has passed; a lock that waits and is cancelled by a signal never later gets the lock. Control: a mount that ignores the cancel.
- Extended attributes replayed from the log are exactly what the server answered with; a crash leaves the attributes of some prefix of the commits taken; a refused commit changes none; of two mounts that create one name with `XATTR_CREATE`, the commit taken first wins.
- An S3 key whose session or issue time is revoked never reads or writes, and a disk delete ends every key made up to it; a client holding keys of other disks never reaches this one; a client holding only read-only keys never writes, whatever key id it claims; an expired key is refused; revoking one key keeps the others; every held, live, unrevoked key gets in on its own disk in its mode.

- With `ack: store`, every acknowledged commit is in the history a server recovers from the store alone, whatever any number of servers on the store do, losing their data dirs included; two servers never both acknowledge a commit at one seq; a standby that opens the disk starts past every acknowledged commit. Controls: the local ack, the owner read before the put (a put under a name garbage collection freed), a put without its condition.

- While a mount holds the disk exclusively it is the only writer, whatever mounts join, leave or are released; another writable mount joins read-only and an API write is refused. Control: a join that ignores the holder.

- An identity gets into a disk only when a principal of that disk names it, and writes only when such a principal says so; a disk that trusts nobody lets no identity in; a signed AWS request opens only the disk it names; every identity a principal names gets in. Controls: no audience check, a role matched in any account, no disk binding.

Each main theorem has a control in `Controls.lean` that breaks it. The `F*_was` controls are the code before each fix.

## Replay

Nine scenarios: file API, `if_version` across inodes, replace, replace beside mounts that hold back writes, snapshots and restore, tokens, crash and restart, plain exclude, labels and exclude changes. Times are bound rather than predicted: the first answer that shows a seq's time binds it, later answers must agree, and times must rise with seq on each disk, which checks the commit clock on the binary. Injected faults: `revocation-le`, `no-exclude-check`, `no-restore-stamp`, `no-if-version`, `no-replace-check`, `no-hold`, `store-only-recovery`, and the code before four fixes: `old-exclude-check` (F3), `ctime-only-version` (F2), `two-record-restore` (F7), `labels-ignored`, and `accessed-stamps` (a read's atime recorded as a utimensat, which stamps the ctime).

## Admin API additions

- Disk label. `PUT /v1/disks/{id}` takes an optional `"label"` (at most 255 bytes of UTF-8, no control characters, else 400). It is kept in the disk's store at `disks/<id>/label` as `{"label": "..."}`, for managed and plain disks, and survives restarts. Sent again, it replaces the label. The disk status has `"label"` when set. `GET /v1/disks` answers `{"disks": ["id", ...], "labels": {"id": "label", ...}}`.
- Mounts and leases. `GET /v1/disks/{id}/clients` lists the mounts connected now (name, session, address, connect time, lease, commits, requests and bytes each way); `GET /v1/disks/{id}/leases` the holder of the whole lease, the writers and the delegations with their paths; `POST /v1/disks/{id}/leases/release` with `{"client": "..."}` takes everything that writer holds away, as `Lease.Input.evict` (404 for one that is not a writer).
- Exclude changes. `POST /v1/disks/{id}/exclude` with `{"add": ["chat/k1/"], "remove": ["old/"]}` (either may be left out) adds, then removes, in one change, and answers `{"exclude": [...]}`, the list in force, sorted. Changes run one at a time under the rules of a full replace: entries checked (400), the whole lease and delegations recalled, a mirror round in flight finished, the config written durably, the bucket listed again. 409 for a disk that is not plain. Prefixes live in a trie (`exclude.rs`), so a key or an op is checked in time that grows with its depth, not with the number of prefixes.

## Assumptions

- A1: fsync means what POSIX says: synced bytes survive power loss, and a region never written reads as zeros. After a power loss a log keeps its synced prefix and maybe more, never a hole (the CRC catches a torn record); `Prealloc` derives this for one log file over its zeroed tail from the cell-level rule.
- A2: the object store is durable once a put returns, and one server runs per store prefix.
- A3: HMAC-SHA256 signatures cannot be forged.
- A4: the `conflicts` walk, with its `walked` set, reaches every ancestor; the model asks the question the walk answers.
- A5: the lease model holds the directory tree still; renames that move delegated subtrees go through `conflicts` in the code but are not coupled to the lease model.
- A6: one clock serves token `exp` (Unix seconds) and connection deadlines (monotonic `Instant`); a wall clock that jumps is not modelled.
- A7: a plain disk's bucket stamps `last_modified` with a clock in step with the server's. With the bucket ahead, an older outside write can take the name of a newer acknowledged local one, which is then kept beside it.
- A8: after a restart the clock knows the times of replayed records only; records a checkpoint covers count through the ctimes they stamped.
- A9: an object's etag changes whenever its content does, and a GET or a ranged GET on the condition of an etag answers that content or fails. SHA-256 has no collisions.

## GAPS

- Leases, orphans, flushes and Watch/Notify are proved but not replayed against the binary, except what the focused tests in `tests/findings.rs` show.
- N1 (inode numbers), N3 (resend detection) and N7 (read-only watch) have focused tests but no Lean model.
- The FUSE client (`src/client/`) is not modelled beyond the seq rule of its lazy table (`Lazy`); the replay speaks the wire protocol, no mount. `Lazy` treats keys as independent and leaves out the whole lease and delegations, where the table is ahead of the server: there a fetch only fills directories the table never listed, which it cannot have changed. The client's handling of a lease taken at the recall deadline is the existing lost-lease path (drop, log, EIO on fsync): a holder that ships within the deadline keeps the lease, and each commit it ships buys 5 s more, up to 40 s.
- `Unsent` and `Append` are proved, not replayed: the replay has no mount. That the kernel hands a write over in one request is an assumption of `Append`; it holds for a write of up to about 1 MiB through a file opened with O_APPEND, checked on the binary by `tests/shared_mounts.rs` (`an_append_stays_whole_while_the_kernel_waits_for_its_bytes`). `Unsent` has unit tests in `table.rs` and `tests/client_real.rs` (`cache_cap_keeps_what_is_not_sent_yet`). An append under the whole lease, which is a plain write at the table's size, is not modelled; `an_append_under_the_whole_lease_follows_what_others_appended` checks it.
- Garbage collection of shared segments (children markers, pending pins, condemned rounds, checkpoint horizon) is not modelled; branch isolation is proved at the table level.
- The log model is per record: sealing, file rolls, upload order and a second server taking a disk over are abstracted.
- The table model leaves out uid, gid, mtimes, extents and plain bookkeeping; file bytes are a list. It keeps atime. When a mount ships a read's atime (relatime, batched) is the client's and not modelled. `Lazy` leaves atime out: the server does not send a read's atime to other mounts, which see it with the next change to the inode.
- The exclude check in the code follows each op incrementally through the trie and compares a prefix's place with its place before that op; the model compares with the place at the start of the commit. They differ only for a commit that moves a prefix directory away and back.
- The one-use and allowlist rules (`Access`) are proved but not replayed against the binary; `tests/server.rs` checks the binary on the same cases (`one_use_token_mounts_once`, `mount_from_outside_allowlist_is_refused`). Addresses are numbers and a network a range of them, as a CIDR is; IPv4-mapped IPv6 peers are made IPv4 before the check in the code, not in the model.
- The S3 key rules are proved but not replayed against the binary; `tests/s3.rs` checks the binary's answers to the same cases (wrong disk, read-only, revoked, expired, trashed).
- `Confine` checks one op against a fixed `inside`; the code checks a commit's ops in turn against the table before it plus the inodes the commit made. That `Table::inside` (a directory's parents, a file's `links`) is closed under names is tested (`inside_follows_every_link`), not proved. Reads, listings and pulls answer only what `inside` holds; that is code, not model. A confined mount cannot read a removed file it still holds open: the server no longer knows where it was.
- `Op::Exchange` (`RENAME_EXCHANGE`) is not in the `Table` model. The server checks it as a rename both ways: both parents must be inside a confined root, and both names are targets of the exclude check. `tests/server.rs` (`subdir_token_cannot_reach_parent`) and `table.rs` (`exchange_swaps_entries_and_guards_directories`) check the binary. FIFOs and sockets are inodes without bytes; the model's `Kind` leaves them out.
- `Hold` assumes that a mount resumes only after the server's hold ended, which rests on both clocks running at one speed. The replay plays the mounts itself; `tests/edits.rs` checks real ones. A kernel's writeback cache and shared mappings are outside the model.
- `Turns` and `Listing` are proved, not replayed; `tests/disks.rs` checks the binary on the same cases. `Turns` grants a call all its turns at once, where a branch takes its two one after the other in the order of the ids.
- `Locks` is proved, not replayed; `tests/shared_mounts.rs` (`fcntl_lock_excludes_across_mounts`, `ofd_locks_wait_and_a_killed_waiter_ends`, `sqlite_on_three_mounts_at_once`) and the unit test in `locks.rs` check the binary. What a lock makes a mount ship and pull is not modelled.
- `StoreAck` is proved, not replayed; `tests/server.rs` (`store_ack_*`) checks the binary on `file://`, MinIO and S3. It models a put as one step that lands or not; a put that answers an error after it landed, and the retry that finds its own segment, are left out. The history is a list of records; a checkpoint's content is a prefix of it.
- `Exclusive` is proved, not replayed; `tests/shared_mounts.rs` (`exclusive_mount_makes_others_read_only`, `force_takes_over_and_old_holder_gets_eio`) checks the binary. It keeps only who writes and who holds the disk; the waits and recalls of a newcomer are `Lease`'s.
- `Identity` is proved, not replayed; `tests/server.rs` (`oidc_token_mounts_bound_disk_only`, `iam_hello_matches_principal`) checks the binary against a test issuer key and a fake STS, and `identity.rs` unit tests check an RS256 token and the SigV4 signing key. Signature checks (ring) and STS are assumed sound: a signature verifies only under the key that made it, and STS answers the true signer of a request it accepts.
- Trace hooks inside `src/` (phase 2) are not done.
- `Import` is proved, not replayed; `tests/plain.rs` (`import_*`) checks the binary on `file://`, MinIO and S3. It models one file of fixed size per run (files are independent in the code) and leaves out truncates, a branch reading through its origin, and the race between a verification and the delete, which the README names.
- What a listing keeps beside a file and the conditional put (`Plain.kept`, `Plain.Put`) are proved, not replayed; `tests/plain.rs` (`newer_change_wins_*`, `an_upload_never_*`, `a_delete_never_*`, `a_file_whose_object_was_replaced_steps_aside`) and the unit test `a_put_replaces_only_the_object_it_knows` check the binary. A store without conditions, where a HEAD stands in for one, is `prun false` between the HEAD and the put.
- Multipart uploads are proved, not replayed: the model is the store's multipart rule plus the code completing only after the last part. `tests/plain.rs` `crash_mid_multipart_upload_keeps_the_previous_object` crashes the binary after one part and checks the bucket.
