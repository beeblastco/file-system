import FileSystem.Controls

/-!
The claims, in one place, as short statements. Proof bodies only call the lemmas of each model.
`STATEMENTS.txt` holds them as the kernel prints them (`lake env lean Audit.lean`).
-/

namespace FileSystem.Theorems

open FileSystem

/-! ## Durability and recovery (`Wal.lean`) -/

/-- An fsync the server acknowledged survives any crash: after any run of commits, resends,
uploads, failed syncs, process crashes and power losses, a further power loss keeps every seq
answered as durable, and what it keeps is a prefix of what was committed. Recovery syncs the
log it replays (`syncAtOpen`, the F1 fix); `Controls.F1_was_*` shows the claim failing without. -/
theorem acked_fsync_survives_crash (inputs : List Wal.Input) (keep : Nat) :
    (Wal.run { syncAtOpen := true } Wal.empty inputs).acked ≤
        (Wal.recoverAfterPowerLoss (Wal.run { syncAtOpen := true } Wal.empty inputs) keep).log.length ∧
      ∃ n, (Wal.recoverAfterPowerLoss (Wal.run { syncAtOpen := true } Wal.empty inputs) keep).log =
        (Wal.run { syncAtOpen := true } Wal.empty inputs).log.take n :=
  Wal.acked_survives inputs keep

/-- Recovery yields a state reachable without the crash: commits alone produce the same log. -/
theorem recovery_reachable_without_crash (inputs : List Wal.Input) (keep : Nat) :
    ∃ plain : List Wal.Input, (∀ i ∈ plain, ∃ r, i = .commit r false) ∧
      (Wal.run { syncAtOpen := true } Wal.empty plain).log =
        (Wal.recoverAfterPowerLoss (Wal.run { syncAtOpen := true } Wal.empty inputs) keep).log :=
  Wal.recovery_reachable inputs keep

/-! ## Commit clock and versions (`TableProofs.lean`, `Wal.lean`) -/

/-- The commit clock is strictly monotonic where it matters: a record made after any run of
records and restarts is later than every ctime the table holds. -/
theorem commit_clock_beats_every_ctime (inputs : List Clock.Input) (now : Nat) (stamps : Bool) :
    ∀ r ∈ (Clock.run false inputs).recs, r.stamps = true →
      r.time < (Clock.step false (Clock.run false inputs) (.record now stamps)).clock :=
  Clock.new_record_after_every_ctime inputs now stamps

/-- With the clock restarted from the latest record of any kind (the F5 fix), every record is
later than all before it, across restarts. The code knows the times of replayed records only:
records a checkpoint covers count through the ctimes they stamped (README, A8). -/
theorem commit_clock_strictly_monotonic (inputs : List Clock.Input) (now : Nat) (stamps : Bool) :
    ∀ r ∈ (Clock.run true inputs).recs, r.time < (Clock.step true (Clock.run true inputs) (.record now stamps)).clock :=
  Clock.fixed_clock_strictly_monotonic inputs now stamps

/-- The log over a zeroed tail: after a power loss, recovery yields the synced records and
maybe more of what was written, in order, never a record not written in this file and never
a hole (`Controls.K_unzeroed_tail_replays_a_stale_record`,
`Controls.K_skipping_recovery_leaves_a_hole`). -/
theorem zeroed_log_recovers_a_prefix (written : List Nat) (zeros s : Nat)
    (after : List Prealloc.Cell) (hs : s ≤ written.length)
    (survives : Prealloc.Survives s (Prealloc.file written zeros) after) :
    ∃ k, s ≤ k ∧ k ≤ written.length ∧ Prealloc.recover after = written.take k :=
  Prealloc.recover_after_power_loss written zeros s after hs survives

/-- A power loss right after a sync of everything written: recovery yields exactly the
durable prefix. -/
theorem zeroed_log_recovers_exactly_what_was_synced (written : List Nat) (zeros : Nat)
    (after : List Prealloc.Cell)
    (survives : Prealloc.Survives written.length (Prealloc.file written zeros) after) :
    Prealloc.recover after = written :=
  Prealloc.recover_synced_is_exact written zeros after survives

/-- An inode that has the same ctime later is the same inode value but for its atime: nothing
but reads touched it. -/
theorem same_ctime_means_unchanged {a b : Head} (r : Reach a b) (inv : Table.CtimeLe a.table a.seq)
    {x : Ino} {n n' : Inode} (hn : a.table.get x = some n) (hn' : b.table.get x = some n')
    (hc : n'.ctime = n.ctime) : n'.sansAtime = n.sansAtime :=
  same_ctime_same_inode r inv hn hn' hc

/-! ## File API (`Api.lean`) -/

/-- No path the API accepts escapes the disk: every name is real (no empty, `.`, `..`, `/` or
NUL, at most 255 bytes), and a plain disk's key made from them splits back into them. -/
theorem api_paths_stay_inside {path : List Char} {names : List Name} (h : components path = .ok names)
    (hne : names ≠ []) :
    splitSlash (joinSlash names) = names ∧
      ∀ n ∈ names, n ≠ [] ∧ n ≠ ['.'] ∧ n ≠ ['.', '.'] ∧ n.contains '/' = false ∧
        n.contains (Char.ofNat 0) = false ∧ utf8Len n ≤ 255 :=
  ⟨(api_path_stays_inside h hne).1, components_safe h⟩

/-- `if_version` (the version names the inode, the F2 fix) refuses a write after any change to
the file read, and after the path came to name another file. A read, which moves only the atime,
keeps the version (`Controls.K_accessed_stamping_breaks_if_version`). -/
theorem if_version_refuses_after_change {a b : Head} (r : Reach a b) (inv : Table.CtimeLe a.table a.seq)
    {names : List Name} {v : Ino × Nat} (read : version a.table names = some v)
    (now : version b.table names = some v) :
    ∃ x, a.table.resolve names = .ok x ∧ b.table.resolve names = .ok x ∧
      (b.table.get x).map Inode.sansAtime = (a.table.get x).map Inode.sansAtime :=
  if_version_sound r inv read now

/-- A token confined to a directory: every op the server lets through changes only inodes
inside the root, or makes new ones. Inside is closed under names (a name in a directory inside
names an inode inside), which `Table::inside` is by construction. Controls:
`K_confine_rename_checked_at_source_moves_out`, `K_confine_link_checked_at_inode_reaches_out`. -/
theorem confined_op_stays_inside {t t' : Table} {inside : Ino → Bool}
    (closed : Confine.Closed t inside) {op : Op} {time : Nat}
    (checked : Confine.opInside inside op = true) (ok : t.applyOp op time = .ok t') :
    ∀ j, t'.get j ≠ t.get j → inside j = true ∨ t.get j = none :=
  Confine.confined_op_stays_inside closed checked ok

/-- A read moves only the atime (relatime, `Op::Accessed`): every path keeps its version, so
`if_version` never refuses a write because someone read the file. -/
theorem read_keeps_version (t : Table) (i : Ino) (atime : Nat) (names : List Name) :
    version (t.accessed i atime) names = version t names :=
  accessed_keeps_version t i atime names

/-- The ctime-only `if_version` of before F2 was right while the path named the inode that was
read; it was not when the path came to name another inode (`Controls.F2_was_*`). -/
theorem if_version_ctime_only_refuses_change_to_same_inode {a b : Head} (r : Reach a b)
    (inv : Table.CtimeLe a.table a.seq) {names : List Name} {x : Ino} {v : Nat}
    (ra : a.table.resolve names = .ok x) (rb : b.table.resolve names = .ok x)
    (read : versionCtimeOnly a.table names = some v) (now : versionCtimeOnly b.table names = some v) :
    (b.table.get x).map Inode.sansAtime = (a.table.get x).map Inode.sansAtime :=
  if_version_ctime_only_same_inode r inv ra rb read now

/-! ## Leases (`LeaseProofs.lean`, `LeaseTree.lean`) -/

/-- At most one writer while the whole lease is held: after any run of joins, polls, recalls,
shares, goodbyes, delegation moves and flushes, only the holder's connections may commit. -/
theorem whole_lease_single_writer (parent : Nat → Option Nat) (inputs : List Lease.Input)
    {h c conn : Nat} (hw : (Lease.run parent inputs).whole = some h)
    (wr : (Lease.run parent inputs).writes c conn = true) : c = h :=
  Lease.Leases.whole_only_holder_writes (Lease.Leases.inv_run parent inputs) hw wr

/-- A commit gets past `conflicts` only when no other writer's delegation is left at or above a
directory it changes, or at or below one it moves or removes. -/
theorem delegation_blocks_foreign_commits {s s' : Lease.Leases} {cl : Option Nat}
    {parent : Nat → Option Nat} {fuel : Nat} {dirs subs : List Nat} {now : Nat}
    (h : s.conflicts cl parent fuel dirs subs now = (s', false)) :
    ∀ d ∈ s'.delegs, d.dir ∉ s.wanted cl parent fuel dirs subs :=
  Lease.Leases.conflicts_clear h

/-- Delegations never overlap between writers, over any run, writers that come back claiming
delegations included (the F6 fix). -/
theorem delegations_disjoint (tree : List (Nat × Nat)) (inputs : List Lease.TInput) :
    Lease.Disjoint (Lease.parentIn tree) (inputs.foldl (Lease.tstep tree) Lease.empty) :=
  Lease.delegations_disjoint tree inputs

/-- When a recall passes over the holder of the whole lease (silent for the grace, or past the
recall's deadline), that holder commits nothing after it. -/
theorem recalled_lease_commits_nothing_after_it_is_taken {s : Lease.Leases} (inv : Lease.Leases.Inv s)
    {h now : Nat} (hw : s.whole = some h) (taken : (s.recall now).2 = none) (conn : Nat) :
    (s.recall now).1.writes h conn = false :=
  Lease.Leases.recall_none_holder_out inv hw taken conn

/-- A recalled holder past its deadline loses the whole lease at the expiry every commit runs
first, alive or not (N2). -/
theorem recalled_holder_loses_at_deadline {s : Lease.Leases} {h r d now : Nat}
    (hw : s.whole = some h) (hd : s.recallDeadline = some (r, d)) (late : d ≤ now) (conn : Nat) :
    (s.expire now).writes h conn = false :=
  Lease.Leases.overdue_holder_loses hw hd late conn

/-- A writer that owes a flush for `OWED_LIMIT` and ships nothing loses its place, though its
heartbeat runs. `Controls.K_heartbeat_holds_edits_up` is the expiry without this. -/
theorem owing_writer_is_out {s : Lease.Leases} {w : Lease.Writer} {t now : Nat}
    (hw : w ∈ s.writers) (owes : w.owes = some t) (late : t + Lease.OWED_LIMIT ≤ now)
    (conn : Nat) : (s.expire now).writes w.client conn = false :=
  Lease.Leases.owing_writer_loses hw owes late conn

/-- Over any run, a holder recalled at `r` commits nothing from `r + SHIP_LIMIT` on, however
much it ships. -/
theorem recalled_holder_bounded (parent : Nat → Option Nat) (inputs : List Lease.Input)
    {h r d now : Nat} (hw : (Lease.run parent inputs).whole = some h)
    (hd : (Lease.run parent inputs).recallDeadline = some (r, d)) (late : r + Lease.SHIP_LIMIT ≤ now)
    (conn : Nat) : ((Lease.run parent inputs).expire now).writes h conn = false :=
  Lease.Leases.recalled_holder_bounded parent inputs hw hd late conn

/-- A snapshot is taken only once every writer asked to ship has shipped or lost its place. -/
theorem snapshot_waits_for_writers {s : Lease.Leases} {f now : Nat}
    (h : (s.unflushed f now).2 = none) :
    ∀ w ∈ (s.unflushed f now).1.writers, f ≤ w.asked → f ≤ w.flushed :=
  Lease.Leases.unflushed_none_all_answered h

/-! ## Checkpoints, branches, restore (`Snapshot.lean`) -/

/-- A checkpoint never changes under later writes, snapshots or restores, until dropped. -/
theorem checkpoint_immutable (d : Snap.Disk) (n : Name) (t : Table) (h : d.snaps n = some t)
    (inputs : List Snap.Input)
    (noDrop : ∀ i ∈ inputs, ∀ m, (match i with | .drop m' => m' = m | _ => False) → m ≠ n) :
    (Snap.run d inputs).snaps n = some t :=
  Snap.snapshot_immutable d n t h inputs noDrop

/-- A branch never affects its source. -/
theorem branch_never_affects_source (f : Snap.Fleet) (src : Nat) (inputs : List Snap.FleetInput)
    (notSrc : ∀ i ∈ inputs, match i with | .on k _ => k ≠ src | .branch _ dst _ => dst ≠ src) :
    (Snap.fleetRun f inputs).disks src = f.disks src :=
  Snap.branch_isolated f src inputs notSrc

/-- Restore yields exactly the checkpoint's tree (up to the ctimes that mark what it changed). -/
theorem restore_yields_checkpoint (d : Snap.Disk) (n : Name) (snap : Table) (h : d.snaps n = some snap) :
    ∀ j, ((Snap.step d (.restore n none false)).1.head.table.get j).map Snap.erase = (snap.get j).map Snap.erase :=
  (Snap.restore_exact d n snap h).1

/-- `save_as` keeps the tree as it was right before the restore, in the same record. -/
theorem restore_save_as_keeps_head (d : Snap.Disk) (n m : Name) (snap : Table) (h : d.snaps n = some snap)
    (free : d.snaps m = none) :
    (Snap.step d (.restore n (some m) false)).1.snaps m = some d.head.table :=
  (Snap.restore_save_as d n m snap h free).1

/-- A restore whose record cannot be written changes nothing, `save_as` included (F7). -/
theorem restore_all_or_nothing (d : Snap.Disk) (n : Name) (saveAs : Option Name) :
    (Snap.step d (.restore n saveAs true)).1.head.seq = d.head.seq ∧
      ∀ m, (Snap.step d (.restore n saveAs true)).1.snaps m = d.snaps m :=
  Snap.restore_all_or_nothing d n saveAs

/-- A `save_as` that names an existing snapshot is refused with 409 and changes nothing. -/
theorem restore_save_as_existing_refused (d : Snap.Disk) (n m : Name) (fail : Bool) (snap t : Table)
    (h : d.snaps n = some snap) (taken : d.snaps m = some t) :
    Snap.step d (.restore n (some m) fail) = (d, Errno.EEXIST) :=
  Snap.restore_save_as_taken d n m fail snap t h taken

/-! ## Tokens (`Token.lean`) -/

/-- Only a signed, unexpired, unrevoked mount token gets in, dated at most 60 s ahead. -/
theorem token_admission_sound {sigOk : Bool} {c : Token.Claims} {now before : Nat}
    (h : Token.admit sigOk c now before = 0) :
    sigOk = true ∧ c.aud = .mount ∧ now / 1000 ≤ c.exp ∧ before ≤ c.iat ∧ c.iat ≤ now + Token.AHEAD :=
  Token.admitted_valid h

/-- Every such token gets in (the control `K3` shows `<=` breaks this). -/
theorem token_admission_complete {c : Token.Claims} {now before : Nat} (aud : c.aud = .mount)
    (fresh : now / 1000 ≤ c.exp) (after : before ≤ c.iat) (soon : c.iat ≤ now + Token.AHEAD) :
    Token.admit true c now before = 0 :=
  Token.valid_admitted aud fresh after soon

/-- A live connection answers nothing at or after `exp + 5`, nothing `5` after a revocation of its
token reached it, and commits nothing with a read-only token. -/
theorem live_connection_bounded (c : Token.Claims) (now before : Nat) (inputs : List Token.Input) :
    ∀ k t, (k, t) ∈ (Token.run (Token.open_ c now before) inputs).served →
      t < c.exp * 1000 + Token.GRACE ∧ (k = .commit → c.write = true) ∧
      ∀ r, (Token.run (Token.open_ c now before) inputs).revokedAt = some r → t < r + Token.GRACE :=
  Token.served_within_grace c now before inputs

/-! ## Orphans (`Orphans.lean`) -/

/-- A removed file stays readable while a connected mount holds it, whatever others do. -/
theorem orphan_readable_while_held (s : Orphans.State) (m : Orphans.Mount) (hm : m ∈ s.mounts)
    (conn : m.left = none) (ino r : Nat) (hf : (ino, r) ∈ s.files) (hold : Orphans.holds ino r m = true)
    (i : Orphans.Input) (other : Orphans.client i ≠ some m.client)
    (fresh : match i with | .removed ino' _ _ => ino' ≠ ino | _ => True) :
    (ino, r) ∈ (Orphans.step s i).files ∧ m ∈ (Orphans.step s i).mounts :=
  Orphans.held_survives s m hm conn ino r hf hold i other fresh

/-- Once no mount still around holds it, a removed file is freed at the next prune. -/
theorem orphan_freed_when_released (s : Orphans.State) (now ino r : Nat)
    (none_hold : ∀ m ∈ s.mounts, Orphans.alive now m = true → Orphans.holds ino r m = false) :
    (ino, r) ∉ (s.prune now).files :=
  Orphans.freed_when_unheld s now ino r none_hold

/-! ## Plain disks (`Plain.lean`) -/

/-- With `set_exclude` waiting for the round in flight (the F4 fix), the mirror never writes or
deletes a key under a prefix excluded at that moment. -/
theorem plain_never_touches_excluded (inputs : List Plain.MInput) :
    ∀ p ∈ (Plain.mrun true inputs).done, Plain.hidden p.2 p.1 = false :=
  Plain.mirror_respects_exclude inputs

/-- The exclude check examines every op of a commit (before F3 it stopped early). -/
theorem plain_exclude_check_sees_every_op {prefixes : List Plain.Prefix} {bs : List (Option Ino)}
    {t : Table} {ops : List Op} (h : Plain.checkLoop false prefixes bs t ops = .ok ()) :
    ∀ k (hk : k < ops.length), ∃ tk, t.applyOps (ops.take k) 0 = .ok tk ∧
      prefixes.all (fun pre => !Plain.intoPrefix tk pre ops[k]) = true :=
  Plain.checkLoop_examines_all h

/-- A listing replaces a file that has local changes only with an object stamped no earlier
than the change. With the bucket's clock in step with the server's, the server never trades an
acknowledged write for older bytes from someone else (assumption A7). -/
theorem plain_import_keeps_newer_local (s : Plain.Seen) (h : Plain.takesBucket s = true)
    (dirty : s.dirty = true) (whole : s.stranded = false) : s.ctime ≤ s.modified :=
  Plain.takes_only_newer s h dirty whole

/-- When the file and its object both changed, whichever takes the name, the other is kept. -/
theorem plain_conflict_keeps_both (s : Plain.Seen) (dirty : s.dirty = true)
    (foreign : s.intent = none) : Plain.kept s = (true, true) :=
  Plain.conflict_keeps_both s dirty foreign

/-- Whatever another tool puts at a key and whenever, no upload of this server replaces an object
its latest listing or upload did not see, where the store checks the condition with the put. -/
theorem plain_put_replaces_only_what_it_saw (inputs : List Plain.PInput) :
    (Plain.prun true inputs).lost = [] :=
  Plain.put_loses_nothing inputs

/-- This server's own unsettled upload never replaces a change made after it started. -/
theorem plain_own_upload_never_wins (s : Plain.Seen) (t : Nat) (h : s.intent = some t)
    (changed : s.localTag ≠ t) : Plain.takesBucket s = false :=
  Plain.own_upload_never_wins s t h changed

/-- A large file goes up in parts, and its key never shows a part of it: only what it held
before, or the whole content of an upload. -/
theorem plain_multipart_never_shows_a_part (k : Plain.Slot) (idle : k.inflight = none)
    (inputs : List Plain.UInput) :
    (Plain.urun {} k inputs).object = k.object ∨
      ∃ c, Plain.UInput.begin c ∈ inputs ∧ (Plain.urun {} k inputs).object = c :=
  Plain.upload_shows_only_whole k idle inputs

/-- A crash or a failure in the middle of a multipart upload leaves the object the key had. -/
theorem plain_crash_mid_upload_keeps_object (k : Plain.Slot) (idle : k.inflight = none)
    (c parts : List Nat) (stop : Plain.UInput) (hstop : stop = .crash ∨ stop = .fail) :
    (Plain.urun {} k (.begin c :: parts.map .part ++ [stop])).object = k.object :=
  Plain.crash_mid_upload_keeps_object k idle c parts stop hstop

/-- `localize` commits each part only while the file keeps the ctime it read: it then writes
onto the very inode value it copied from, but for its atime. -/
theorem localize_writes_only_unchanged_file {a b : Head} (r : Reach a b)
    (inv : Table.CtimeLe a.table a.seq) {x : Ino} {n n' : Inode} (hn : a.table.get x = some n)
    (hn' : b.table.get x = some n') (guard : n'.ctime = n.ctime) : n'.sansAtime = n.sansAtime :=
  same_ctime_same_inode r inv hn hn' guard

/-! ## Lazy loading of a mount's table (`Lazy.lean`) -/

/-- A mount that loads its table lazily never misses a change. Whatever fetches and sound pulls
it takes, refusing a fetch older than its table, every key it holds is the server's at some seq
between the seq its table stands at and the newest answer it took, so the next pull brings it
up to date. `Controls.K_lazy_unchecked_fetch_misses_a_change` shows a change missed for good
without the refusal. -/
theorem lazy_never_misses_a_change {K V : Type} (S : Lazy.History K V) (s : Nat)
    (answers : List (Lazy.Answer K)) (hs : Lazy.AllSound S true (Lazy.start s) answers) :
    Lazy.Inv S (Lazy.run S true (Lazy.start s) answers) :=
  Lazy.run_inv S answers (Lazy.start s) (Lazy.start_inv S s) hs

/-- The lazy table equals the eager one at every seq a pull brings it to: after a pull computed
once every answer it took before was (answers on one connection are computed in order), every
key it holds is what the server held at the pull's seq, which is what an eager table holds. A
key the pull named without its value is no longer held: the mount fetches it again.
`Controls.K_lazy_kept_unsent_key_goes_stale` shows a mount that kept such a key. -/
theorem lazy_equals_eager_after_pull {K V : Type} (S : Lazy.History K V) (s : Nat)
    (answers : List (Lazy.Answer K)) (h : Nat) (named sent : K → Bool)
    (hs : Lazy.AllSound S true (Lazy.start s) answers)
    (hp : Lazy.Sound S (Lazy.run S true (Lazy.start s) answers) (.pull h named sent))
    (ordered : (Lazy.run S true (Lazy.start s) answers).last ≤ h) :
    ∀ k v, (Lazy.take S true (Lazy.run S true (Lazy.start s) answers) (.pull h named sent)).table k = some v →
      v = S h k :=
  Lazy.pull_exact S _ h named sent (lazy_never_misses_a_change S s answers hs) hp ordered

/-- A fetch only fills keys the table lacks, so under the whole lease or a delegation, where the
table is ahead of the server, a fetch never undoes a change the server has not seen. -/
theorem lazy_fetch_keeps_what_it_holds {K V : Type} (S : Lazy.History K V) (c : Lazy.Client K V)
    (t : Nat) (keys : K → Bool) (k : K) (v : V) (hk : c.table k = some v) :
    (Lazy.take S true c (.fetch t keys)).table k = some v :=
  Lazy.fetch_keeps_what_it_holds S true c t keys k v hk

/-- Pages of one directory listing that all carry the first page's version are the directory at
the first page's seq, whatever happened to it between the pages.
`Controls.K_listing_without_version_check` shows a rename between pages naming a file twice. -/
theorem listing_pages_are_one_seq (D : Nat → Nat → Option Nat) (ver : Nat → Nat)
    (hs : Lazy.Stamped D ver) (t0 : Nat) (pages : List (Nat × (Nat → Bool)))
    (agree : ∀ p ∈ pages, t0 ≤ p.1 ∧ ver p.1 = ver t0)
    (covered : ∀ n, ∃ p ∈ pages, p.2 n = true) :
    ∀ n, Lazy.assemble D pages n = D t0 n :=
  Lazy.listing_one_seq D ver hs t0 pages agree covered

/-! ## Revoking one's own session (`Security.lean`) -/

/-- A mount token that revokes its own session (`RevokeSelf`) changes what is refused for that
session only: every other session, and tokens without one, are refused exactly as before.
`Controls.K_revoke_by_request_reaches_another_session` shows a request-named session reaching
another. -/
theorem token_never_revokes_another_session (r : Security.Revocation) (own : String) (iat : Nat)
    (sub : Option String) (other : sub ≠ some own) :
    Security.refuses (Security.revokeSelf r own) iat sub = Security.refuses r iat sub :=
  Security.self_revoke_spares_others r own iat sub other

/-! ## Pruning revoked sessions (`Security.lean`) -/

/-- Dropping a revoked session once `--max-token-life` and the grace have passed since its
revocation never lets in a token issued before it: admission caps a token's life, so any such
token has expired by then. `Controls.K_prune_without_life_cap_admits_a_revoked_token` shows the
cap is what makes it safe. -/
theorem pruned_revocation_admits_no_older_token (life ahead grace now now' iat exp t : Nat)
    (r : Security.Timed) (s : String) (mem : (s, t) ∈ r.subs) (older : iat ≤ t + ahead)
    (later : now ≤ now') :
    Security.admitTimed life (Security.prune (life + ahead + grace) now r) iat exp now' (some s) =
      false :=
  Security.pruned_session_admits_no_older_token life ahead grace now now' iat exp t r s mem older
    later

/-- A revoked S3 key session never drops out of the list: a key has no `--max-token-life`, so
pruning it would let the key back in. `Controls.K_prune_forgets_a_revoked_key` is the prune
without the exception. -/
theorem pruned_revocation_keeps_key_sessions (keep now iat t : Nat) (r : Security.Timed)
    (s : String) (mem : (s, t) ∈ r.subs) (key : Security.keySession s = true) :
    Security.refusesTimed (Security.prune keep now r) iat (some s) = true :=
  Security.pruned_keeps_key_sessions keep now iat t r s mem key

/-! ## Appends across mounts (`Append.lean`) -/

/-- Appends from any number of mounts never overwrite each other: whatever order the server
takes the commits in, each commit's bytes sit whole right after the file and every commit taken
before it, and the file grows by exactly what all of them appended.
`Controls.K_append_at_the_end_a_mount_saw_overwrites` shows mounts that place appends themselves
losing one. -/
theorem appends_land_whole_in_serial_order {α : Type} (f : List α)
    (commits : List (Nat × List α)) (i : Nat) (h : i < commits.length) :
    ((Append.serve f commits).drop (Append.offset f commits i)).take (commits[i].2.length) =
        commits[i].2 ∧
      (Append.serve f commits).length = f.length + (commits.map (fun c => c.2.length)).sum :=
  ⟨Append.lands_whole f commits i h, Append.nothing_lost f commits⟩

/-- One write to an O_APPEND file sits whole in the file, whatever other mounts append meanwhile,
as long as it reached the server inside one commit. `Controls.K_append_in_two_requests_is_torn`
is a write the kernel handed over in two pieces. -/
theorem an_appended_write_lands_whole {α : Type} (f : List α) (commits : List (Nat × List α))
    (i : Nat) (h : i < commits.length) (before write after : List α)
    (one : commits[i].2 = before ++ write ++ after) :
    ((Append.serve f commits).drop (Append.offset f commits i + before.length)).take
      write.length = write :=
  Append.write_whole f commits i h before write after one

/-! ## A mount's unsent bytes (`Unsent.lean`) -/

/-- What a commit carries is what this mount wrote: until the server confirmed a byte, the cache
holds it as it was last written here, whatever other mounts write there, reads bring or a full
cache drops in between, in any order. `Controls.K_guarding_only_dirty_bytes_ships_anothers` and
`Controls.K_guarding_only_dirty_bytes_loses_them` guard only what `take` has not handed over. -/
theorem unsent_bytes_stay_as_written (inputs : List Unsent.Input) (i : Nat)
    (unsent : (Unsent.run Unsent.State.unsent inputs).unsent i = true) :
    (Unsent.run Unsent.State.unsent inputs).cache i =
      some ((Unsent.run Unsent.State.unsent inputs).mine i) :=
  Unsent.run_kept inputs i unsent

/-! ## Staleness on reconnect (`Stale.lean`) -/

/-- `Writers::stale`, keeping one more seq (the F6 fix), answers what its doc says. -/
theorem stale_fixed_matches_doc (h : Stale.History) (hs : Stale.Sorted h) (seq c : Nat) :
    Stale.fixed h seq c = Stale.spec h seq c :=
  Stale.fixed_eq_spec h hs seq c

/-! ## Exclude changes (`Plain.lean`) -/

/-- `POST /v1/disks/{id}/exclude`: an entry is in the new list exactly when it was there or
added, and was not removed. -/
theorem exclude_change_members {cur add remove : List Plain.Key} {k : Plain.Key} :
    k ∈ Plain.changeExclude cur add remove ↔ (k ∈ cur ∨ k ∈ add) ∧ k ∉ remove :=
  Plain.changeExclude_mem

/-- Two exclude changes that do not undo each other land the same in either order, so two
callers adding at once both get their entries (the code runs changes one at a time). -/
theorem exclude_changes_commute {cur a1 r1 a2 r2 : List Plain.Key} (d1 : ∀ k ∈ a1, k ∉ r2)
    (d2 : ∀ k ∈ a2, k ∉ r1) (k : Plain.Key) :
    k ∈ Plain.changeExclude (Plain.changeExclude cur a1 r1) a2 r2 ↔
      k ∈ Plain.changeExclude (Plain.changeExclude cur a2 r2) a1 r1 :=
  Plain.changes_commute d1 d2 k

/-! ## Security (`Security.lean`) -/

/-- A token a revocation refuses stays refused after any later revocation: the cut only moves
forward and a revoked session stays revoked. `Controls.K_revoke_forgets_*` breaks it. -/
theorem revocation_only_grows (r : Security.Revocation) (b : Option Nat) (s : Option String)
    (iat : Nat) (sub : Option String) (h : Security.refuses r iat sub = true) :
    Security.refuses (Security.revoke r b s) iat sub = true :=
  Security.revoke_monotone r b s iat sub h

/-- Revoking session `s`, for good or up to a time, refuses no token of another session, or of none, that
was let in. -/
theorem session_revocation_kept_apart (r : Security.Revocation) (s : String) (before : Option Nat)
    (iat : Nat) (sub : Option String) (other : sub ≠ some s)
    (h : Security.refuses (Security.revoke r before (some s)) iat sub = true) :
    Security.refuses r iat sub = true :=
  Security.revoke_session_apart r s before iat sub other h

/-- Of a session that was not refused, a cut refuses exactly the tokens issued before it: the session
goes on with a newer one. `Controls.K_a_session_ended_for_good_*` is the revocation without a time. -/
theorem session_cut_ends_older_tokens_only (r : Security.Revocation) (s : String) (before iat : Nat)
    (kept : Security.refuses r iat (some s) = false) :
    Security.refuses (Security.revoke r (some before) (some s)) iat (some s) =
      decide (iat < before) :=
  Security.revoke_session_cut r s before iat kept

/-- Forgetting a session's cut lets no older token in. -/
theorem pruned_session_cut_admits_no_older_token (life keep cut now now' iat exp : Nat)
    (dropped : (cut + 999) / 1000 + keep < now) (room : life ≤ keep) (older : iat < cut)
    (later : now ≤ now') (short : exp ≤ iat / 1000 + life) : exp < now' :=
  Security.pruned_cut_admits_no_older_token life keep cut now now' iat exp dropped room older later short

/-- A delete at millisecond `now` refuses every token issued up to `now`, of any session, also after
an undelete. `Controls.K_delete_at_now_*` shows a cut at `now` would let one in. -/
theorem delete_cuts_every_issued_token (r : Security.Revocation) (now iat : Nat)
    (sub : Option String) (issued : iat ≤ now) :
    Security.refuses (Security.delete r now) iat sub = true :=
  Security.delete_refuses_issued r now iat sub issued

/-- A disk within its limit stays within it over any run of changes. `Controls.K_quota_*`. -/
theorem quota_never_exceeded (max usage : Nat) (changes : List Nat) (h : usage ≤ max) :
    Security.usageAfter (some max) usage changes ≤ max :=
  Security.quota_holds max usage changes h

/-- A token is checked only against the secret its kid names, the current or the previous. -/
theorem token_kid_names_a_held_secret (current : Nat) (previous : Option Nat) (kid k : Nat)
    (h : Security.secretFor (current :: previous.toList) kid = some k) :
    k = kid ∧ (kid = current ∨ previous = some kid) :=
  Security.accepted_kid_is_held current previous kid k h

/-- A listener serves plaintext only on loopback or with `--insecure`. -/
theorem plaintext_needs_loopback_or_insecure (tls loopback insecure : Bool)
    (h : Security.refusesBind tls loopback insecure = false) :
    tls = true ∨ loopback = true ∨ insecure = true :=
  Security.plaintext_only_on_loopback tls loopback insecure h

/-! ## S3 keys (`S3.lean`) -/

/-- A key whose session or issue time the disk's revocation refuses never reads or writes;
deleting a key (`DELETE /v1/disks/{id}/s3-keys/{key}`) is such a revocation. `Controls.K_S3_unrevoked_*`. -/
theorem s3_revoked_key_never_admitted (kids : List Nat) (r : Security.Revocation) (now : Nat)
    (k : S3.Key) (q : S3.Request) : S3.admits kids (Security.revoke r none (some k.session)) now k q = false :=
  S3.revoke_ends_key kids r now k q

/-- Deleting a disk ends every key made for it up to then, also after an undelete. -/
theorem s3_delete_ends_keys (kids : List Nat) (r : Security.Revocation) (now t : Nat) (k : S3.Key)
    (q : S3.Request) (issued : k.iat ≤ now) : S3.admits kids (Security.delete r now) t k q = false :=
  S3.delete_ends_keys kids r now t k q issued

/-- A key never reads or writes a disk other than its own: a client holding keys of other disks
only gets nowhere on this one. `Controls.K_S3_any_disk_*`. -/
theorem s3_wrong_disk_never_admitted (held : List S3.Key) (kids : List Nat) (r : Security.Revocation)
    (now : Nat) (k : S3.Key) (b : String) (q : S3.Request) (named : q.bucket = some b)
    (others : ∀ x ∈ held, b ≠ x.disk) : S3.signedAdmits held kids r now k q = false :=
  S3.held_other_disks_never_reach held kids r now k b q named others

/-- A client holding only read-only keys never writes, whatever key it claims. `Controls.K_S3_any_mode_*`. -/
theorem s3_read_only_never_writes (held : List S3.Key) (kids : List Nat) (r : Security.Revocation)
    (now : Nat) (k : S3.Key) (q : S3.Request) (ro : ∀ x ∈ held, x.write = false)
    (w : q.write = true) : S3.signedAdmits held kids r now k q = false :=
  S3.held_read_only_never_writes held kids r now k q ro w

/-- An expired key is refused. `Controls.K_S3_unexpiring_*`. -/
theorem s3_expired_key_refused (kids : List Nat) (r : Security.Revocation) (now e : Nat) (k : S3.Key)
    (q : S3.Request) (h : k.exp = some e) (late : e < now) : S3.admits kids r now k q = false :=
  S3.expired_refused kids r now e k q h late

/-- Revoking one key keeps every other key of the disk working. -/
theorem s3_revoke_keeps_other_keys (kids : List Nat) (r : Security.Revocation) (now : Nat)
    (k : S3.Key) (s : String) (q : S3.Request) (other : k.session ≠ s)
    (h : S3.admits kids r now k q = true) : S3.admits kids (Security.revoke r none (some s)) now k q = true :=
  S3.revoke_keeps_other_keys kids r now k s q other h

/-- And every key that is held, live, unrevoked, on its own disk and in its mode gets in. -/
theorem s3_valid_key_admitted (kids : List Nat) (r : Security.Revocation) (now : Nat) (k : S3.Key)
    (q : S3.Request) (held : (Security.secretFor kids k.kid).isSome = true)
    (disk : ∀ b, q.bucket = some b → b = k.disk) (live : ∀ e, k.exp = some e → now ≤ e)
    (kept : Security.refuses r k.iat (some k.session) = false)
    (mode : q.write = true → k.write = true) : S3.admits kids r now k q = true :=
  S3.admits_complete kids r now k q held disk live kept mode

/-! ## Access beyond the token (`Access.lean`) -/

/-- A one-use token lets in one mount: two hellos of its session that got in, with any inputs
and restarts in between, came from the same mount. `Controls.K_Access_volatile_*` and
`K_Access_no_owner_check_*` show the claim failing without the durable record or the check. -/
theorem one_use_token_mounts_one_client (s0 : Access.Server) (inputs : List Access.Input)
    (sub a b : String) (ha : (sub, a, true) ∈ (Access.run s0 inputs).2)
    (hb : (sub, b, true) ∈ (Access.run s0 inputs).2) : a = b :=
  Access.one_use_one_mount s0 inputs sub a b ha hb

/-- An empty allowlist lets any address in. `Controls.K_Access_empty_list_*`. -/
theorem allowlist_empty_admits_any (peer : Nat) (anywhere : Bool) :
    Access.admits [] peer anywhere = true :=
  Access.empty_list_admits_all peer anywhere

/-- A non-empty allowlist refuses an address none of its networks holds, unless the token says
`anywhere`. -/
theorem allowlist_refuses_outside (allowed : List Access.Net) (peer : Nat) (nonempty : allowed ≠ [])
    (outside : ∀ n ∈ allowed, n.holds peer = false) : Access.admits allowed peer false = false :=
  Access.outside_is_refused allowed peer nonempty outside

/-- A live connection left out by a new allowlist answers nothing more, from that moment on.
`Controls.K_Access_grace_*` shows a grace period failing it. -/
theorem allowlist_change_ends_outside_connection (c : Access.Conn) (allowed : List Access.Net)
    (events : List Access.Event) (out : Access.admits allowed c.peer c.anywhere = false) :
    (Access.steps (Access.step c (.setAllowed allowed)) events).served = c.served :=
  Access.shut_out_serves_nothing c allowed events out

/-! ## Import of an existing bucket (`Import.lean`) -/

/-- Whatever the bucket and the copier did, every byte a read of an importing disk answers is
the disk's write at that place or else the listed object's: never a byte of a later version, so
never a mix. `Controls.IM_read_without_etag_*`, `Controls.IM_copy_without_etag_shows_*`. -/
theorem import_read_never_mixes (orig : List Nat) (inputs : List Import.Input)
    (nd : ∀ c, .damage c ∉ inputs) (places : List (Nat × Bool)) (r : List Nat)
    (h : Import.read {} (Import.run {} (Import.init orig) inputs) places = some r) :
    r.map some = places.map (fun p => Import.visible (Import.run {} (Import.init orig) inputs) p.1) :=
  Import.read_is_original_or_written orig inputs nd places r h

/-- The delete of an import's bucket objects goes ahead only when every file's copy is its
listed object, even after damage to copies, but for files left out: never copied, and written over
whole. `Controls.IM_verify_without_checksum_*`, `Controls.IM_copy_without_etag_passes_verify`. -/
theorem import_delete_only_when_verified (files : List (List Nat × List Import.Input))
    (deleting : Bool) (after : List Import.File)
    (h : Import.deleteSource {} deleting (files.map fun p => Import.run {} (Import.init p.1) p.2) = some after) :
    ∀ f ∈ files.map (fun p => Import.run {} (Import.init p.1) p.2), Import.leftOut f = false →
      f.copy = some f.orig :=
  Import.delete_only_when_verified files deleting after h

/-- That delete leaves the object of a file that was left out as it is.
`Controls.IM_a_partly_written_file_is_not_left_out`. -/
theorem import_left_out_is_never_deleted (fs after : List Import.File) (deleting : Bool)
    (h : Import.deleteSource {} deleting fs = some after) :
    ∀ f ∈ fs, Import.leftOut f = true → f ∈ after :=
  Import.left_out_is_never_deleted fs after deleting h

/-- After that delete every byte of every file still reads, from its copy or as the disk wrote it. -/
theorem import_after_delete_reads_everything (fs after : List Import.File) (deleting : Bool)
    (h : Import.deleteSource {} deleting fs = some after)
    (long : ∀ f ∈ fs, f.over.length = f.orig.length)
    (copied : ∀ f ∈ fs, Import.leftOut f = false → f.copy = some f.orig) :
    ∀ g ∈ after, ∀ i < g.orig.length, ∀ c, Import.readByte {} g i c = Import.visible g i ∧
      (Import.visible g i).isSome = true :=
  Import.after_delete_reads_everything fs after deleting h long copied

/-- An import is complete only when no file reads its object any more: from then on, whatever becomes of
the bucket and the disk (`after`), every byte of every file reads without the bucket.
`Controls.IM_complete_too_early_*`. -/
theorem import_complete_needs_no_bucket (files : List (List Nat × List Import.Input))
    (done : Import.complete {} (files.map fun p => Import.run {} (Import.init p.1) p.2) = true)
    (p : List Nat × List Import.Input) (file : p ∈ files) (after : List Import.Input)
    (nd : ∀ c, .damage c ∉ p.2 ∧ .damage c ∉ after) :
    let f := Import.run {} (Import.run {} (Import.init p.1) p.2) after
    ∀ i < f.orig.length, ∀ c, Import.readByte {} { f with bucket := none } i c = Import.visible f i ∧
      (Import.visible f i).isSome = true :=
  Import.complete_needs_no_bucket files done p file after nd

/-! ## What counts as not there in a customer's bucket (`Absent.lean`)

`honest`: an object a store brings is there, and one it says 404 for is not; a 403 or a failure says
nothing. `lists`: a listing asked to go on after `o` brings every key above `o` in order, and says so
where it stops early. The code asks from `Absent.offset path`, which lies before `path`
(`the_listing_starts_before_the_key`). -/

/-- Whatever the store answered, a key is called absent only when it is.
`Controls.AB_every_403_as_absent_*`, `Controls.AB_a_listing_from_one_key_too_far_*`. -/
theorem absent_only_when_absent (s : Absent.Store) (o path : Absent.Key)
    (listing : List (Option Absent.Key)) (answer : Absent.Answer) (file : Absent.shown path = path)
    (early : o < path) (lists : Absent.Lists s o listing) (honest : Absent.Honest s path answer)
    (h : Absent.orAbsent {} path listing answer = .missing) : s path = none :=
  Absent.absent_is_absent s o path listing answer file early lists honest h

theorem the_listing_starts_before_the_key (path : Absent.Key) (h : path ≠ []) :
    Absent.offset path < path :=
  Absent.offset_before path h

/-- Whatever the store answered, a put and a delete leave every object as it is, but for the one at
their key while it is the one the disk knows. -/
theorem no_object_is_lost_to_a_wrong_answer (checks : Bool) (s : Absent.Store) (o path : Absent.Key)
    (known : Option Absent.Content) (body : Absent.Content) (answer : Absent.Answer)
    (listing : List (Option Absent.Key)) (file : Absent.shown path = path) (early : o < path)
    (lists : Absent.Lists s o listing) (honest : Absent.Honest s path answer) :
    Absent.Kept s (Absent.put {} checks s path known body answer listing).2 path known ∧
      Absent.Kept s (Absent.delete {} s path known answer listing).2 path known :=
  ⟨Absent.put_harms_nobody checks s o path known body answer listing file early lists honest,
    Absent.delete_harms_nobody s o path known answer listing file early lists honest⟩

/-- Another tool may have changed anything between the server's look and its write (`now`): where the
store checks the condition itself, a put, a copy and a delete leave every object as it is but for the one
the disk knows, and change nothing when their key moved.
`Controls.AB_an_unchecked_write_loses_a_change_since_the_look`. -/
theorem no_change_since_the_look_is_lost (now : Absent.Store) (path : Absent.Key)
    (known c : Option Absent.Content) :
    Absent.Kept now (Absent.arrive true now path known c).2 path known ∧
      (now path ≠ known → Absent.arrive true now path known c = (.moved, now)) :=
  Absent.a_checked_write_harms_nobody now path known c

/-- An object that is there and forbidden makes a put and a delete end in an error and stays. (A store
that checks the condition itself may still take a put over the object the disk knows.) -/
theorem a_forbidden_object_stays_an_error (checks : Bool) (s : Absent.Store) (o path : Absent.Key)
    (known : Option Absent.Content) (body c : Absent.Content) (listing : List (Option Absent.Key))
    (file : Absent.shown path = path) (early : o < path) (lists : Absent.Lists s o listing)
    (there : s path = some c) (other : checks = true → known ≠ some c) :
    Absent.put {} checks s path known body .denied listing = (.error, s) ∧
      Absent.delete {} s path known .denied listing = (.error, s) :=
  Absent.forbidden_is_an_error checks s o path known body c listing file early lists there other

/-- A key that is not there is called absent for all the 403s, once a listing gets through, but for one
that has the name of a folder object: that stays an error. -/
theorem a_missing_key_is_found_out (s : Absent.Store) (path : Absent.Key) (keys : List Absent.Key)
    (all : ∀ key ∈ keys, (s key).isSome) (gone : s path = none)
    (noFolder : s (path ++ [Absent.slash]) = none) :
    Absent.orAbsent {} path (keys.map some) .denied = .missing :=
  Absent.missing_is_found_out s path keys all gone noFolder

/-- An empty object is taken for a folder only when the bucket has the folder object.
`Controls.AB_every_403_as_absent_makes_a_folder_of_a_file`. -/
theorem a_folder_is_taken_only_from_its_object (s : Absent.Store) (path : Absent.Key)
    (answer : Absent.Answer) (holds : Bool)
    (listed : (s path).isSome ∨ (s (path ++ [Absent.slash])).isSome)
    (honest : Absent.Honest s path answer) (held : holds = true → (s (path ++ [Absent.slash])).isSome)
    (h : Absent.probe {} holds answer = .folder) : (s (path ++ [Absent.slash])).isSome :=
  Absent.folder_is_there s path answer holds listed honest held h

/-! ## Extended attributes (`Xattr.lean`) -/

/-- Extended attributes ride the commit path: the log replayed over a checkpoint gives exactly
the attributes the server answered with, and a crash leaves what the server held after some
prefix of the commits it took. A refused commit changes nothing.
`Controls.X_partial_commit_keeps_half_a_refused_commit` is a commit that is not all or nothing. -/
theorem xattrs_replay_in_commit_order (a : Xattr.Attrs) (cs : List (List Xattr.Op)) (k : Nat) :
    Xattr.replay a (Xattr.logged a cs) = Xattr.serve a cs ∧
      ∃ j, Xattr.replay a ((Xattr.logged a cs).take k) = Xattr.serve a (cs.take j) :=
  ⟨Xattr.replay_logged a cs, Xattr.replay_prefix a cs k⟩

/-- Two mounts that create one name with `XATTR_CREATE`: the commit the server takes first
sets it, the other is refused. `Controls.X_create_without_the_check_lets_the_second_win`. -/
theorem xattr_create_once (a : Xattr.Attrs) (n v w : Nat) (h : Xattr.get a n = none) :
    Xattr.get (Xattr.serve a [[.set n v true false], [.set n w true false]]) n = some v :=
  Xattr.create_once a n v w h

/-! ## File locks across mounts (`Locks.lean`) -/

/-- Whatever mounts lock, unlock, leave and come back, no two locks of different owners that
overlap are held with one of them writing, also when they are on different mounts or are two
processes of one mount. `Controls.L_grant_without_the_check_lets_two_writers_in`,
`Controls.L_check_by_mount_lets_two_owners_of_one_mount_in`. -/
theorem file_locks_exclude (inputs : List Locks.Input) :
    Locks.Exclusive (Locks.run ⟨[], [], []⟩ inputs) :=
  Locks.run_exclusive ⟨[], [], []⟩ inputs (by intro a ha; simp at ha)

/-- The locks of a mount that left without a goodbye hold nothing once the grace has passed.
`Controls.L_locks_of_a_dead_mount_kept_block_for_good`. -/
theorem dead_mount_locks_go (s : Locks.State) (c t now : Nat) (hl : (c, t) ∈ s.left)
    (hn : t + Locks.grace ≤ now) : ∀ l ∈ (Locks.expire s now).held, l.client ≠ c :=
  Locks.departed_locks_go s c t now hl hn

/-- A lock that waits and is cancelled (its process got a signal) never later gets the lock:
whatever comes after the cancel, as long as that waiter does not wait again, its retry changes
nothing. `Controls.L_ignored_cancel_grants_a_cancelled_waiter`. -/
theorem cancelled_waiter_never_granted (s : Locks.State) (w now : Nat) (inputs : List Locks.Input)
    (h : ∀ i ∈ inputs, ∀ l, i ≠ .wait w l) :
    let t := Locks.run (Locks.step s (.cancel w)) inputs
    Locks.step t (.retry w now) = t :=
  Locks.retry_not_waiting _ w now (Locks.cancelled_stays_out s w inputs h)

/-! ## Store-durable acknowledgement (`StoreAck.lean`) -/

/-- With `Ack::Store`, whatever any number of servers on one store do (open the disk, commit,
put, read the owner, checkpoint, collect garbage, lose their data dir), every acknowledged
commit is in the history a server recovers from the store alone, at its seq.
`Controls.SA_local_ack_loses_with_the_data_dir` is the local ack. -/
theorem store_ack_survives_losing_the_data_dir (inputs : List StoreAck.Input) :
    StoreAck.AckedInLog (StoreAck.run StoreAck.code StoreAck.init inputs) :=
  StoreAck.acked_in_store inputs

/-- Two servers never both acknowledge a commit at one seq of a disk.
`Controls.SA_owner_read_first_*` and `Controls.SA_unconditional_put_*` break it. -/
theorem store_ack_two_servers_never_both_commit (inputs : List StoreAck.Input) (k a b : Nat)
    (ha : (k, a) ∈ (StoreAck.run StoreAck.code StoreAck.init inputs).acked)
    (hb : (k, b) ∈ (StoreAck.run StoreAck.code StoreAck.init inputs).acked) : a = b :=
  StoreAck.one_ack_per_seq inputs k a b ha hb

/-- A standby that opens the disk from the store starts past every acknowledged commit. -/
theorem store_ack_standby_takes_over (inputs : List StoreAck.Input) (j : Nat) :
    ∀ p ∈ (StoreAck.run StoreAck.code StoreAck.init inputs).acked,
      p.1 < ((StoreAck.step StoreAck.code (StoreAck.run StoreAck.code StoreAck.init inputs)
          (.open j)).srv j).base ∧
        (StoreAck.step StoreAck.code (StoreAck.run StoreAck.code StoreAck.init inputs)
          (.open j)).log[p.1]? = some p.2 :=
  StoreAck.fresh_server_has_every_ack inputs j

/-! ## Exclusive mounts (`Exclusive.lean`) -/

/-- While a mount holds the disk exclusively, after any joins, leaves and releases, it is the
only writer. `Controls.EX_join_ignoring_the_holder_*` breaks it. -/
theorem exclusive_mount_writes_alone (inputs : List Exclusive.Input) (h : Nat)
    (hh : (Exclusive.run true inputs).exclusive = some h) :
    ∀ w ∈ (Exclusive.run true inputs).writers, w = h :=
  Exclusive.exclusive_holder_writes_alone inputs h hh

/-- And an API write is refused, and another writable mount joins read-only. -/
theorem exclusive_mount_keeps_others_out (inputs : List Exclusive.Input) (h c : Nat) (hc : c ≠ h)
    (hh : (Exclusive.run true inputs).exclusive = some h) :
    Exclusive.api (Exclusive.run true inputs) = false ∧
      (Exclusive.join true (Exclusive.run true inputs) c .auto).1 = .readOnly :=
  ⟨Exclusive.exclusive_refuses_api inputs h hh,
    Exclusive.join_while_exclusive_is_read_only inputs h c hc hh⟩

/-! ## Workload identity mounts (`Identity.lean`) -/

/-- An identity gets into a disk only when a principal of that disk names it, and may write
only when such a principal says so. `Controls.ID_*` break it: no audience check, a role in any
account, no disk binding. -/
theorem identity_admits_only_trusted (principals : List Identity.Principal) (disk now : Nat)
    (cred : Identity.Credential) (w : Bool)
    (h : Identity.admit {} principals disk now cred = some w) :
    ∃ p ∈ principals, Identity.trusts {} disk now p cred = true ∧ (w = true → ∃ q ∈ principals,
      Identity.trusts {} disk now q cred = true ∧ Identity.write q = true) :=
  Identity.admit_sound principals disk now cred w h

/-- A disk that trusts nobody, the default, lets no identity in; a signed AWS request opens
only the disk it names. -/
theorem identity_bound_to_its_disk (principals : List Identity.Principal) (disk named at_ now : Nat)
    (plain : Bool) (caller : Option Identity.Caller) (cred : Identity.Credential)
    (hd : named ≠ disk) :
    Identity.admit {} [] disk now cred = none ∧
      Identity.admit {} principals disk now (.aws named at_ plain caller) = none :=
  ⟨Identity.nobody_trusted disk now cred,
    Identity.aws_opens_named_disk_only principals disk named at_ now plain caller hd⟩

/-- And every identity a principal of the disk names gets in. -/
theorem identity_trusted_gets_in (principals : List Identity.Principal) (disk now : Nat)
    (cred : Identity.Credential) (p : Identity.Principal) (hp : p ∈ principals)
    (ht : Identity.trusts {} disk now p cred = true) :
    (Identity.admit {} principals disk now cred).isSome = true :=
  Identity.admit_complete principals disk now cred p hp ht

/-- An ID token that does not say when it was issued gets in nowhere: no revocation by issue time
could end it. -/
theorem identity_undated_refused (principals : List Identity.Principal)
    (disk now issuer subject key exp : Nat) (audiences : List Nat) :
    Identity.admit {} principals disk now (.oidc issuer audiences subject key none exp) = none :=
  Identity.undated_never_admitted principals disk now issuer subject key exp audiences

/-! ## Edits that replace a file (`Replace.lean`) -/

/-- `file-system replace` never loses another writer's change: when it goes ahead, the file it replaces
is the one the editor asked the version of, unchanged since but for its atime, whatever other
mounts, the API and deletes committed in between. `Controls.R_was_rename_after_the_check_*` is
the edit before it. -/
theorem replace_never_loses_a_write {a b : Head} (r : Reach a b)
    (inv : Table.CtimeLe a.table a.seq) {parent newParent ino ctime : Nat} {name newName : Name}
    {n : Inode} {made : List Op} (read : a.table.get ino = some n) (version : n.ctime = ctime)
    (h : Replace.ops b.table parent name newParent newName ino ctime = .ok made) :
    made = [.rename parent name newParent newName] ∧
      (∃ es, b.table.dir newParent = .ok es ∧ lookup es newName = some ino) ∧
      (b.table.get ino).map Inode.sansAtime = some n.sansAtime :=
  Replace.replaces_what_was_read r inv read version h

/-- An edit on a condition loses no line that another mount answered and had not sent: when it goes
ahead, every line answered so far was in the file the editor read, but for those on a mount that
went away (it is told when it comes back) and on the editor's own (its client sends first).
`Controls.H_*` are the edit without the hold and one whose mounts go on answering writes. -/
theorem edit_loses_no_unsent_line (before after : List Hold.Input) (editor : Nat) :
    let read := Hold.run {} before
    let now := Hold.run read after
    Hold.goes now editor read.version = true →
      ∀ l ∈ now.answered, l ∈ read.file ∨ l ∈ now.away ∨
        ∃ m ∈ now.mounts, m.id = editor ∧ l ∈ m.unsent :=
  Hold.edit_sees_every_answered_line before after editor

/-- Once every mount answered the hold, an edit of a file nobody wrote to since goes ahead. -/
theorem held_edit_goes_ahead (s : Hold.State) (editor : Nat)
    (h : ∀ m ∈ s.mounts, m.settled = true) (hold : s.holding = true) :
    Hold.goes s editor s.version = true :=
  Hold.answered_hold_settles s editor h hold

/-! ## Turns on disks (`Turns.lean`) -/

/-- A call that makes, changes or deletes a disk waits for calls on that disk only, however long
those hold their turn for a bucket or the store. -/
theorem calls_on_other_disks_never_wait (held wanted : List Turns.Turn)
    (h : ∀ a ∈ wanted, ∀ b ∈ held, a.disk ≠ b.disk) :
    Turns.step held (.take wanted) = wanted ++ held :=
  Turns.other_disks_never_wait held wanted h

/-- And no disk is made, trashed or purged while another call has it. -/
theorem calls_on_one_disk_take_turns (inputs : List Turns.Input)
    (one : ∀ i ∈ inputs, Turns.OneCall i) : Turns.Apart (Turns.run [] inputs) :=
  Turns.run_apart inputs one [] (fun a ha => by cases ha)

/-! ## A hello that comes late (`Lease.lean`) -/

/-- Whatever a mount says on a connection that broke, once it was let in on a later one: the server
only looks at the clock, and the later connection keeps its place. -/
theorem a_late_hello_takes_no_place (s : Lease.Leases) (c conn : Nat) (r : Lease.Resume) (st : Bool)
    (now : Nat) (later : (s.expire now).late c conn = true) :
    s.join c conn r st now = (s.expire now, .late) :=
  Lease.Leases.late_join_changes_nothing s c conn r st now later

/-! ## The first listing of a disk over a bucket (`Listing.lean`) -/

/-- However many creates failed or were cut short before, a disk said to be made holds what one
listing of the bucket had, once: nothing below an excluded prefix, and not the object `prefix/`, which
is its own root. `Controls.G_the_root_object_is_no_file`. -/
theorem import_takes_one_whole_listing (exclude : List Plain.Key)
    (tries : List (List Plain.Key × Listing.Try))
    (h : (Listing.creates exclude Listing.new tries).listed = true) :
    ∃ bucket, (Listing.creates exclude Listing.new tries).taken = Listing.wanted exclude bucket ∧
      ∀ key ∈ (Listing.creates exclude Listing.new tries).taken, key ≠ [] ∧ Plain.hidden exclude key = false :=
  Listing.listed_is_whole exclude tries h

/-- Whatever a mount or a call gets of such a disk is one whole listing of its bucket. -/
theorem nobody_sees_half_a_listing (exclude : List Plain.Key)
    (tries : List (List Plain.Key × Listing.Try)) (seen : List Plain.Key)
    (h : Listing.served (Listing.creates exclude Listing.new tries) = some seen) :
    ∃ bucket, seen = Listing.wanted exclude bucket :=
  Listing.served_is_whole exclude tries seen h

/-- A create can always be asked again, whatever became of the ones before. -/
theorem import_failed_listing_can_be_retried (exclude bucket : List Plain.Key)
    (tries : List (List Plain.Key × Listing.Try)) :
    (Listing.create exclude bucket (Listing.creates exclude Listing.new tries) .goesThrough).2 = true :=
  Listing.retry_goes_through exclude bucket tries

/-! ## What a mount may ask of the locks (`Locks.lean`) -/

/-- The caps hold and leave the locks exclusive; a read-only mount's call for a write lock
changes nothing. -/
theorem locks_stay_capped_and_exclusive (maxClient maxDisk : Nat) (readOnly : Bool)
    (s : Locks.State) (l : Locks.Lock) (unlock : Bool) (now : Nat) (h : Locks.Exclusive s)
    (small : s.held.length ≤ maxDisk) :
    let after := Locks.request maxClient maxDisk readOnly s l unlock now
    Locks.Exclusive after ∧ after.held.length ≤ maxDisk ∧
      (s.held.length < after.held.length → Locks.countOf after l.client ≤ maxClient) ∧
      (l.write = true → Locks.request maxClient maxDisk true s l false now = s) :=
  ⟨Locks.request_exclusive maxClient maxDisk readOnly s l unlock now h,
    (Locks.request_capped maxClient maxDisk readOnly s l unlock now small).1,
    (Locks.request_capped maxClient maxDisk readOnly s l unlock now small).2,
    Locks.read_only_takes_no_write_lock maxClient maxDisk s l now⟩

/-! ## What `file-system session` says (`Session.lean`) -/

/-- Whatever happens to mounts and in whatever order commands come: when an answer says `saved`,
no mount holds a change the server lacks, and no answered write is gone that nobody read about. -/
theorem session_saved_is_true (inputs : List Session.Input)
    (said : Session.saved (Session.run {} inputs) = true) :
    (Session.run {} inputs).held = false ∧ (Session.run {} inputs).gone = false :=
  Session.saved_is_true _ (Session.run_honest inputs {} (by simp [Session.Honest])) said

/-! ## A disk made again under the same id (`Birth.lean`) -/

/-- Whatever is made, purged and made again under one id, and whichever mounts come back when: a
disk takes only writes made for it, never one held for an earlier disk of its id. -/
theorem a_disk_takes_only_its_own_writes (inputs : List Birth.Input) :
    ∀ w ∈ (Birth.run {} inputs).took, (Birth.run {} inputs).disk = some w :=
  (Birth.run_own inputs {} ⟨by simp, by simp⟩).2

/-- However soon after its purge an id is used again: only a token made for the disk that has the id now
opens it. `Controls.N_*` compares whole seconds, and lets a minute of slack. -/
theorem a_disk_opens_only_to_its_own_tokens (inputs : List Birth.Input) :
    ∀ t ∈ (Birth.run {} inputs).opened, (Birth.run {} inputs).disk = some t.2 :=
  (Birth.run_later inputs {} (by simp [Birth.Later])).2.2.2

/-! ## Switching when durable commits are answered (`Switch.lean`) -/

/-- Once a switch to `ack: store` is answered, and until one back, whatever was ever answered, by either
rule, is in what a server with nothing but the store recovers. `Controls.W_*` are the two ways it was
not so. -/
theorem an_answered_switch_covers_every_commit (inputs : List Switch.Input) :
    let s := Switch.run Switch.Real {} inputs
    s.byStore = true → s.answered = true → ∀ n ∈ s.acked, n ≤ s.history :=
  Switch.answered_switch_covers_all inputs

/-- A commit answered under `ack: store` stays in the store's history, whatever is switched after. -/
theorem a_commit_answered_by_the_store_holds_after_a_switch (inputs : List Switch.Input) :
    let s := Switch.run Switch.Real {} inputs
    ∀ n ∈ s.safe, n ≤ s.history :=
  Switch.store_answers_hold inputs

/-! ## Deletes that arrive late (`Fence.lean`) -/

/-- Whatever was sent before arrives late, twice or never, and wherever the server stopped: while the
workspace is live its disk is there, out of the trash, with every upload that was ever confirmed. So
only a delete that started after an upload takes it away. `Controls.V_*` drops one rule each. -/
theorem a_live_workspace_keeps_every_confirmed_upload (inputs : List Fence.Input) :
    let s := Fence.run Fence.Real {} inputs
    s.row = .live → ∃ d, s.disk = some d ∧ d.trashed = false ∧ ∀ f ∈ s.confirmed, f ∈ d.files :=
  Fence.live_keeps_confirmed inputs

/-- A token issued up to the latest delete of a workspace opens nothing once it is live again. -/
theorem a_revoked_token_never_opens_a_live_workspace (inputs : List Fence.Input) (at_ issued : Nat) :
    let s := Fence.run Fence.Real {} inputs
    s.row = .live → s.deletedAt = some at_ → issued ≤ at_ → Fence.opens Fence.Real s issued = false :=
  Fence.revoked_never_opens inputs at_ issued

/-- A purge is final: the workspace is never live again, whatever else is asked or still arrives. -/
theorem a_purged_workspace_never_comes_back (inputs : List Fence.Input) (s : Fence.State)
    (h : s.row = .purging) : (Fence.run Fence.Real s inputs).row = .purging :=
  Fence.purging_is_final inputs s h

/-- After a purge the files are gone for good: nothing that arrives later makes the disk again. A create
under the same id is another disk (`Birth.lean`), and is not in this model. -/
theorem purged_files_never_come_back (inputs : List Fence.Input) (s : Fence.State)
    (h : s.disk = none) (issued : Nat) :
    (Fence.run Fence.Real s inputs).disk = none ∧
      Fence.opens Fence.Real (Fence.run Fence.Real s inputs) issued = false :=
  Fence.gone_stays_gone inputs s h issued

/-- A request with a lower fence than the disk's changes nothing, all of it or half. -/
theorem a_lower_fence_changes_nothing (s : Fence.State) (d : Fence.Disk) (r : Fence.Request)
    (hd : s.disk = some d) (low : r.fence < d.fence) :
    Fence.step Fence.Real s (.deliver r) = s ∧ Fence.step Fence.Real s (.deliverHalf r) = s :=
  Fence.lower_changes_nothing s d r hd low

/-- A request that arrives twice does what it did once, however much later the second comes. -/
theorem a_retried_request_changes_nothing (d d' : Fence.Disk) (r : Fence.Request) (now later : Nat)
    (h : Fence.whole now d r = some d') : Fence.whole later d' r = some d' :=
  Fence.twice_is_once d d' r now later h

/-! ## A purge that names the disk it saw (`Purge.lean`) -/

/-- What a purge takes away was in the very disk that its caller saw, and no newer than what it saw there,
whatever comes between its steps and however late it arrives. -/
theorem a_purge_takes_only_what_its_caller_saw (inputs : List Purge.Input) :
    ∀ l ∈ (Purge.run Purge.Real {} inputs).lost,
      l.2.identity = l.1.identity ∧ l.2.seq ≤ l.1.seq :=
  Purge.takes_only_what_was_seen inputs

/-- A write that was answered is in the disk that is there, or a purge took it whose caller had seen it. -/
theorem a_write_goes_only_with_a_purge_that_saw_it (inputs : List Purge.Input) :
    let s := Purge.run Purge.Real {} inputs
    ∀ w ∈ s.answered, (∃ d, s.disk = some d ∧ w ∈ d.writes) ∨
      ∃ seen, (seen, w) ∈ s.lost ∧ seen.identity = w.identity ∧ w.seq ≤ seen.seq :=
  Purge.answered_is_kept inputs

/-- A user deletes a workspace while others close it: whatever purge that names what it saw arrives, before,
after or in between, the restore gets every disk back with its files. -/
theorem a_restore_gets_every_disk_of_a_workspace_back (disks : Nat → Purge.State)
    (inputs : List (Nat × Purge.Input))
    (deleted : ∀ n, ∃ identity writes, Purge.Waits identity writes (disks n))
    (back : ∀ n, (n, .restore) ∉ inputs) (n : Nat) :
    ∃ before after, (disks n).disk = some before ∧
      (Purge.step Purge.Real (Purge.runAll disks inputs n) .restore).disk = some after ∧
      after.identity = before.identity ∧ after.writes = before.writes ∧
      after.trashed = false ∧ after.purging = false :=
  Purge.a_restore_gets_every_disk_back disks inputs deleted back n

/-- A delete that says when its caller looked changes nothing, however late it arrives and whatever came in
between, when the disk of the id was not there at the look. -/
theorem a_late_delete_leaves_a_disk_made_since_alone (s : Purge.State) (inputs : List Purge.Input)
    (d : Purge.Disk) (there : (Purge.run Purge.Real s inputs).disk = some d)
    (new : s.next ≤ d.identity) (old : ∀ e, s.disk = some e → e.identity < s.next) :
    Purge.older Purge.Real d s.now = false ∧
      Purge.step Purge.Real (Purge.run Purge.Real s inputs) (.late s.now) = Purge.run Purge.Real s inputs :=
  Purge.a_late_delete_leaves_a_new_disk_alone s inputs d there new old

/-! ## A mount on a full disk (`Full.lean`) -/

/-- Whatever a mount holds and however full the disk is: the queue ends empty, each change is on the
server or its file is named, so a delete, which has no file to lose, is always saved; the disk is
not larger than its limit or than it was; no whole file was replaced by one that misses data; and a
name goes on leading to its file unless a change was made on that file: one that relied on a refused
change hits no other. -/
theorem a_full_disk_holds_nothing_up (limit : Nat) (s : Full.State) (fine : s.harmed = false) :
    let after := Full.run limit s.queue.length s
    after.queue = [] ∧
      (∀ op ∈ s.queue, op ∈ after.saved ∨ ∃ file, op.file = some file ∧ file ∈ after.named) ∧
      (∀ bytes, .free bytes ∈ s.queue → .free bytes ∈ after.saved) ∧
      after.used ≤ max limit s.used ∧ after.harmed = false ∧
      (∀ name file, Full.leads s.names name = file → file ≠ 0 → (∀ op ∈ s.queue, file ∉ op.on) →
        Full.leads after.names name = file) := by
  intro after
  have empty : after.queue = [] := Full.run_ends limit _ _ (Nat.le_refl _)
  have known : ∀ op ∈ s.queue,
      op ∈ after.saved ∨ ∃ file, op.file = some file ∧ file ∈ after.named := by
    intro op mem
    rcases Full.run_known limit s.queue.length s op (.inl mem) with h | h
    · exact absurd (show op ∈ after.queue from h) (by simp [empty])
    · exact h
  refine ⟨empty, known, fun bytes mem => ?_, Full.run_within limit _ _,
    Full.run_unharmed limit _ s fine, fun name file here some' other =>
      Full.run_spares limit _ name file s here some' other⟩
  rcases known _ mem with h | ⟨file, of, _⟩
  · exact h
  · simp [Full.Op.file] at of

/-- A file that the server has goes only when the program meant it to: while every change that took a
name away from it left it another one in the mount, it keeps a name on the server, whichever changes
were refused; and an old version that a new one was to stand in for is removed only while the new one
is there and misses nothing. -/
theorem the_last_copy_stays (limit file : Nat) (s : Full.State) (real : file ≠ 0)
    (kept : ∃ name, Full.leads s.names name = file) (left : ∀ op ∈ s.queue, op.leaves file) :
    (∃ name, Full.leads (Full.run limit s.queue.length s).names name = file) ∧
      ∀ (at' : Full.State) (name was heir : Nat), heir ≠ 0 → heir ≠ was →
        Full.takes limit at' (.unlink name was heir) = true →
        (∃ other, Full.leads (Full.apply at' (.unlink name was heir)).names other = heir) ∧
          heir ∉ at'.short :=
  ⟨Full.run_keeps limit _ file s real kept left, fun at' name was heir some' other yes =>
    Full.taken_for_a_whole_one limit name was heir at' some' other yes⟩

/-! ## A server that says no (`Refused.lean`) -/

/-- A server that is away fails nobody, also after a no that did not stand yet. One that says no since
`since`, with no yes and no silence in between, fails what needs it with its first answer after the
grace, and goes on to do so while it is silent. Nothing held is lost before it says no for good. -/
theorem a_no_is_heard_and_silence_waited_for (grace since : Nat) (inputs : List Refused.Input)
    (s : Refused.State) :
    ((∀ i ∈ inputs, i = .tick ∨ i = .silence ∨ i = .write) →
        Refused.stands grace (Refused.run grace s inputs) = Refused.stands grace s) ∧
      (s.since = some since → (∀ i ∈ inputs, i = .tick ∨ i = .no ∨ i = .write) →
        since + grace ≤ (Refused.run grace s inputs).now →
        Refused.stands grace (Refused.run grace s (inputs ++ [.no])) = true) ∧
      (.noForGood ∉ inputs → s.lost = false → (Refused.run grace s inputs).lost = false) := by
  refine ⟨fun away => ?_, fun h still late => ?_, fun open' kept =>
    Refused.kept_until_final grace inputs open' s kept⟩
  · cases h : Refused.stands grace s with
    | false => exact Refused.silence_fails_nobody grace inputs away s h
    | true => exact Refused.heard_stays grace inputs away s h
  · simpa [Refused.run] using Refused.a_no_is_heard grace since inputs still s h late

/-! ## A folder that a new rule hides (`Hide.lean`) -/

/-- Whatever is written meanwhile and wherever the server is killed: a disk that has the rule shows
nothing of the folder, and each line that a program was told is written is with its mount, on the
server while the folder still shows, in the bucket, or named as lost. -/
theorem a_rule_hides_all_and_loses_nothing_unsaid (inputs : List Hide.Input) :
    let after := Hide.run {} inputs
    (after.stored = true → after.shown = false) ∧
      ∀ line, .write line ∈ inputs →
        line ∈ after.pending ∨ (after.shown = true ∧ line ∈ after.tree) ∨ line ∈ after.bucket ∨
          line ∈ after.named := by
  intro after
  refine ⟨Hide.run_hidden inputs {} (by simp), fun line mem => ?_⟩
  have safe : Hide.Safe after := Hide.run_safe inputs {} (by simp [Hide.Safe])
  rcases Hide.run_known inputs {} line (.inr mem) with h | h | h | h
  · exact .inl h
  · cases shown : after.shown with
    | true => exact .inr (.inl ⟨rfl, h⟩)
    | false => exact absurd (show line ∈ after.tree from h) (by simp [safe shown])
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-! ## Inode numbers (`Numbers.lean`) -/

/-- Whatever a server loses and however often, no inode number is given out twice: a change that names
a file that was lost can only miss. -/
theorem an_inode_number_is_given_out_once (stride : Numbers.Stride) (inputs : List Numbers.Input) :
    (Numbers.run stride (Numbers.fresh stride) inputs).given.Nodup :=
  (Numbers.above_run stride inputs _ (Numbers.above_fresh stride)).1

/-- A mount that comes back, however many runs of the server it missed, is told that the disk went back
exactly when one of the records it knew is gone or another's. The server remembers its latest 256 runs
(`RUNS_KEPT`): a mount that missed more may be told of a loss that was none, and never the other way. That
recovery finds a beginning of the latest log (`Numbers.lean`) is not proved here but tested. -/
theorem a_mount_is_told_exactly_when_it_lost (stride : Numbers.Stride)
    (before after : List Numbers.Input) (known : Nat) :
    let s := Numbers.run stride (Numbers.fresh stride) before
    let now := Numbers.run stride s after
    known ≤ s.records.length →
      ((∃ began, Numbers.opened now s.run = some began ∧ began < known) ↔
        now.records.take known ≠ s.records.take known) := by
  intro s now had
  have ordered : Numbers.Ordered s :=
    Numbers.ordered_run stride before _ (Numbers.ordered_fresh stride)
  exact Numbers.told_iff_lost s now ordered
    (Numbers.follows_run stride s after s ordered (.inl ⟨rfl, List.prefix_rfl⟩)) known had

/-! ## Folders left out by name (`Rules.lean`) -/

/-- Whatever the order of changes, pulls and mounts that come and go: who works ahead of the server
knows the rules in force. -/
theorem who_works_ahead_knows_the_rules (inputs : List Rules.Input) :
    ∀ m ∈ (Rules.run {} inputs).ahead, m ∈ (Rules.run {} inputs).knows :=
  Rules.run_ahead_knows inputs {} (by simp)

end FileSystem.Theorems
