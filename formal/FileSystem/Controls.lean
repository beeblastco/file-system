import FileSystem.Api
import FileSystem.Confine
import FileSystem.Wal
import FileSystem.Prealloc
import FileSystem.LeaseTree
import FileSystem.Token
import FileSystem.Snapshot
import FileSystem.Orphans
import FileSystem.Plain
import FileSystem.Import
import FileSystem.Stale
import FileSystem.Security
import FileSystem.Lazy
import FileSystem.Append
import FileSystem.Unsent
import FileSystem.Xattr
import FileSystem.Locks
import FileSystem.S3
import FileSystem.Access
import FileSystem.StoreAck
import FileSystem.Exclusive
import FileSystem.Identity
import FileSystem.Replace
import FileSystem.Hold
import FileSystem.Turns
import FileSystem.Session
import FileSystem.Birth
import FileSystem.Fence
import FileSystem.Purge
import FileSystem.Switch
import FileSystem.Full
import FileSystem.Hide
import FileSystem.Refused
import FileSystem.Rules
import FileSystem.Numbers
import FileSystem.Listing
import FileSystem.Absent

/-!
Controls, checked by the kernel: a deliberately broken variant of the model fails a theorem the
real model passes, so the theorem is not true of everything and detects that fault. Each
`F*_was` control is the code as it was before that finding was fixed (`FINDINGS.md`): the
counterexample that found the bug, kept so the fix cannot quietly come undone in the model.
-/

namespace FileSystem.Controls

open FileSystem

/-! ### F1: recovery believed the replayed log was synced -/

/-- Before F1: a commit, a process crash, a resend of that commit asking for durability, then
a power loss. The resend is answered as durable without an fsync, and the power loss loses it. -/
theorem F1_was_resend_after_restart_not_durable :
    let w := Wal.run { syncAtOpen := false } Wal.empty [.commit 7 false, .processCrash, .resend true]
    w.acked = 1 ∧ (Wal.recoverAfterPowerLoss w 0).log = [] :=
  ⟨rfl, rfl⟩

theorem F1_was_acked_survives_fails :
    ¬ ∀ (inputs : List Wal.Input) (keep : Nat),
      (Wal.run { syncAtOpen := false } Wal.empty inputs).acked ≤
        (Wal.recoverAfterPowerLoss (Wal.run { syncAtOpen := false } Wal.empty inputs) keep).log.length := by
  intro h
  have := h [.commit 7 false, .processCrash, .resend true] 0
  exact absurd this (by decide)

/-- K1: acknowledging before the log is synced (the fault "ack before WAL durable"). -/
theorem K1_ack_before_sync_loses_commit :
    let w := Wal.run { syncAtOpen := true, ackEarly := true } Wal.empty [.commit 7 true]
    w.acked = 1 ∧ (Wal.recoverAfterPowerLoss w 0).log = [] :=
  ⟨rfl, rfl⟩

/-! ### F2: `if_version` named a ctime, not an inode -/

def nm (s : String) : Name := s.toList

def abaT0 : Table := Table.fresh 493 0

/-- One commit makes `/d/f` and `/e/f`, so both files get ctime 1. -/
def abaOps : List Op :=
  [.create 1 (nm "d") 2 .dir 493 none, .create 1 (nm "e") 3 .dir 493 none,
   .create 2 (nm "f") 4 .file 420 none, .create 3 (nm "f") 5 .file 420 none,
   .write 4 0 [65], .write 5 0 [66]]

def abaT1 : Table := match abaT0.applyOps abaOps 1 with | .ok t => t | .error _ => abaT0
def abaT2 : Table := match abaT1.applyOps [.rename 1 (nm "d") 1 (nm "x")] 2 with | .ok t => t | .error _ => abaT1
def abaT3 : Table := match abaT2.applyOps [.rename 1 (nm "e") 1 (nm "d")] 3 with | .ok t => t | .error _ => abaT2

theorem aba_ok1 : abaT0.applyOps abaOps 1 = .ok abaT1 := by
  rfl

theorem aba_ok2 : abaT1.applyOps [.rename 1 (nm "d") 1 (nm "x")] 2 = .ok abaT2 := by
  rfl

theorem aba_ok3 : abaT2.applyOps [.rename 1 (nm "e") 1 (nm "d")] 3 = .ok abaT3 := by
  rfl

/-- Read `/d/f` (inode 4, holding "A") at version 1; two renames later `/d/f` is inode 5,
holding "B", also at version 1. The ctime-only `if_version` of before F2 lets a write through
onto a file the writer never read; the code's version (inode and ctime) refuses it. -/
theorem F2_was_if_version_accepts_another_file :
    Reach ⟨abaT1, 1⟩ ⟨abaT3, 3⟩ ∧
      versionCtimeOnly abaT1 [nm "d", nm "f"] = some 1 ∧ versionCtimeOnly abaT3 [nm "d", nm "f"] = some 1 ∧
      abaT1.resolve [nm "d", nm "f"] = .ok 4 ∧ abaT3.resolve [nm "d", nm "f"] = .ok 5 ∧
      (abaT3.get 5).map (·.data) = some [66] ∧ (abaT1.get 4).map (·.data) = some [65] ∧
      version abaT1 [nm "d", nm "f"] ≠ version abaT3 [nm "d", nm "f"] := by
  refine ⟨.step (.commit _ _ _ aba_ok2) (.step (.commit _ _ _ aba_ok3) (.refl _)), ?_⟩
  decide

/-! ### F3: the exclude check stopped at the first create without a number -/

def exT1 : Table := match abaT0.applyOps [.create 1 (nm "agent") 2 .dir 493 none] 1 with
  | .ok t => t
  | .error _ => abaT0

/-- With `agent/` excluded and `/agent` an empty mount point: one create inside it is refused,
but before F3 the same create after a create elsewhere got through; the code refuses both. -/
theorem F3_was_exclude_bypass :
    Plain.checkBefore exT1 [.create 2 (nm "y") 0 .file 420 none] [[nm "agent"]] = .error Errno.EACCES ∧
    Plain.checkBefore exT1 [.create 1 (nm "x") 0 .file 420 none, .create 2 (nm "evil") 0 .file 420 none]
      [[nm "agent"]] = .ok () ∧
    Plain.checkNamespace exT1 [.create 1 (nm "x") 0 .file 420 none, .create 2 (nm "evil") 0 .file 420 none]
      [[nm "agent"]] = .error Errno.EACCES := by
  decide

/-! ### F4: `set_exclude` did not wait for the mirror round in flight -/

theorem F4_was_mirror_writes_newly_excluded_key :
    let m := Plain.mrun false [.plan ["agent/x".toList], .setExclude ["agent/".toList], .act]
    ∃ p ∈ m.done, Plain.hidden p.2 p.1 = true := by
  decide

/-- The same inputs as the code runs them: the exclude waits, and the write happened before it. -/
theorem F4_gate_holds_the_exclude :
    (Plain.mrun true [.plan ["agent/x".toList], .setExclude ["agent/".toList], .act]).exclude = [] := by
  decide

/-! ### Clocks the plain import depends on -/

/-- A local write at server time 10; another tool wrote the object at real time 9, but the
bucket's clock runs 3 seconds ahead and stamps 12. The listing replaces the newer local write
with the older object. `takes_only_newer` assumes the clocks agree (README, A7). -/
theorem K_bucket_clock_ahead_loses_local_write :
    Plain.takesBucket { dirty := true, ctime := 10, localTag := 1, modified := 9 + 3, intent := none } = true := by
  decide

/-- A put without the condition replaces what another tool put at the key since the listing. -/
theorem K_unconditional_put_loses_an_object :
    (Plain.prun false [.other, .list, .other, .put]).lost = [1] ∧
      (Plain.prun true [.other, .list, .other, .put]).object = some 1 := by
  decide

/-- K2: without upload intents, this server's own upload of older bytes (started before a local
write at 6, landed at 8, bookkeeping lost in a crash) replaces the newer local write. -/
def takesBucketNoIntent (s : Plain.Seen) : Bool := !(s.dirty && decide (s.ctime > s.modified))

theorem K2_without_intents_own_upload_wins :
    takesBucketNoIntent { dirty := true, ctime := 6, localTag := 2, modified := 8, intent := some 1 } = true ∧
    Plain.takesBucket { dirty := true, ctime := 6, localTag := 2, modified := 8, intent := some 1 } = false := by
  decide

/-! ### Multipart uploads -/

/-- Completing before every part is in shows the first part as the object: neither what the key
had nor the file. -/
theorem MP_complete_early_shows_a_part :
    let k := Plain.urun { early := true } { object := [1], inflight := none }
      [.begin [2, 3, 4], .part 1, .finish]
    k.object = [2] ∧ k.object ≠ [1] ∧ k.object ≠ [2, 3, 4] := by
  decide

/-- Writing each part into the object as it goes, a crash after the first part leaves that part
as the object. -/
theorem MP_parts_in_place_crash_leaves_a_part :
    (Plain.urun { inPlace := true } { object := [1], inflight := none }
      [.begin [2, 3], .part 1, .crash]).object = [2] := by
  decide

/-! ### K3: revocation with `<=` -/

theorem K3_revocation_or_equal_refuses_a_valid_token :
    Token.admit true { aud := .mount, exp := 100, iat := 50, write := true } 10 50 (orEqual := true) = 13 ∧
    Token.admit true { aud := .mount, exp := 100, iat := 50, write := true } 10 50 = 0 := by
  decide

/-! ### F5: the commit clock restarted from the latest ctime, not the latest record -/

/-- A record that stamps an inode at 5, a snapshot record at 6, a restart with the wall clock
behind: before F5 the next record got time 6 again; the code gives it 7. -/
theorem F5_was_record_time_repeats_after_restart :
    (Clock.run false [.record 5 true, .record 6 false, .restart, .record 0 true]).recs.map (·.time) = [5, 6, 6] ∧
      (Clock.run true [.record 5 true, .record 6 false, .restart, .record 0 true]).recs.map (·.time) = [5, 6, 7] := by
  decide

/-! ### F6: a writer that came back could be given a delegation inside someone else's -/

def nestTree : List (Nat × Nat) := [(3, 2), (2, 1)]

/-- Client 2 holds a delegation on directory 2. Client 1, unknown to the server (it lost its
place), reconnects saying it held directory 3, which sits inside 2, and the disk is not stale
for it. Without the nest check `join` hands it 3; with it (`Disk::join` folds `nests` into
`stale`) the client gets a read-only lease. -/
def nestBefore : Lease.Leases :=
  { Lease.empty with
    writers := [{ client := 2, conn := 9, connected := true, seen := 0, asked := 0, flushed := 0 }],
    delegs := [{ dir := 2, holder := 2, recalled := false }] }

theorem F6_was_blind_resume_nests_delegations :
    let s := (nestBefore.join 1 10 (.delegations [3]) false 0).1
    ({ dir := 3, holder := 1, recalled := false } : Lease.Deleg) ∈ s.delegs ∧
      ({ dir := 2, holder := 2, recalled := false } : Lease.Deleg) ∈ s.delegs ∧
      Lease.Leases.inside (Lease.parentIn nestTree) 3 2 Lease.FUEL = true ∧
      nestBefore.nests (Lease.parentIn nestTree) Lease.FUEL 1 [3] = true ∧
      (nestBefore.join 1 10 (.delegations [3]) true 0).2 = .lease .readOnly := by
  decide

theorem F6_was_disjointness_fails :
    ¬ Lease.Disjoint (Lease.parentIn nestTree) (nestBefore.join 1 10 (.delegations [3]) false 0).1 := by
  intro h
  have := h { dir := 3, holder := 1, recalled := false } (by decide)
    { dir := 2, holder := 2, recalled := false } (by decide) (by decide)
  exact absurd this (by decide)

/-- And `stale` before F6 did not stop it when the latest change was the client's own, though
another client changed the tree after the seq the client said it stood at. -/
theorem F6_was_stale_misses_an_earlier_foreign_change :
    Stale.code [(6, some 1), (5, some 2)] 4 1 = false ∧ Stale.spec [(6, some 1), (5, some 2)] 4 1 = true ∧
      Stale.fixed [(6, some 1), (5, some 2)] 4 1 = true := by
  decide

/-! ### F7: a restore with `save_as` was two records -/

def restDisk : Snap.Disk :=
  { head := ⟨abaT0, 0⟩, snaps := fun k => if k = nm "s" then some abaT0 else none }

/-- A restore with `save_as` as it was before F7: the snapshot record, then the restore record,
which may fail to be written. -/
def restoreTwoRecords (d : Snap.Disk) (n m : Name) (secondFails : Bool) : Snap.Disk × Nat :=
  match d.snaps n, d.snaps m with
  | some snap, none =>
    let saved : Snap.Disk := { head := ⟨d.head.table, d.head.seq + 1⟩,
                               snaps := Snap.setSnap d.snaps m (some d.head.table) }
    if secondFails then (saved, Errno.EIO)
    else ({ saved with head := ⟨Table.restoreFrom saved.head.table snap (saved.head.seq + 1),
                                saved.head.seq + 1⟩ }, 0)
  | none, _ => (d, Errno.ENOENT)
  | _, some _ => (d, Errno.EEXIST)

/-- Before F7: when the restore record could not be written after the `save_as` record was, the
snapshot existed, the tree was not restored, and asking again got 409. The code writes one
record, so a failure leaves nothing and asking again works. -/
theorem F7_was_restore_half_done :
    let first := restoreTwoRecords restDisk (nm "s") (nm "keep") true
    first.2 = Errno.EIO ∧ (first.1.snaps (nm "keep")).isSome = true ∧ first.1.head.seq = 1 ∧
      (Snap.step first.1 (.restore (nm "s") (some (nm "keep")) false)).2 = Errno.EEXIST ∧
      let now := Snap.step restDisk (.restore (nm "s") (some (nm "keep")) true)
      (now.1.snaps (nm "keep")).isSome = false ∧
        (Snap.step now.1 (.restore (nm "s") (some (nm "keep")) false)).2 = 0 := by
  decide

/-! ### N2: a recalled holder that stays alive but does not ship -/

/-- The expiry before N2, without the recall deadline. -/
def expireWithoutDeadline (s : Lease.Leases) (now : Nat) : Lease.Leases :=
  s.removeAll ((s.writers.filter (fun w => !w.connected && w.seen + Lease.GRACE ≤ now)).map (·.client)) now

/-- A holder recalled at 0 that kept talking (seen at 6 s) but never shipped or shared: before
N2 it kept the whole lease; the code takes it at the deadline, 5 s after the recall. -/
theorem N2_was_live_holder_keeps_lease :
    let s : Lease.Leases := { Lease.empty with
      writers := [{ client := 1, conn := 1, connected := true, seen := 6000, asked := 0, flushed := 0 }],
      whole := some 1, recalled := true, recallDeadline := some (0, Lease.GRACE) }
    (expireWithoutDeadline s 6000).writes 1 1 = true ∧ (s.expire 6000).writes 1 1 = false := by
  decide

/-- A mount whose heartbeat runs (seen at 200 s) and that never answers the flush it was asked for
at 0: an expiry that looks at silence alone keeps it, and every edit waits for it. -/
theorem K_heartbeat_holds_edits_up :
    let s : Lease.Leases := { Lease.empty with
      writers := [{ client := 1, conn := 1, connected := true, seen := 200000, asked := 1, flushed := 0,
                    owes := some 0 }] }
    (expireWithoutDeadline s 200000).writes 1 1 = true ∧ (s.expire 200000).writes 1 1 = false ∧
      (s.expire 119999).writes 1 1 = true ∧
      ((s.shipped 1 100000).expire 200000).writes 1 1 = true := by
  decide

/-! ### K4: a lease table that lets a second writer in without recalling the holder -/

def joinNoRecall (s : Lease.Leases) (c conn now : Nat) : Lease.Leases :=
  (s.admit c conn .nothing now).1

theorem K4_no_recall_breaks_whole_exclusivity :
    ¬ Lease.Leases.Inv (joinNoRecall (joinNoRecall Lease.empty 1 1 0) 2 2 0) := by
  intro h
  have := (h 1 (by decide)).1 { client := 2, conn := 2, connected := true, seen := 0, asked := 0, flushed := 0 }
    (by decide)
  exact absurd this (by decide)

/-! ### An operator's eviction that leaves the whole lease behind -/

/-- Client 1 writes alone and holds the whole lease. -/
def soleHolder : Lease.Leases :=
  { Lease.empty with
    writers := [{ client := 1, conn := 1, connected := true, seen := 0, asked := 0, flushed := 0 }]
    whole := some 1 }

/-- An eviction that only drops the writer, as `LeaseTable::evict` would without `remove`. -/
def evictWriterOnly (s : Lease.Leases) (c : Nat) : Lease.Leases :=
  { s with writers := s.writers.filter (·.client != c) }

/-- K: such an eviction leaves a holder of the whole lease that is no writer, which `Inv` rules
out: no other mount could ever be let in. The real `evict` keeps `Inv`. -/
theorem K_evict_keeps_the_whole_lease :
    Lease.Leases.Inv soleHolder ∧ ¬ Lease.Leases.Inv (evictWriterOnly soleHolder 1) ∧
      Lease.Leases.Inv (Lease.step (fun _ => none) soleHolder (.evict 1 5)) := by
  refine ⟨fun h hh => ?_, fun h => ?_, Lease.Leases.inv_step _ (fun h hh => ?_) _⟩
  · simp only [soleHolder, Lease.empty, Option.some.injEq] at hh
    subst hh
    exact ⟨fun w hw => by simp [soleHolder, Lease.empty] at hw; simp [hw], ⟨_, List.mem_cons_self, rfl⟩⟩
  · obtain ⟨_, w, hw, _⟩ := h 1 rfl
    simp [evictWriterOnly, soleHolder] at hw
  · simp only [soleHolder, Lease.empty, Option.some.injEq] at hh
    subst hh
    exact ⟨fun w hw => by simp [soleHolder, Lease.empty] at hw; simp [hw], ⟨_, List.mem_cons_self, rfl⟩⟩

/-! ### K5: a recall that never passes over a silent holder -/

def recallForever (s : Lease.Leases) (now : Nat) : Lease.Leases × Option Nat :=
  match s.whole with
  | some h => ({ s with recalled := true }, some (now + Lease.GRACE))
  | none => (s, none)

theorem K5_silent_holder_keeps_writing :
    let s := (Lease.empty.join 1 1 .nothing false 0).1
    (recallForever s 60000).1.writes 1 1 = true ∧ (s.recall 60000).1.writes 1 1 = false := by
  decide

/-! ### K6: a token check that lets a read-only token commit -/

def serveAll (s : Token.Conn) : Token.Input → Token.Conn
  | .request k => if s.closed || !decide (s.now < s.endsAt) then { s with closed := true }
                  else { s with served := s.served ++ [(k, s.now)] }
  | i => Token.step s i

theorem K6_read_only_commit_without_check :
    ((serveAll (Token.open_ { aud := .mount, exp := 100, iat := 0, write := false } 0 0) (.request .commit)).served
      = [(.commit, 0)]) ∧
    (Token.step (Token.open_ { aud := .mount, exp := 100, iat := 0, write := false } 0 0) (.request .commit)).served = [] := by
  decide

/-! ### K7: a prune that ignores what a mount holds -/

def pruneIgnoringHolding (s : Orphans.State) (now : Nat) : Orphans.State :=
  let mounts := s.mounts.filter (Orphans.alive now)
  { mounts := mounts, files := s.files.filter (fun f => mounts.any (fun m => decide (m.since < f.2))) }

theorem K7_prune_frees_a_held_file :
    let s : Orphans.State := ⟨[(5, 3)], [Orphans.Mount.mk 1 1 [5] none 4]⟩
    (5, 3) ∉ (pruneIgnoringHolding s 0).files ∧ (5, 3) ∈ (s.prune 0).files := by
  decide

/-! ### K8: API paths split but not checked -/

def componentsUnchecked (path : List Char) : List Name :=
  (splitSlash path).filter (fun part => !part.isEmpty)

theorem K8_unchecked_path_has_dotdot :
    ['.', '.'] ∈ componentsUnchecked "/a/../b".toList ∧ components "/a/../b".toList = .error Errno.EINVAL := by
  decide

/-! ### K9: a snapshot that overwrites a name -/

def snapshotOverwrite (d : Snap.Disk) (n : Name) : Snap.Disk :=
  { head := ⟨d.head.table, d.head.seq + 1⟩, snaps := Snap.setSnap d.snaps n (some d.head.table) }

theorem K9_overwrite_changes_a_snapshot :
    let d1 := (Snap.step restDisk (.commit [.create 1 (nm "n") 2 .file 420 none])).1
    ((snapshotOverwrite d1 (nm "s")).snaps (nm "s")).map (fun t => (t.get 2).isSome) = some true ∧
      (((Snap.step d1 (.snapshot (nm "s"))).1.snaps (nm "s")).map (fun t => (t.get 2).isSome)) = some false := by
  decide

/-! ### Security: a revoke that forgets earlier sessions, a delete that cuts at `now`, a quota
check that is one byte late -/

def revokeForgets (r : Security.Revocation) (s : String) : Security.Revocation :=
  { before := r.before, subs := [s] }

theorem K_revoke_forgets_breaks_monotone :
    Security.refuses { before := 0, subs := ["a"] } 5 (some "a") = true ∧
      Security.refuses (revokeForgets { before := 0, subs := ["a"] } "b") 5 (some "a") = false := by
  decide

/-- A session ended for good does not go on with a newer token. With a time it does. -/
theorem K_a_session_ended_for_good_refuses_its_next_token :
    let none_ : Security.Revocation := { before := 0, subs := [] }
    Security.refuses (Security.revoke none_ none (some "a")) 20 (some "a") = true ∧
      Security.refuses (Security.revoke none_ (some 10) (some "a")) 20 (some "a") = false ∧
      Security.refuses (Security.revoke none_ (some 10) (some "a")) 9 (some "a") = true := by
  decide

theorem K_delete_at_now_admits_its_millisecond :
    Security.refuses (Security.revoke { before := 0, subs := [] } (some 10) none) 10 none = false ∧
      Security.refuses (Security.delete { before := 0, subs := [] } 10) 10 none = true := by
  decide

def usageLate (max usage : Nat) : List Nat → Nat
  | [] => usage
  | next :: rest => usageLate max (if decide (next > max + 1) && decide (next > usage) then usage else next) rest

theorem K_quota_one_late_breaks_the_limit :
    usageLate 10 0 [11] > 10 ∧ Security.usageAfter (some 10) 0 [11] ≤ 10 := by
  decide

/-! ### Lazy loading of a mount's table -/

/-- Every key changes from 0 to 1 at seq 1. -/
def lazyS : Lazy.History Nat Nat := fun s _ => if 1 ≤ s then 1 else 0

/-- A pull to seq 1 that the mount takes first, then a fetch of key 0 that the server computed at
seq 0, before that pull: what a mount that took answers out of order would see. -/
def lazyAnswers : List (Lazy.Answer Nat) :=
  [.pull 1 (fun _ => true) (fun _ => true), .fetch 0 (fun k => k == 0)]

/-- K: taking a fetch older than the table. Key 0 changed at seq 1, the pull to 1 skipped it
because the mount did not hold it yet, and the late fetch brings it in as it was at 0. Every
answer is sound and the last pull is computed after all of them, yet key 0 stays at 0 while the
server holds 1: no later pull names it again. The rule refuses the fetch. -/
theorem K_lazy_unchecked_fetch_misses_a_change :
    let c := Lazy.run lazyS false (Lazy.start 0) lazyAnswers
    Lazy.AllSound lazyS false (Lazy.start 0) lazyAnswers ∧
      Lazy.Sound lazyS c (.pull 1 (fun _ => false) (fun _ => true)) ∧ c.last ≤ 1 ∧
      (Lazy.take lazyS false c (.pull 1 (fun _ => false) (fun _ => true))).table 0 = some 0 ∧
      lazyS 1 0 = 1 ∧
      (Lazy.take lazyS true (Lazy.run lazyS true (Lazy.start 0) lazyAnswers)
        (.pull 1 (fun _ => false) (fun _ => true))).table 0 = none := by
  refine ⟨⟨⟨by decide, fun _ _ _ _ _ => rfl⟩, trivial, trivial⟩, ⟨by decide, fun _ s h1 h2 _ => ?_⟩,
    by decide, rfl, rfl, rfl⟩
  exact absurd h2 (by simp [Lazy.run, Lazy.take, lazyAnswers, Lazy.start] at h1 ⊢; omega)

/-- A pull that names a key without its value, taken by a mount that keeps what it held for it
instead of dropping it: what a mount that ignored a directory sent without its entries did. -/
def keepUnsent {K V : Type} (S : Lazy.History K V) (c : Lazy.Client K V) (h : Nat)
    (named sent : K → Bool) : Lazy.Client K V :=
  { seen := h
    last := max c.last h
    table := fun k => match c.table k with
      | some v => if named k && sent k then some (S h k) else some v
      | none => none }

/-- K: keeping a key a pull named without its value. The mount holds key 0 from seq 0, it
changes at seq 1, and the pull to 1 names it without sending it (too many entries for the
answer). Kept, it stays 0 while the table stands at 1 and the server holds 1, so `Inv` fails
and no later pull names it again. Dropped, as `take` does, the table holds nothing stale. -/
theorem K_lazy_kept_unsent_key_goes_stale :
    let c : Lazy.Client Nat Nat := Lazy.take lazyS true (Lazy.start 0) (.fetch 0 (fun k => k == 0))
    Lazy.Sound lazyS c (.pull 1 (fun _ => true) (fun _ => false)) ∧
      ¬ Lazy.Inv lazyS (keepUnsent lazyS c 1 (fun _ => true) (fun _ => false)) ∧
      (Lazy.take lazyS true c (.pull 1 (fun _ => true) (fun _ => false))).table 0 = none := by
  refine ⟨⟨by decide, fun _ _ _ _ _ => rfl⟩, ?_, rfl⟩
  intro ⟨_, held⟩
  obtain ⟨t, h1, h2, h3⟩ := held 0 0 (by simp [keepUnsent, Lazy.take, Lazy.start, lazyS])
  simp [keepUnsent, Lazy.take, Lazy.start, lazyS] at h1 h2 h3
  omega

/-- A directory whose only entry, inode 5, is renamed from name 0 to name 1 at seq 1. -/
def renamedDir (s : Nat) (n : Nat) : Option Nat :=
  if s = 0 then (if n = 0 then some 5 else none) else (if n = 1 then some 5 else none)

/-- K: pages taken without the version check. The page for name 0 is read at seq 0 and the
page for name 1 at seq 1: the listing names inode 5 twice, which the directory never did at any
seq. With the check the versions differ (the rename stamped a new one) and the listing is not
taken. -/
theorem K_listing_without_version_check :
    let pages : List (Nat × (Nat → Bool)) := [(0, fun n => n == 0), (1, fun n => n == 1)]
    Lazy.Stamped renamedDir id ∧ id 0 ≠ id 1 ∧
      ∀ s, ∃ n, Lazy.assemble renamedDir pages n ≠ renamedDir s n := by
  refine ⟨fun s => ⟨by simp, fun _ => by simp⟩, by decide, fun s => ?_⟩
  by_cases hs : s = 0
  · exact ⟨1, by subst hs; decide⟩
  · exact ⟨0, by simp [Lazy.assemble, renamedDir, hs]⟩

/-! ### Revoking one's own session -/

/-- K: a self-revoke that takes the session from the request. A token of session `a` asks for
`b`, and `b`'s tokens are refused from then on. Taking the session from the token's claims, as
`revokeSelf` does, leaves `b` alone. -/
theorem K_revoke_by_request_reaches_another_session :
    let r : Security.Revocation := { before := 0, subs := [] }
    Security.refuses (Security.revoke r none (some "b")) 5 (some "b") = true ∧
      Security.refuses (Security.revokeSelf r "a") 5 (some "b") = false := by
  decide

/-! ### Pruning revoked sessions -/

/-- K: pruning without capping token life at admission. Session `s` was revoked at 10 and
pruned at 20 with a one-second life; a token for it issued at 5 that runs to 100 gets in at 20.
With `--max-token-life` it is refused: it lives 95 seconds. -/
theorem K_prune_without_life_cap_admits_a_revoked_token :
    let r : Security.Timed := { before := 0, subs := [("s", 10)] }
    let pruned := Security.prune 1 20 r
    (decide (20 ≤ 100) && !Security.refusesTimed pruned 5 (some "s")) = true ∧
      Security.admitTimed 1 pruned 5 100 20 (some "s") = false := by
  decide

/-- K: a prune that forgets how far ahead a token may be stamped. A token stamped 60 ahead of its
issue at 100 lives until 260 with a life of 100. Its session, revoked at 100, was pruned at 206
with a keep of life and grace, and the token got in again. -/
theorem K_prune_without_the_stamp_ahead_admits_a_revoked_token :
    let r : Security.Timed := { before := 0, subs := [("s", 100)] }
    Security.admitTimed 100 (Security.prune (100 + 5) 206 r) 160 260 206 (some "s") = true ∧
      Security.admitTimed 100 (Security.prune (100 + 60 + 5) 206 r) 160 260 206 (some "s") = false := by
  decide

/-- The prune before S3 keys: every session is dropped once `keep` has passed. -/
def pruneEverySession (keep now : Nat) (r : Security.Timed) : Security.Timed :=
  { r with subs := r.subs.filter (fun p => decide (now ≤ p.2 + keep)) }

/-- K: pruning S3 key sessions like mount sessions. Key session `s3-k` was revoked at 10; at
20 with a one-second keep the plain prune forgets it and the key, which has no expiry, is no
longer refused. The prune in the code keeps it. -/
theorem K_prune_forgets_a_revoked_key :
    let r : Security.Timed := { before := 0, subs := [("s3-k", 10)] }
    Security.refusesTimed (pruneEverySession 1 20 r) 5 (some "s3-k") = false ∧
      Security.refusesTimed (Security.prune 1 20 r) 5 (some "s3-k") = true := by
  decide

/-! ### A zeroed log tail -/

/-- K: a log tail that was not zeroed, as in a recycled file, still holds an old record (99).
Record 1 is synced and survives, and recovery reads the stale record as if it were written
here: no prefix of what was written is what comes back. Over zeros it reads `[1]`. -/
theorem K_unzeroed_tail_replays_a_stale_record :
    let stale := [Prealloc.Cell.record 1, .record 99]
    Prealloc.Survives 1 stale stale ∧ Prealloc.recover stale = [1, 99] ∧
      (¬ ∃ k, [1].take k = [1, 99]) ∧
      Prealloc.recover (Prealloc.file [1] 1) = [1] := by
  refine ⟨.synced _ (.kept _ (.nil 0)), rfl, ?_, rfl⟩
  intro ⟨k, h⟩
  have := congrArg List.length h
  simp at this
  omega

/-- K: a recovery that reads past a cell failing the check. Record 1 is synced, record 2 is
torn and record 3 reached the disk: skipping the torn one brings back 3 without 2, a hole.
Stopping at the first bad cell, as `replay` does, gives `[1]`. -/
theorem K_skipping_recovery_leaves_a_hole :
    let after := [Prealloc.Cell.record 1, .bad, .record 3]
    Prealloc.Survives 1 (Prealloc.file [1, 2, 3] 0) after ∧
      Prealloc.recoverSkipping after = [1, 3] ∧ Prealloc.recover after = [1] := by
  exact ⟨.synced _ (.torn _ (.kept _ (.nil 0))), rfl, rfl⟩

/-! ### Confined tokens -/

/-- The disk of the confinement controls: `/in` (2), the root of the token, holds file `f` (4);
`/out` (3) is outside. -/
def confineDisk : Table :=
  let ops : List Op := [.create rootIno ['i', 'n'] 2 .dir 0o755 none,
    .create rootIno ['o', 'u', 't'] 3 .dir 0o755 none, .create 2 ['f'] 4 .file 0o644 none]
  match (Table.fresh 0o755 0).applyOps ops 1 with
  | .ok t => t
  | .error _ => Table.fresh 0o755 0

def confineInside (j : Ino) : Bool := j == 2 || j == 4

/-- Whether `op` on `confineDisk` goes through and changes `/out`, which is neither inside nor
new. -/
def changesOut (op : Op) : Bool :=
  match confineDisk.applyOp op 2 with
  | .ok t => t.get 3 != confineDisk.get 3
  | .error _ => false

/-- K: a rename checked by its source directory alone moves `f` out of the root into `/out`.
The check in the code refuses it: the new parent is outside. -/
theorem K_confine_rename_checked_at_source_moves_out :
    let op : Op := .rename 2 ['f'] 3 ['f']
    confineInside 2 = true ∧ changesOut op = true ∧ (confineDisk.get 3).isSome ∧
      Confine.opInside confineInside op = false := by
  decide

/-- K: a link checked by its inode alone puts `f` in `/out`. The code checks the directory. -/
theorem K_confine_link_checked_at_inode_reaches_out :
    let op : Op := .link 3 ['g'] 4
    confineInside 4 = true ∧ changesOut op = true ∧ Confine.opInside confineInside op = false := by
  decide

/-! ### atime -/

/-- A disk with one file `f`, inode 2, made at seq 1. -/
def atimeDisk : Table :=
  match (Table.fresh 0o755 0).create rootIno ['f'] 2 .file 0o644 none 1 with
  | .ok t => t
  | .error _ => Table.fresh 0o755 0

/-- K: a read recorded as a utimensat (`setattr` with only an atime), which stamps the ctime.
The version of `f` moves at seq 2 and `if_version` refuses a write that only followed a read.
`Op::Accessed` keeps it. -/
theorem K_accessed_stamping_breaks_if_version :
    (match atimeDisk.setattr 2 none none (some 9) 2 with
      | .ok t => version t [['f']]
      | .error _ => none) ≠ version atimeDisk [['f']] ∧
      version (atimeDisk.accessed 2 9) [['f']] = version atimeDisk [['f']] := by
  decide

/-! ### Appends across mounts -/

/-- K: appends as positional writes at the end each mount last saw. Two mounts both saw an
empty file and append `[1]` and `[2]`: the second write lands on the first, and the file holds
`[2]`. Resolved by the server at commit, both land, in the order it took them. -/
theorem K_append_at_the_end_a_mount_saw_overwrites :
    Append.serveAt ([] : List Nat) [(0, [1]), (1, [2])] 0 = [2] ∧
      Append.serve ([] : List Nat) [(0, [1]), (1, [2])] = [1, 2] := by
  decide

/-- K: the kernel cut one write, `[1, 2]`, at a page boundary into two requests, and they went in
two commits with another mount's append `[9]` taken in between: no byte is lost, and the write is
nowhere whole. -/
theorem K_append_in_two_requests_is_torn :
    Append.serve ([] : List Nat) [(0, [1]), (1, [9]), (0, [2])] = [1, 9, 2] ∧
      Append.serve ([] : List Nat) [(0, [1, 2]), (1, [9])] = [1, 2, 9] := by
  decide

/-! ### Unsent bytes: a guard on what `take` has not handed over yet only -/

/-- K: this mount wrote 1 and `take` handed it over; another mount's 2 at the same place came in
and a read fetched it before the commit was built. The commit carries 2. -/
theorem K_guarding_only_dirty_bytes_ships_anothers :
    let inputs := [.write 0 1, .take, .drop 0, .fill 0 2]
    (Unsent.run (fun s i => s.dirty i) inputs).cache 0 = some 2 ∧
      (Unsent.run Unsent.State.unsent inputs).cache 0 = some 1 := by
  decide

/-- K: a full cache drops the byte before the commit was built: the commit carries a hole. -/
theorem K_guarding_only_dirty_bytes_loses_them :
    let inputs := [.write 0 1, .take, .drop 0]
    (Unsent.run (fun s i => s.dirty i) inputs).cache 0 = none ∧
      (Unsent.run Unsent.State.unsent inputs).cache 0 = some 1 := by
  decide

/-! ### S3 keys: a check that forgets the key's mode, its disk, its session or its expiry -/

def s3Key (write : Bool) : S3.Key :=
  { disk := "d1", kid := 7, iat := 5, exp := some 100, write := write, session := "s3-a" }

def admitsAnyMode (kids : List Nat) (r : Security.Revocation) (now : Nat) (k : S3.Key)
    (q : S3.Request) : Bool :=
  S3.admits kids r now { k with write := true } q

def admitsAnyDisk (kids : List Nat) (r : Security.Revocation) (now : Nat) (k : S3.Key)
    (q : S3.Request) : Bool :=
  S3.admits kids r now k { q with bucket := none }

def admitsUnrevoked (kids : List Nat) (now : Nat) (k : S3.Key) (q : S3.Request) : Bool :=
  S3.admits kids { before := 0, subs := [] } now k q

def admitsUnexpiring (kids : List Nat) (r : Security.Revocation) (now : Nat) (k : S3.Key)
    (q : S3.Request) : Bool :=
  S3.admits kids r now { k with exp := none } q

theorem K_S3_any_mode_lets_a_read_only_key_write :
    admitsAnyMode [7] { before := 0, subs := [] } 50 (s3Key false) ⟨some "d1", true⟩ = true ∧
      S3.admits [7] { before := 0, subs := [] } 50 (s3Key false) ⟨some "d1", true⟩ = false := by
  decide

theorem K_S3_any_disk_lets_a_key_reach_another_disk :
    admitsAnyDisk [7] { before := 0, subs := [] } 50 (s3Key true) ⟨some "d2", false⟩ = true ∧
      S3.admits [7] { before := 0, subs := [] } 50 (s3Key true) ⟨some "d2", false⟩ = false := by
  decide

theorem K_S3_unrevoked_lets_a_revoked_key_in :
    admitsUnrevoked [7] 50 (s3Key true) ⟨some "d1", false⟩ = true ∧
      S3.admits [7] (Security.revoke { before := 0, subs := [] } none (some "s3-a")) 50 (s3Key true)
        ⟨some "d1", false⟩ = false := by
  decide

theorem K_S3_unexpiring_lets_an_expired_key_in :
    admitsUnexpiring [7] { before := 0, subs := [] } 101 (s3Key true) ⟨some "d1", false⟩ = true ∧
      S3.admits [7] { before := 0, subs := [] } 101 (s3Key true) ⟨some "d1", false⟩ = false := by
  decide

/-! ### Access: a one-use record kept only in memory, no owner check, a grace before a list
change drops a connection, a list check that refuses everyone on an empty list -/

/-- The one-use record in memory only: a restart forgets which mount took a session. -/
def forgetOnRestart (_ : Access.Server) : Access.Server :=
  { consumed := fun _ => none }

/-- No owner check: every hello of a one-use session gets in and the first owner stays. -/
def admitAlways (s : Access.Server) (sub client : String) : Bool × Access.Server :=
  (true, (Access.consume s sub client).2)

def oneUseRun : List Access.Input :=
  [.hello "s" "a", .restart, .hello "s" "b"]

theorem K_Access_volatile_record_lets_a_second_mount_in :
    (Access.runWith Access.consume forgetOnRestart ⟨fun _ => none⟩ oneUseRun).2 =
        [("s", "a", true), ("s", "b", true)] ∧
      (Access.run ⟨fun _ => none⟩ oneUseRun).2 = [("s", "a", true), ("s", "b", false)] := by
  decide

theorem K_Access_no_owner_check_lets_a_second_mount_in :
    (Access.runWith admitAlways Access.restart ⟨fun _ => none⟩ [.hello "s" "a", .hello "s" "b"]).2 =
      [("s", "a", true), ("s", "b", true)] := by
  decide

/-- A list change that gives the connection the token grace instead of ending it now. -/
def stepGrace (c : Access.Conn) : Access.Event → Access.Conn
  | .setAllowed allowed =>
    if Access.admits allowed c.peer c.anywhere then c else { c with endsAt := min c.endsAt (c.now + 5) }
  | e => Access.step c e

def liveConn : Access.Conn :=
  { peer := 9, anywhere := false, now := 0, endsAt := 100, served := [] }

theorem K_Access_grace_serves_after_the_list_left_it_out :
    (stepGrace (stepGrace liveConn (.setAllowed [⟨1, 2⟩])) .request).served = [0] ∧
      (Access.steps (Access.step liveConn (.setAllowed [⟨1, 2⟩])) [.request]).served = [] := by
  decide

/-- A list check without the empty case: an empty list refuses everyone. -/
def admitsListed (allowed : List Access.Net) (peer : Nat) (anywhere : Bool) : Bool :=
  anywhere || allowed.any (·.holds peer)

theorem K_Access_empty_list_refuses_without_the_empty_case :
    admitsListed [] 9 false = false ∧ Access.admits [] 9 false = true := by
  decide

/-! ### Import of an existing bucket -/

/-- A bucket read without the etag condition, after another tool put new content, answers that
content next to a byte of the copy: a mix of two versions, where the code answers the listed
object. -/
theorem IM_read_without_etag_mixes_two_versions :
    let f := Import.run {} (Import.init [1, 2]) [.copy, .put [9, 9]]
    Import.read { readAny := true } f [(0, true), (1, false)] = some [1, 9] ∧
      Import.read {} f [(0, true), (1, false)] = some [1, 2] := by
  decide

/-- A copier without the etag condition copies the later version, and a read of the copy then
answers it. -/
theorem IM_copy_without_etag_shows_a_later_version :
    let f := Import.run { copyAny := true } (Import.init [1, 2]) [.put [9, 9], .copy]
    Import.read {} f [(0, true), (1, true)] = some [9, 9] ∧ Import.visible f 0 = some 1 := by
  decide

/-- A verify that does not hash the copy lets the delete go with a damaged copy; the code's
refuses. A file not copied yet refuses the delete too. -/
theorem IM_verify_without_checksum_deletes_over_a_damaged_copy :
    let fs := [Import.run {} (Import.init [1]) [.copy, .damage [5]]]
    (Import.deleteSource { verifyNoSum := true } false fs).isSome = true ∧
      fs.map (·.copy) = [some [5]] ∧ Import.deleteSource {} false fs = none ∧
      Import.deleteSource {} false [Import.run {} (Import.init [1]) [.copy], Import.init [2]] = none := by
  decide

/-- A copier without the etag condition records the checksum of a later version; once the key
holds the listed content again, verify passes and the delete goes with a copy that is not it. -/
theorem IM_copy_without_etag_passes_verify :
    let fs := [Import.run { copyAny := true } (Import.init [1]) [.put [9], .copy, .put [1]]]
    (Import.deleteSource {} false fs).isSome = true ∧ fs.map (·.copy) = [some [9]] := by
  decide

/-- An object that changed before its copy refuses the delete while one byte of the file is still
read from it. Written over whole it is left out: the delete goes, and leaves that object. -/
theorem IM_a_partly_written_file_is_not_left_out :
    let copied := Import.run {} (Import.init [1]) [.copy]
    let file := Import.run {} (Import.init [1, 2]) [.put [9], .copy, .write 0 5]
    let whole := Import.step {} file (.write 1 6)
    Import.deleteSource {} false [copied, file] = none ∧
      Import.deleteSource {} false [copied, whole] = some [{ copied with bucket := none }, whole] ∧
      whole.bucket = some [9] := by
  decide

/-- A delete that takes every object of the listing loses the newer one of a file that was left out. -/
theorem IM_deleting_what_was_left_out_loses_the_newer_object :
    let whole := Import.run {} (Import.init [1]) [.put [9], .copy, .write 0 5]
    (Import.deleteSource { deleteLeftOut := true } false [whole]).map (·.map (·.bucket)) = some [none] ∧
      Import.deleteSource {} false [whole] = some [whole] ∧ whole.bucket = some [9] := by
  decide

/-- An import complete with its first round no longer reads the bucket, and a file whose object changed
before its copy then has nothing to read. The code's stays open for that file. -/
theorem IM_complete_too_early_leaves_a_file_without_its_bytes :
    let fs := [Import.run {} (Import.init [1]) [.put [9], .copy]]
    Import.complete { completeEarly := true } fs = true ∧ Import.complete {} fs = false ∧
      fs.map (Import.readByte {} · 0 true) = [none] := by
  decide

/-! ### What counts as not there -/

/-- `x`, which only somebody else's object is at. -/
def theirs : Absent.Store := fun key => if key = [120] then some [7] else none

/-- Every 403 taken for "not there": a put writes over an object it may not read, and a delete takes
it. The code's listing brings the key, and both end in an error. -/
theorem AB_every_403_as_absent_loses_a_forbidden_object :
    let listing := [some [120]]
    (Absent.put { deniedIsAbsent := true } false theirs [120] none [1] .denied listing).2 [120] = some [1] ∧
      (Absent.delete { deniedIsAbsent := true } theirs [120] (some [1]) .denied listing).2 [120] = none ∧
      (Absent.put {} false theirs [120] none [1] .denied listing).1 = .error ∧
      (Absent.delete {} theirs [120] (some [1]) .denied listing).1 = .error := by
  decide

/-- A listing that goes on after the key itself never brings it: the same loss. The code's starts
before it. -/
theorem AB_a_listing_from_one_key_too_far_loses_a_forbidden_object :
    let listing (far : Bool) := ([[120]].filter (Absent.offset [120] far < ·)).map some
    (Absent.put {} false theirs [120] none [1] .denied (listing true)).2 [120] = some [1] ∧
      (Absent.put {} false theirs [120] none [1] .denied (listing false)).1 = .error := by
  decide

/-- A store that ignores the condition of a write: what another tool put at the key since the look is
gone, by a put and by a delete. One that checks it refuses both. -/
theorem AB_an_unchecked_write_loses_a_change_since_the_look :
    (Absent.arrive false theirs [120] (some [1]) (some [2])).2 [120] = some [2] ∧
      (Absent.arrive false theirs [120] (some [1]) none).2 [120] = none ∧
      (Absent.arrive true theirs [120] (some [1]) (some [2])).2 [120] = some [7] ∧
      (Absent.arrive true theirs [120] (some [1]) none).2 [120] = some [7] := by
  decide

/-- Every 403 taken for "not there" makes a folder of an empty file it may not read. -/
theorem AB_every_403_as_absent_makes_a_folder_of_a_file :
    Absent.probe { deniedIsAbsent := true } false .denied = .folder ∧
      Absent.probe {} false .denied = .error := by
  decide

/-- What the rule costs: an empty file that is forbidden, beside a folder object of its name, is taken
for that folder, where an error would name it (FINDINGS F8). Allowed, it is the file. -/
theorem AB_a_forbidden_file_hides_behind_its_folder_object :
    Absent.probe {} true .denied = .folder ∧ Absent.probe {} true (.object []) = .file := by
  decide

/-! ### Extended attributes -/

/-- A commit that keeps the ops before the one refused: what the server answers then differs
from a log replay that skips the refused commit. -/
def partialCommit (a : Xattr.Attrs) : List Xattr.Op → Xattr.Attrs
  | [] => a
  | op :: ops =>
    match Xattr.step a op with
    | some b => partialCommit b ops
    | none => a

theorem X_partial_commit_keeps_half_a_refused_commit :
    let c := [Xattr.Op.set 1 5 false false, Xattr.Op.set 1 6 true false]
    partialCommit [] c = [(1, 5)] ∧ Xattr.serve [] [c] = [] := by
  decide

/-- setxattr without the `XATTR_CREATE` check: the second creator overwrites the first. -/
def stepNoCreate (a : Xattr.Attrs) : Xattr.Op → Option Xattr.Attrs
  | .set n v _ replace => Xattr.step a (.set n v false replace)
  | op => Xattr.step a op

theorem X_create_without_the_check_lets_the_second_win :
    let both := [[Xattr.Op.set 1 5 true false], [Xattr.Op.set 1 6 true false]]
    both.foldl (fun a c => (c.foldlM stepNoCreate a).getD a) [] = [(1, 6)] ∧
      Xattr.get (Xattr.serve [] both) 1 = some 5 := by
  decide

/-! ### File locks across mounts -/

def lk (client owner start stop : Nat) (write : Bool) : Locks.Lock :=
  ⟨client, owner, start, stop, write⟩

/-- A server that grants every lock: two mounts both hold a write lock on byte 0. -/
def grantAlways (s : Locks.State) : Locks.Input → Locks.State
  | .set l unlock now => { s with held := s.held.flatMap (Locks.cut l) ++ (if unlock then [] else [l]) }
  | i => Locks.step s i

theorem L_grant_without_the_check_lets_two_writers_in :
    let inputs := [Locks.Input.set (lk 1 0 0 9 true) false 0, .set (lk 2 0 0 0 true) false 0]
    (inputs.foldl grantAlways ⟨[], [], []⟩).held = [lk 1 0 0 9 true, lk 2 0 0 0 true] ∧
      (Locks.run ⟨[], [], []⟩ inputs).held = [lk 1 0 0 9 true] := by
  decide

/-- A check that compares mounts only: two processes of one mount both write byte 0. -/
def conflictsByMount (a b : Locks.Lock) : Bool :=
  a.client != b.client && Locks.overlap a b && (a.write || b.write)

theorem L_check_by_mount_lets_two_owners_of_one_mount_in :
    conflictsByMount (lk 1 0 0 0 true) (lk 1 1 0 0 true) = false ∧
      Locks.conflicts (lk 1 0 0 0 true) (lk 1 1 0 0 true) = true := by
  decide

/-- A server that never lets the locks of a mount that died go: they block the others for good. -/
def stepKeep (s : Locks.State) : Locks.Input → Locks.State
  | .set l unlock now =>
    if !unlock && s.held.any (Locks.conflicts l) then s
    else { s with held := s.held.flatMap (Locks.cut l) ++ (if unlock then [] else [l]) }
  | i => Locks.step s i

theorem L_locks_of_a_dead_mount_kept_block_for_good :
    let inputs := [Locks.Input.set (lk 1 0 0 0 true) false 0, .leave 1 false 1,
      .set (lk 2 0 0 0 true) false 6]
    (inputs.foldl stepKeep ⟨[], [], []⟩).held = [lk 1 0 0 0 true] ∧
      (Locks.run ⟨[], [], []⟩ inputs).held = [lk 2 0 0 0 true] := by
  decide

/-- A mount that never learns of the signal, as with fuser answering FUSE_INTERRUPT with ENOSYS:
the waiter of a killed process asks on and takes the lock once it is free. -/
def stepNoCancel (s : Locks.State) : Locks.Input → Locks.State
  | .cancel _ => s
  | i => Locks.step s i

theorem L_ignored_cancel_grants_a_cancelled_waiter :
    let inputs := [Locks.Input.set (lk 1 0 0 9 true) false 0, .wait 7 (lk 2 0 0 9 true),
      .cancel 7, .set (lk 1 0 0 9 true) true 1, .retry 7 1]
    (inputs.foldl stepNoCancel ⟨[], [], []⟩).held = [lk 2 0 0 9 true] ∧
      (Locks.run ⟨[], [], []⟩ inputs).held = [] := by
  decide

/-! ### Store ack: the local ack, the owner read before the put, a put without its condition -/

/-- The local ack: a commit acknowledged once the server's log holds it is gone with the data
dir, where `Ack::Store` acknowledges nothing until the store has it. -/
theorem SA_local_ack_loses_with_the_data_dir :
    let inputs := [StoreAck.Input.open 0, .commit 0 7, .lose 0]
    (StoreAck.run { storeAck := false } StoreAck.init inputs).acked = [(0, 7)] ∧
      (StoreAck.run { storeAck := false } StoreAck.init inputs).log = [] ∧
      (StoreAck.run StoreAck.code StoreAck.init inputs).acked = [] := by
  decide

/-- The owner read before the put: server 0 reads that it owns the disk, server 1 takes it
over, commits, checkpoints and collects the segment, and server 0's put lands under the freed
name, outside the history. Both acknowledged a record at seq 0. -/
theorem SA_owner_read_first_acks_two_records_at_one_seq :
    let inputs := [StoreAck.Input.open 0, .commit 0 1, .check 0, .open 1, .commit 1 2, .check 1,
      .put 1, .checkpoint 1, .gc, .put 0]
    (StoreAck.run { checkFirst := true } StoreAck.init inputs).acked = [(0, 2), (0, 1)] ∧
      (StoreAck.run { checkFirst := true } StoreAck.init inputs).log = [2] := by
  decide

/-- A put without its condition: a server that lost the disk puts over the owner's segment and
the history no longer holds what the owner acknowledged. -/
theorem SA_unconditional_put_overwrites_an_acked_record :
    let inputs := [StoreAck.Input.open 0, .open 1, .commit 1 2, .put 1, .check 1, .commit 0 1,
      .put 0]
    (StoreAck.run { blind := true } StoreAck.init inputs).acked = [(0, 2)] ∧
      (StoreAck.run { blind := true } StoreAck.init inputs).log = [1] := by
  decide

/-! ### Exclusive mounts: a join that ignores the holder -/

/-- A join that does not look for an exclusive holder lets a second writer in next to it. -/
theorem EX_join_ignoring_the_holder_lets_a_second_writer_in :
    let inputs := [Exclusive.Input.join 1 .exclusive, .join 2 .auto]
    (Exclusive.run false inputs).exclusive = some 1 ∧ (Exclusive.run false inputs).writers = [2, 1] ∧
      (Exclusive.run true inputs).writers = [1] := by
  decide

/-! ### Workload identity: no audience check, a role in any account, no disk binding -/

/-- Without the audience check, an ID token the issuer made for another service gets in. -/
theorem ID_no_audience_check_lets_another_services_token_in :
    let p := [Identity.Principal.oidc 1 2 3 4 true]
    let token := Identity.Credential.oidc 1 [9] 3 4 (some 10) 100
    Identity.admit { anyAudience := true } p 7 10 token = some true ∧
      Identity.admit {} p 7 10 token = none := by
  decide

/-- Matching a role by name alone lets a role of that name in another account in. -/
theorem ID_role_by_name_lets_another_account_in :
    let p := [Identity.Principal.aws 1 .role 5 true]
    let request := Identity.Credential.aws 7 10 true (some (.session 2 5))
    Identity.admit { anyAccount := true } p 7 10 request = some true ∧
      Identity.admit {} p 7 10 request = none := by
  decide

/-- Without the disk binding, a request signed for one disk opens another that trusts the
same role. -/
theorem ID_no_disk_binding_opens_a_disk_not_named :
    let p := [Identity.Principal.aws 1 .role 5 true]
    let request := Identity.Credential.aws 7 10 true (some (.session 1 5))
    Identity.admit { anyDisk := true } p 8 10 request = some true ∧
      Identity.admit {} p 8 10 request = none := by
  decide

/-- Without the header check a request that slips others in beside the signed ones goes on to STS. -/
theorem ID_any_headers_sends_a_changed_request_on :
    let p := [Identity.Principal.aws 1 .role 5 true]
    let request := Identity.Credential.aws 7 10 false (some (.session 1 5))
    Identity.admit { anyHeaders := true } p 7 10 request = some true ∧
      Identity.admit {} p 7 10 request = none := by
  decide

/-! ### Tokens from the future -/

/-- Admission before the check of `iat`: a token dated ahead outlives a revocation of all that
was issued up to now. The code refuses it. -/
theorem T_was_future_token_outlives_a_revocation :
    let ahead : Token.Claims := { aud := .mount, exp := 5000, iat := 4000000, write := true }
    (decide (ahead.exp < 100) || Token.revoked ahead.iat 100001) = false ∧
      Token.admit true ahead 100000 100001 = 13 := by
  decide

/-! ### An exclude check that looked only for directories with entries -/

/-- `/other/k1` is a file, and `chat/k1/` belongs to another disk. -/
def exT2 : Table :=
  match abaT0.applyOps
    [.create 1 (nm "other") 2 .dir 493 none, .create 2 (nm "k1") 3 .file 420 none] 1 with
  | .ok t => t
  | .error _ => abaT0

/-- Renaming `/other` to `/chat` would put that file at the prefix: the op names neither, so
only what is at the prefix afterwards shows it, which is no directory. -/
theorem P_rename_above_brings_a_file_to_the_prefix :
    let op := Op.rename 1 (nm "other") 1 (nm "chat")
    Plain.intoPrefix exT2 [nm "chat", nm "k1"] op = false ∧
      (exT2.applyOps [op] 2).toOption.bind (fun t => (t.resolve [nm "chat", nm "k1"]).toOption) = some 3 ∧
      Plain.checkNamespace exT2 [op] [[nm "chat", nm "k1"]] = .error Errno.EACCES := by
  decide

/-! ### Editors that check before they rename -/

/-- `/new` (inode 3) is an edit of `/f` (inode 2) as it was at seq 1; at seq 2 the API wrote `/f`. -/
def edited : Table × Table :=
  let before := match abaT0.applyOps
    [.create 1 (nm "f") 2 .file 420 none, .create 1 (nm "new") 3 .file 420 none] 1 with
    | .ok t => t
    | .error _ => abaT0
  (before, match before.applyOps [.write 2 0 [7]] 2 with | .ok t => t | .error _ => before)

/-- The errno of a refused replace, 0 for one that goes ahead. -/
def refusal : Except Nat (List Op) → Nat
  | .ok _ => 0
  | .error e => e

/-- A plain rename, after a check that was made before the API's write, puts the edit over that
write; the replace, whose check is in the commit, is refused, and goes ahead on the old table. -/
theorem R_was_rename_after_the_check_loses_a_write :
    (edited.2.applyOps [.rename 1 (nm "new") 1 (nm "f")] 3).toOption.bind
        (fun t => (t.resolve [nm "f"]).toOption) = some 3 ∧
      refusal (Replace.ops edited.2 1 (nm "new") 1 (nm "f") 2 1) = Errno.ECANCELED ∧
      refusal (Replace.ops edited.1 1 (nm "new") 1 (nm "f") 2 1) = 0 := by
  decide

/-- Mount 2 answered line 7 and has not sent it when mount 1 reads the version and replaces the
file. The check of the version alone lets the edit go ahead without the line; with the hold the
edit waits, and once mount 2 sent the line the version is another. -/
theorem H_was_the_version_check_alone_loses_an_unsent_line :
    let s := Hold.run {} [.join 1, .join 2, .write 2 7]
    (s.version == 0) = true ∧ s.answered = [7] ∧ s.file = [] ∧
      Hold.goes s 1 0 = false ∧
      Hold.goes (Hold.run s [.ask, .flush 2]) 1 0 = false ∧
      (Hold.run s [.ask, .flush 2]).file = [7] := by
  decide

/-- Mounts that send what they hold when asked, as for a checkpoint, and go on answering writes: a
line answered between that and the commit is lost. One that holds back its writes does not answer
it before the commit. -/
theorem H_sending_without_holding_back_loses_a_line :
    let inputs : List Hold.Input := [.join 1, .join 2, .ask, .flush 2, .write 2 7]
    Hold.goes (Hold.run {} inputs (holdsBack := false)) 1 0 = true ∧
      (Hold.run {} inputs (holdsBack := false)).answered = [7] ∧
      (Hold.run {} inputs (holdsBack := false)).file = [] ∧
      Hold.goes (Hold.run {} inputs) 1 0 = true ∧ (Hold.run {} inputs).answered = [] := by
  decide

/-! ### One lock for all disks -/

/-- The turns as they were: every call wants the same lock, whatever its disk. -/
def oneLock (wanted : List Turns.Turn) : List Turns.Turn :=
  wanted.map fun t => { t with disk := 0, alone := true }

/-- While call 1 lists the bucket of disk 7, a PUT of disk 8 waited with one lock for all; with a
turn per disk it goes ahead, and a second call on disk 7 still waits. -/
theorem U_was_one_lock_holds_up_every_disk :
    let listing : List Turns.Turn := [⟨1, 7, true⟩]
    let put : List Turns.Turn := [⟨2, 8, false⟩]
    Turns.step (oneLock listing) (.take (oneLock put)) = oneLock listing ∧
      Turns.step listing (.take put) = put ++ listing ∧
      Turns.step listing (.take [⟨3, 7, false⟩]) = listing := by
  decide

/-! ### A hello that comes late -/

/-- Taking whichever hello is worked on last, as it was: the live connection's commits are refused. -/
def anyHello (s : Lease.Leases) (c conn : Nat) (r : Lease.Resume) (now : Nat) : Lease.Leases :=
  (s.admit c conn r now).1

theorem S_a_late_hello_took_the_place_of_the_live_one :
    let s := ((Lease.empty.join 1 1 .nothing false 0).1.join 1 3 .whole false 10).1
    (anyHello s 1 2 .whole 20).writes 1 3 = false ∧
      (s.join 1 2 .whole true 20).2 = .late ∧ (s.join 1 2 .whole true 20).1.writes 1 3 = true := by
  decide

/-! ### Taking a listing in twice -/

/-- A create that lists again on top of what a server that stopped halfway had committed takes keys in
twice; the code empties the disk first. Nobody is served the half, as anyone was before. -/
theorem G_listing_over_a_partial_one_takes_keys_twice :
    let bucket := [nm "a", nm "b"]
    let half := (Listing.create [] bucket Listing.new (.stopsAfter 1)).1
    ((Listing.create [] bucket half .goesThrough true).1.taken = [nm "a", nm "a", nm "b"]) ∧
      (Listing.create [] bucket half .goesThrough).1.taken = bucket ∧
      half.taken = [nm "a"] ∧ Listing.served half = none := by
  decide

/-- An object `prefix/`, as the S3 console makes one for a folder, taken for a file gives the disk one
without a name. -/
theorem G_the_root_object_is_no_file :
    (Listing.create [] [[], nm "a"] Listing.new .goesThrough false true).1.taken = [[], nm "a"] ∧
      (Listing.create [] [[], nm "a"] Listing.new .goesThrough).1.taken = [nm "a"] := by
  decide

/-! ### Locks without caps -/

/-- Unlocking the middle of a range leaves two locks for one: without the cap a mount grows its
locks that way for good. With it, the unlock is refused once the mount holds all it may. -/
theorem L_splits_grow_past_a_cap :
    let held : Locks.State := ⟨[lk 1 0 0 9 true], [], []⟩
    (Locks.setLock held (lk 1 0 4 5 true) true 0).held.length = 2 ∧
      (Locks.request 1 10 false held (lk 1 0 4 5 true) true 0).held = held.held ∧
      (Locks.request 1 10 false held (lk 1 0 0 9 true) true 0).held = [] := by
  decide

/-! ### A mount that keeps no mark -/

/-- As the shell scripts had it: a write leaves no trace outside the mount. -/
def markless (s : Session.State) : Session.Input → Session.State
  | .write => { s with held := s.held || s.alive }
  | i => Session.step s i

/-- Killed with a change held back it answers `saved`. With the mark it does not, and once a
command found it dead there is a notice. -/
theorem M_without_a_mark_a_kill_looks_saved :
    let inputs : List Session.Input := [.start, .write, .die, .settle]
    let without := inputs.foldl markless {}
    (Session.saved without = true ∧ without.gone = true) ∧
      Session.saved (Session.run {} inputs) = false ∧
      (Session.run {} inputs).notice = true := by
  decide

/-! ### A disk known by its id alone -/

/-- Any mount that comes back is let in while there is a disk. -/
def byId (s : Birth.State) : Birth.Input → Birth.State
  | .comeBack identity => if s.disk.isSome then { s with took := identity :: s.took } else s
  | i => Birth.step s i

/-- The new disk takes the old one's write. With identities it does not. -/
theorem N_by_id_alone_old_writes_land_on_the_new_disk :
    let inputs : List Birth.Input := [.create, .purge, .create, .comeBack 0]
    (inputs.foldl byId {}).took = [0] ∧ (inputs.foldl byId {}).disk = some 1 ∧
      (Birth.run {} inputs).took = [] := by
  decide

/-- Tokens and births compared in whole seconds, or with a minute of slack for a clock that is behind. -/
def loosely (same : Nat → Nat → Bool) (s : Birth.State) : Birth.Input → Birth.State
  | .open_ token =>
    if token ∈ s.tokens ∧ s.disk.isSome ∧ same s.tokensFrom token.1 then
      { s with opened := token :: s.opened }
    else s
  | i => Birth.step s i

/-- A disk purged and made again within a second opens to a token of the one before. -/
theorem N_in_whole_seconds_an_old_token_opens_the_new_disk :
    let inputs : List Birth.Input := [.create, .mint, .tick 5, .purge, .create, .open_ (1, 0)]
    (inputs.foldl (loosely fun from_ at_ => from_ / 1000 ≤ at_ / 1000) {}).opened = [(1, 0)] ∧
      (Birth.run {} inputs).opened = [] := by
  decide

theorem N_with_slack_an_old_token_opens_the_new_disk :
    let inputs : List Birth.Input := [.create, .mint, .tick 5000, .purge, .create, .open_ (1, 0)]
    (inputs.foldl (loosely fun from_ at_ => from_ ≤ at_ + 60000) {}).opened = [(1, 0)] ∧
      (Birth.run {} inputs).opened = [] := by
  decide

/-- A create that answers in the millisecond of the birth. -/
def hurried (s : Birth.State) : Birth.Input → Birth.State
  | .create => { Birth.step s .create with now := s.now }
  | .mint => match s.disk with
    | some d => { s with tokens := (max s.now s.tokensFrom, d) :: s.tokens }
    | none => s
  | i => Birth.step s i

/-- Its first token is stamped ahead, and opens the next disk that is made in the same millisecond. -/
theorem N_a_hurried_create_lets_its_token_open_the_next_disk :
    let inputs : List Birth.Input := [.create, .mint, .purge, .create, .open_ (1, 0)]
    (inputs.foldl hurried {}).opened = [(1, 0)] ∧ (inputs.foldl hurried {}).disk = some 1 ∧
      (Birth.run {} inputs).opened = [] := by
  decide

/-! ### Deletes that arrive late, one rule left out -/

/-- A deleted workspace is restored, takes an upload, and the server gets the delete once more. -/
def lateDelete : List Fence.Input :=
  [.delete, .deliver ⟨1, .delete⟩, .restore, .deliver ⟨2, .undelete 0⟩, .publish, .tick 5, .mint,
    .upload 7 5]

/-- Without the fence the late delete takes the live workspace away, and a late purge its files. -/
theorem V_without_a_fence_a_late_delete_lands :
    let late := lateDelete ++ [.deliver ⟨1, .delete⟩]
    ((Fence.run { noFence := true } {} late).row = .live ∧
        ((Fence.run { noFence := true } {} late).disk.map (·.trashed)) = some true) ∧
      (Fence.run { noFence := true } {} (late ++ [.expire])).disk = none ∧
      Fence.run Fence.Real {} late = Fence.run Fence.Real {} lateDelete ∧
      (Fence.run Fence.Real {} lateDelete).confirmed = [7] := by
  decide

/-- The fence checked in one step and the trash written in the next: what happens between is lost. -/
theorem V_check_then_act_lets_a_restore_in_between :
    let b : Fence.Broken := { checkThenAct := true }
    let inputs : List Fence.Input := [.delete, .check ⟨1, .delete⟩, .restore,
      .deliver ⟨2, .undelete 0⟩, .publish, .tick 5, .mint, .upload 7 5, .act ⟨1, .delete⟩]
    ((Fence.run b {} inputs).row = .live ∧
        ((Fence.run b {} inputs).disk.map (·.trashed)) = some true) ∧
      ((Fence.run Fence.Real {} inputs).disk.map (·.trashed)) = some false := by
  decide

/-- Live before the server has the restore: the delete still on its way takes an upload with it. -/
theorem V_live_too_early_loses_an_upload :
    let b : Fence.Broken := { liveEarly := true }
    let inputs : List Fence.Input :=
      [.delete, .restore, .tick 5, .mint, .upload 7 5, .deliver ⟨1, .delete⟩]
    ((Fence.run b {} inputs).row = .live ∧ (Fence.run b {} inputs).confirmed = [7] ∧
        ((Fence.run b {} inputs).disk.map (·.trashed)) = some true) ∧
      (Fence.run Fence.Real {} inputs).confirmed = [] := by
  decide

/-- In whole seconds a token of the second of the delete still opens the restored workspace. -/
theorem V_in_whole_seconds_a_revoked_token_opens :
    let inputs : List Fence.Input := [.mint, .tick 5, .delete, .deliver ⟨1, .delete⟩, .restore,
      .deliver ⟨2, .undelete 5⟩, .publish]
    ((Fence.run { seconds := true } {} inputs).row = .live ∧
        Fence.opens { seconds := true } (Fence.run { seconds := true } {} inputs) 0 = true) ∧
      Fence.opens Fence.Real (Fence.run Fence.Real {} inputs) 0 = false := by
  decide

/-- The server stopped in the middle of its own purge and forgot: the restore brings back what is left. -/
theorem V_a_forgotten_purge_brings_back_half :
    let inputs : List Fence.Input := [.mint, .upload 7 0, .delete, .deliver ⟨1, .delete⟩, .expireHalf,
      .restore, .deliver ⟨2, .undelete 0⟩, .publish]
    ((Fence.run { noMark := true } {} inputs).row = .live ∧
        ((Fence.run { noMark := true } {} inputs).disk.map (·.files)) = some []) ∧
      (Fence.run Fence.Real {} inputs).row = .restoring := by
  decide

/-! ### A switch of the rule for durable commits, as it was -/

/-- The store did not take everything in time, so the switch failed; asked again it was answered at once:
a commit answered before is not in the store. -/
theorem W_was_a_retried_switch_answered_at_once :
    let b : Switch.Broken := { retryAtOnce := true }
    let inputs : List Switch.Input :=
      [.commit, .reads 1, .sync, .ack 1 false, .toStore, .toStore, .lose]
    ((Switch.run b {} inputs).answered = true ∧ (Switch.run b {} inputs).acked = [1] ∧
        (Switch.run b {} inputs).history = 0) ∧
      (Switch.run Switch.Real {} inputs).answered = false := by
  decide

/-- An upload that began under the old rule asked for the owner before its put: another server took the
disk over in between, and the switch was answered with a commit that nobody will ever read. -/
theorem W_was_an_upload_across_a_switch_not_checked :
    let b : Switch.Broken := { asksFirst := true }
    let inputs : List Switch.Input :=
      [.commit, .reads 1, .sync, .ack 1 false, .ask, .takeOver, .toStore, .put, .ask, .answer]
    ((Switch.run b {} inputs).answered = true ∧ (Switch.run b {} inputs).acked = [1] ∧
        (Switch.run b {} inputs).history = 0) ∧
      (Switch.run Switch.Real {} inputs).answered = false := by
  decide

/-! ### A full disk, as it was -/

/-- A refused change stays at the head of the queue. -/
def stuck (limit : Nat) (s : Full.State) : Full.State :=
  let next := Full.step limit s
  if next.named = s.named then next else s

/-- One file too large, a small one, and a delete that would make room: nothing after the first is
ever saved and nothing is told. As it is now the delete and the small file are saved, and the file
the large one was to replace stays. -/
theorem O_a_refused_change_at_the_head_stops_all :
    let s : Full.State :=
      { used := 15, files := [1, 2, 3, 4], names := [(1, 1), (4, 4)]
        queue := [.data 1 9, .rename 1 1 4 4 0, .data 2 1, .free 15, .data 3 9] }
    let was := (List.range 9).foldl (fun s _ => stuck 20 s) s
    (was = s) ∧ (Full.run 20 9 s).queue = [] ∧ (Full.run 20 9 s).named = [1, 1] ∧
      (Full.run 20 9 s).saved = [.data 3 9, .free 15, .data 2 1] ∧
      Full.leads (Full.run 20 9 s).names 4 = 4 := by
  decide

/-- Refusing only the bytes that do not fit, and taking whatever comes after them. -/
def careless (limit : Nat) (s : Full.State) : Full.State :=
  match s.queue with
  | [] => s
  | op :: rest =>
    match op with
    | .data .. => Full.step limit s
    | _ => { Full.apply s op with queue := rest, saved := op :: s.saved }

theorem O_a_rename_without_its_data_harms :
    let s : Full.State :=
      { used := 15, files := [1, 4], names := [(1, 1), (4, 4)]
        queue := [.data 1 9, .rename 1 1 4 4 0] }
    (careless 20 (careless 20 s)).harmed = true ∧ (Full.run 20 2 s).harmed = false := by
  decide

/-- Going by the name alone, as it was: a rename over a file is refused, and what the program did to
its new file after that is done to the old one. -/
def byName (limit : Nat) (s : Full.State) : Full.State :=
  match s.queue with
  | .unlink name _ heir :: rest =>
    let made := Full.Op.unlink name (Full.leads s.names name) heir
    { Full.apply s made with queue := rest, saved := made :: s.saved }
  | _ => Full.step limit s

theorem O_a_change_after_a_refused_one_hits_another_file :
    let s : Full.State :=
      { used := 15, files := [1, 4], names := [(1, 1), (4, 4)]
        queue := [.data 1 9, .rename 1 1 4 4 0, .link 5 1, .unlink 4 1 1] }
    let was := (List.range 4).foldl (fun s _ => byName 20 s) s
    Full.leads was.names 4 = 0 ∧ Full.leads (Full.run 20 4 s).names 4 = 4 ∧
      (Full.run 20 4 s).named = [1, 1, 1] := by
  decide

/-- Asking for no heir, as it was: the queue of `git`, which links a file to its place and removes the
name it had, and that of a save that moves the old version aside and removes it at the end. -/
def heirless : Full.Op → Full.Op
  | .unlink name was _ => .unlink name was 0
  | op => op

theorem O_without_an_heir_the_only_copy_goes :
    let git : Full.State :=
      { used := 15, files := [1], names := [(1, 1), (2, 7)]
        queue := [.link 2 1, .unlink 1 1 1] }
    let save : Full.State :=
      { used := 15, files := [1], names := [(1, 1)]
        queue := [.rename 1 1 3 0 0, .create 1 2, .data 2 9, .unlink 3 1 2] }
    let was := fun s : Full.State => Full.run 20 4 { s with queue := s.queue.map heirless }
    Full.leads (was git).names 1 = 0 ∧ Full.leads (Full.run 20 4 git).names 1 = 1 ∧
      Full.leads (was save).names 3 = 0 ∧ (was save).short = [2] ∧
      Full.leads (Full.run 20 4 save).names 3 = 1 := by
  decide

/-! ### A refusal taken for a server that is away -/

/-- As it was for a disk in the trash: every no but the final one says nothing. -/
def deaf (grace : Nat) (s : Refused.State) : Refused.Input → Refused.State
  | .no => s
  | i => Refused.step grace s i

/-- As it was before a no had to be said again: time alone makes the first one stand. -/
def impatient (grace : Nat) (s : Refused.State) : Bool :=
  s.since.any (fun since => decide (since + grace ≤ s.now))

theorem P_one_no_and_silence_ends_nothing :
    let inputs : List Refused.Input := [.write, .no, .tick, .tick, .tick]
    impatient 2 (Refused.run 2 {} inputs) = true ∧
      Refused.stands 2 (Refused.run 2 {} inputs) = false ∧
      Refused.stands 2 (Refused.run 2 {} (inputs ++ [.no])) = true ∧
      Refused.stands 2 (Refused.run 2 {} (inputs ++ [.silence, .no])) = false := by
  decide

theorem P_a_no_taken_for_silence_hangs :
    let inputs : List Refused.Input := [.write, .no, .tick, .tick, .no, .tick, .no]
    Refused.stands 2 (inputs.foldl (deaf 2) {}) = false ∧
      Refused.stands 2 (Refused.run 2 {} inputs) = true ∧
      (Refused.run 2 {} inputs).held = true := by
  decide

/-! ### A folder hidden in the wrong order -/

/-- Storing the rule before the folder is out of the tree, and taking it out whatever the bucket
lacks. -/
def eager (s : Hide.State) : Hide.Input → Hide.State
  | .store => { s with stored := true }
  | .hide => { s with shown := false, tree := [] }
  | i => Hide.step s i

theorem R_a_rule_stored_first_shows_what_it_hides :
    ([Hide.Input.store].foldl eager {}).stored = true ∧
      ([Hide.Input.store].foldl eager {}).shown = true ∧
      ([Hide.Input.write 7, .send, .hide].foldl eager {}) = { shown := false } ∧
      (Hide.run {} [.write 7, .send, .hide, .store]).tree = [7] ∧
      (Hide.run {} [.write 7, .send, .hide, .store]).stored = false ∧
      Hide.run {} [.write 7, .send, .upload, .write 8, .hide, .store, .send] =
        { stored := true, shown := false, bucket := [7], named := [8] } := by
  decide

/-! ### Inode numbers given out again -/

/-- Without the mark the number of a lost file goes to the next one, and the change that a mount still
has for the first hits it. -/
theorem S_a_lost_number_is_given_out_again :
    let inputs : List Numbers.Input := [.commit 1, .restart 0, .commit 1]
    (inputs.foldl (Numbers.reusing 9) (Numbers.fresh 9)).given = [2, 2] ∧
      (Numbers.run 9 (Numbers.fresh 9) inputs).given = [12, 2] := by
  decide

/-- Where the run that goes on now began says nothing to a mount that missed the one before: it knew
three records, of which two were lost, and the disk stands past them again. -/
theorem S_the_latest_run_alone_hides_a_loss :
    let s := Numbers.run 9 (Numbers.fresh 9) [.commit 1, .commit 1, .commit 1]
    let now := Numbers.run 9 s [.restart 1, .commit 1, .commit 1, .commit 1, .restart 4]
    now.began = 4 ∧ now.records.take 3 ≠ s.records.take 3 ∧
      Numbers.opened now s.run = some 1 := by
  decide

/-! ### Rules that not every writer knows -/

/-- A change after which writers work ahead again at once. -/
def hasty (s : Rules.State) : Rules.Input → Rules.State
  | .change => { Rules.step s .change with said := none }
  | .grant m => { s with ahead := m :: s.ahead }
  | i => Rules.step s i

theorem Q_a_writer_works_ahead_by_old_rules :
    let inputs : List Rules.Input := [.join 1, .join 2, .change, .told 1, .says 1, .grant 2]
    (inputs.foldl hasty {}).ahead = [2] ∧ (inputs.foldl hasty {}).knows = [1] ∧
      (Rules.run {} inputs).ahead = [] ∧
      (Rules.run {} (inputs ++ [.told 2, .says 2, .grant 2])).ahead = [2] := by
  decide

/-- A purge that checks the seq alone takes away a disk made again under the same id. -/
theorem without_the_identity_a_purge_takes_a_new_disk :
    (Purge.run { noIdentity := true } {} Purge.story).lost.any (·.2.identity == 1) = true ∧
    (Purge.run Purge.Real {} Purge.story).lost.any (·.2.identity == 1) = false :=
  Purge.story_needs_the_identity

/-- A purge that does not ask for the trash takes a disk that a user can still get back. -/
theorem without_a_look_at_the_trash_a_restore_finds_no_disk :
    let late : List Purge.Input := [.make, .write, .trash, .check ⟨0, 1⟩, .record, .finish, .restore]
    (Purge.run { trashToo := true } {} late).disk = none ∧ (Purge.run Purge.Real {} late).lost = [] :=
  Purge.the_trash_must_be_asked_for

/-- One that asks only as it starts takes a disk that another server put there meanwhile. -/
theorem with_one_look_at_the_trash_a_restore_finds_no_disk :
    let between : List Purge.Input := [.make, .write, .check ⟨0, 1⟩, .trash, .record, .finish, .restore]
    (Purge.run { oneLook := true } {} between).disk = none ∧ (Purge.run Purge.Real {} between).lost = [] :=
  Purge.the_trash_must_be_asked_for_twice

/-- The fence goes with the disk: a late delete that is not asked when the disk was made trashes a new one. -/
theorem without_the_birth_a_late_delete_takes_a_new_disk :
    let since : List Purge.Input :=
      [.make, .tick, .late 1, .restore, .check ⟨0, 0⟩, .record, .finish, .make, .write, .late 1]
    (Purge.run { noBirth := true } {} since).disk.map (·.trashed) = some true ∧
    (Purge.run Purge.Real {} since).disk.map (·.trashed) = some false :=
  Purge.a_late_delete_must_ask_when_the_disk_was_made

end FileSystem.Controls
