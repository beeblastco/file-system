/-!
A purge that names the disk its caller saw (`begin_purge` and `purge` in `src/server/admin.rs`,
`begin_delete` and `commit_with` in `src/server/disk.rs`): its identity and the seq it stood at. The steps
of a purge are apart here, with writes, crashes and other purges between them. A disk made again under the
same id has another identity, and its seqs start at 0 again. Deletes to the trash and restores come between
them too, from another server as well: a disk in the trash may come back, so no purge here takes it.

The purges here all have terms. One without takes whatever is there, which `Fence.lean` is about.

A delete may name the time its caller looked instead (`made_before`, `is_older` in `src/server/admin.rs`).
That is the server's own time, which its list of disks answers (`now`), so there is one clock here. The
fence of a disk goes with it, so a delete that arrives after a purge meets the next disk with no fence that
would refuse it. The time does: that disk was made since.
-/

namespace FileSystem.Purge

/-- A disk as a caller saw it. -/
structure Seen where
  identity : Nat
  seq : Nat
  deriving DecidableEq, Repr

/-- A write that was answered: into which disk, and the seq of its commit. -/
structure Write where
  identity : Nat
  seq : Nat
  deriving DecidableEq, Repr

structure Disk where
  identity : Nat
  /-- When it was made. -/
  made : Nat := 0
  seq : Nat := 0
  /-- What the disk holds. -/
  writes : List Write := []
  /-- The purge that passed the check, in the server's memory. No commit is taken meanwhile. -/
  begun : Option Seen := none
  /-- The store says that it is in the trash. -/
  trashed : Bool := false
  /-- The store says that a purge began: from here on it only ends. -/
  purging : Bool := false
  deriving DecidableEq, Repr

structure State where
  now : Nat := 0
  /-- The identity the next disk gets. -/
  next : Nat := 0
  disk : Option Disk := none
  answered : List Write := []
  /-- What a purge took away, with its terms. -/
  lost : List (Seen × Write) := []
  deriving DecidableEq, Repr

/-- The rule left out, for the controls. -/
structure Broken where
  /-- Only the identity is checked. -/
  noSeq : Bool := false
  /-- Only the seq is checked. -/
  noIdentity : Bool := false
  /-- A write is taken after the check. -/
  lateWrites : Bool := false
  /-- A disk in the trash is purged like any other. -/
  trashToo : Bool := false
  /-- The store is not asked for the trash again as it is told that the purge began. -/
  oneLook : Bool := false
  /-- A delete that names a time reaches a disk made since. -/
  noBirth : Bool := false
  deriving Repr

inductive Input where
  /-- A millisecond goes by. -/
  | tick
  | make
  | write
  /-- A commit that is no write: numbers for a mount, a note on an upload. -/
  | note
  /-- A user deletes the workspace: the disk goes to the trash. -/
  | trash
  /-- A delete whose caller looked at `look` arrives. -/
  | late (look : Nat)
  /-- The user takes it back. -/
  | restore
  | check (seen : Seen)
  /-- The store is told that the purge that passed the check began. -/
  | record
  /-- The purge stops before that, and writers are let in again. -/
  | cancel
  /-- The server ends and starts. -/
  | crash
  /-- The purge ends, by itself or by one that was sent again. -/
  | finish
  deriving Repr

/-- Whether the disk is still as `seen`. -/
def fits (b : Broken) (d : Disk) (seen : Seen) : Bool :=
  (b.noSeq || decide (seen.seq = d.seq)) && (b.noIdentity || decide (seen.identity = d.identity))

/-- Whether a delete or purge whose caller looked at `look` is about this disk. One made in that very
millisecond may have come after the look. -/
def older (b : Broken) (d : Disk) (look : Nat) : Bool := b.noBirth || decide (d.made < look)

/-- What the check of a purge answers. -/
inductive Answer where
  | goes
  | trashed
  | changed
  deriving DecidableEq, Repr

def asks (b : Broken) (d : Disk) (seen : Seen) : Answer :=
  if d.trashed && !b.trashToo then .trashed else if fits b d seen then .goes else .changed

theorem goes_fits (b : Broken) (d : Disk) (seen : Seen) (h : asks b d seen = .goes) :
    fits b d seen = true := by
  unfold asks at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

def step (b : Broken) (s : State) (i : Input) : State :=
  match s.disk, i with
  | _, .tick => { s with now := s.now + 1 }
  | none, .make => { s with next := s.next + 1, disk := some { identity := s.next, made := s.now } }
  | some d, .write =>
    if d.purging ∨ (d.begun ≠ none ∧ b.lateWrites = false) ∨ d.trashed then s
    else
      let w : Write := { identity := d.identity, seq := d.seq + 1 }
      { s with disk := some { d with seq := d.seq + 1, writes := w :: d.writes },
               answered := w :: s.answered }
  | some d, .note =>
    if d.purging ∨ d.begun ≠ none then s else { s with disk := some { d with seq := d.seq + 1 } }
  | some d, .trash => if d.purging then s else { s with disk := some { d with trashed := true } }
  | some d, .late look =>
    if d.purging ∨ older b d look = false then s else { s with disk := some { d with trashed := true } }
  | some d, .restore => if d.purging then s else { s with disk := some { d with trashed := false } }
  | some d, .check seen =>
    if d.purging = false ∧ d.begun = none ∧ asks b d seen = .goes
    then { s with disk := some { d with begun := some seen } } else s
  | some d, .record =>
    match d.begun with
    | some seen =>
      if d.purging ∨ (d.trashed ∧ b.trashToo = false ∧ b.oneLook = false) then s
      else { s with disk := some { d with purging := true },
                    lost := d.writes.map (seen, ·) ++ s.lost }
    | none => s
  | some d, .cancel => if d.purging then s else { s with disk := some { d with begun := none } }
  | some d, .crash => { s with disk := some { d with begun := none } }
  | some d, .finish => if d.purging then { s with disk := none } else s
  | _, _ => s

def run (b : Broken) (s : State) (inputs : List Input) : State := inputs.foldl (step b) s

/-- The rules as they are. -/
abbrev Real : Broken := {}

/-- What every state keeps. -/
structure Inv (s : State) : Prop where
  holds : ∀ d, s.disk = some d → ∀ w ∈ d.writes, w.identity = d.identity ∧ w.seq ≤ d.seq
  begun : ∀ d, s.disk = some d → ∀ seen, d.begun = some seen →
    seen.identity = d.identity ∧ seen.seq = d.seq
  lost : ∀ l ∈ s.lost, l.2.identity = l.1.identity ∧ l.2.seq ≤ l.1.seq
  kept : ∀ w ∈ s.answered, (∃ seen, (seen, w) ∈ s.lost) ∨ ∃ d, s.disk = some d ∧ w ∈ d.writes
  gone : ∀ d, s.disk = some d → d.purging = true → ∀ w ∈ d.writes, ∃ seen, (seen, w) ∈ s.lost

theorem step_inv (s : State) (i : Input) (inv : Inv s) : Inv (step Real s i) := by
  have same := inv
  obtain ⟨holds, begun, lost, kept, gone⟩ := inv
  -- A step that leaves the writes and the seq of the disk as they are.
  have still : ∀ d d', s.disk = some d → d'.identity = d.identity → d'.seq = d.seq →
      d'.writes = d.writes → d'.purging = d.purging →
      (∀ seen, d'.begun = some seen → seen.identity = d.identity ∧ seen.seq = d.seq) →
      Inv { s with disk := some d' } := by
    intro d d' hd identity seq writes purging fresh
    refine ⟨?_, ?_, lost, ?_, ?_⟩
    · intro e he w hw; cases he; rw [writes] at hw; rw [identity, seq]; exact holds d hd w hw
    · intro e he seen hs; cases he; rw [identity, seq]; exact fresh seen hs
    · intro w hw
      rcases kept w hw with h | ⟨e, he, hw⟩
      · exact .inl h
      · rw [hd] at he; cases he; exact .inr ⟨d', rfl, by rw [writes]; exact hw⟩
    · intro e he hp w hw; cases he; rw [writes] at hw; rw [purging] at hp; exact gone d hd hp w hw
  cases hd : s.disk with
  | none =>
    cases i <;> simp only [step, hd] <;> try first | exact same | exact ⟨hd ▸ holds, hd ▸ begun, lost, hd ▸ kept, hd ▸ gone⟩
    refine ⟨?_, ?_, lost, ?_, ?_⟩
    · intro d hd' w hw; cases hd'; cases hw
    · intro d hd' seen hs; cases hd'; cases hs
    · intro w hw
      rcases kept w hw with h | ⟨d, hd', _⟩
      · exact .inl h
      · rw [hd] at hd'; cases hd'
    · intro d hd' _ w hw; cases hd'; cases hw
  | some d =>
    cases i with
    | tick => simp only [step]; exact ⟨holds, begun, lost, kept, gone⟩
    | make => simp only [step, hd]; exact same
    | write =>
      simp only [step, hd]
      split
      · exact same
      · rename_i free
        simp only [not_or, Bool.not_eq_true, and_true, ne_eq, Decidable.not_not] at free
        refine ⟨?_, ?_, lost, ?_, ?_⟩
        · intro e he w hw
          cases he
          simp only [List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact ⟨rfl, Nat.le_refl _⟩
          · have := holds d hd w hw; exact ⟨this.1, Nat.le_succ_of_le this.2⟩
        · intro e he seen hs; cases he; simp [free.2] at hs
        · intro w hw
          simp only [List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact .inr ⟨_, rfl, List.mem_cons_self ..⟩
          · rcases kept w hw with h | ⟨e, he, hw⟩
            · exact .inl h
            · rw [hd] at he; cases he; exact .inr ⟨_, rfl, List.mem_cons_of_mem _ hw⟩
        · intro e he hp; cases he; simp [free.1] at hp
    | note =>
      simp only [step, hd]
      split
      · exact same
      · rename_i free
        simp only [not_or, Bool.not_eq_true, ne_eq, Decidable.not_not] at free
        refine ⟨?_, ?_, lost, ?_, ?_⟩
        · intro e he w hw; cases he
          have := holds d hd w hw; exact ⟨this.1, Nat.le_succ_of_le this.2⟩
        · intro e he seen hs; cases he; simp [free.2] at hs
        · intro w hw
          rcases kept w hw with h | ⟨e, he, hw⟩
          · exact .inl h
          · rw [hd] at he; cases he; exact .inr ⟨_, rfl, hw⟩
        · intro e he hp; cases he; simp [free.1] at hp
    | trash =>
      simp only [step, hd]
      split
      · exact same
      · exact still d { d with trashed := true } hd rfl rfl rfl rfl (begun d hd)
    | late look =>
      simp only [step, hd]
      split
      · exact same
      · exact still d { d with trashed := true } hd rfl rfl rfl rfl (begun d hd)
    | restore =>
      simp only [step, hd]
      split
      · exact same
      · exact still d { d with trashed := false } hd rfl rfl rfl rfl (begun d hd)
    | check seen =>
      simp only [step, hd]
      split
      · rename_i ok
        refine still d { d with begun := some seen } hd rfl rfl rfl rfl ?_
        intro other h
        simp only [Option.some.injEq] at h
        have := goes_fits _ _ _ ok.2.2
        simp only [fits, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
        subst h; exact ⟨this.2, this.1⟩
      · exact same
    | record =>
      simp only [step, hd]
      split
      · rename_i seen hs
        split
        · exact same
        · have fit := begun d hd seen hs
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro e he; cases he; exact holds d hd
          · intro e he; cases he; exact begun d hd
          · intro l hl
            simp only [List.mem_append, List.mem_map] at hl
            rcases hl with ⟨w, hw, rfl⟩ | hl
            · have := holds d hd w hw
              exact ⟨this.1.trans fit.1.symm, fit.2 ▸ this.2⟩
            · exact lost l hl
          · intro w hw
            rcases kept w hw with ⟨other, h⟩ | ⟨e, he, hw⟩
            · exact .inl ⟨other, List.mem_append_right _ h⟩
            · rw [hd] at he; cases he; exact .inr ⟨_, rfl, hw⟩
          · intro e he _ w hw
            cases he
            exact ⟨seen, List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)⟩
      · exact same
    | cancel =>
      simp only [step, hd]
      split
      · exact same
      · exact still d { d with begun := none } hd rfl rfl rfl rfl (by simp)
    | crash =>
      simp only [step, hd]
      exact still d { d with begun := none } hd rfl rfl rfl rfl (by simp)
    | finish =>
      simp only [step, hd]
      split
      · rename_i hp
        refine ⟨by simp, by simp, lost, ?_, by simp⟩
        intro w hw
        rcases kept w hw with h | ⟨e, he, hw⟩
        · exact .inl h
        · rw [hd] at he; cases he; exact .inl (gone d hd hp w hw)
      · exact same

theorem run_inv (inputs : List Input) (s : State) (inv : Inv s) : Inv (run Real s inputs) := by
  induction inputs generalizing s with
  | nil => exact inv
  | cons i rest ih => exact ih _ (step_inv s i inv)

theorem start_inv : Inv {} := ⟨by simp, by simp, by simp, by simp, by simp⟩

/-- Whatever comes between the steps of a purge, and however late it arrives: what it takes away was in the
very disk its caller saw, and no newer than what it saw there. -/
theorem takes_only_what_was_seen (inputs : List Input) :
    ∀ l ∈ (run Real {} inputs).lost, l.2.identity = l.1.identity ∧ l.2.seq ≤ l.1.seq :=
  (run_inv inputs {} start_inv).lost

/-- A write that was answered is in the disk that is there, or a purge took it whose caller had seen it. -/
theorem answered_is_kept (inputs : List Input) :
    let s := run Real {} inputs
    ∀ w ∈ s.answered, (∃ d, s.disk = some d ∧ w ∈ d.writes) ∨
      ∃ seen, (seen, w) ∈ s.lost ∧ seen.identity = w.identity ∧ w.seq ≤ seen.seq := by
  intro s w hw
  have inv := run_inv inputs {} start_inv
  rcases inv.kept w hw with ⟨seen, h⟩ | h
  · exact .inr ⟨seen, h, (inv.lost _ h).1.symm, (inv.lost _ h).2⟩
  · exact .inl h

/-- In the trash with these writes, and no purge began. -/
def Waits (identity : Nat) (writes : List Write) (s : State) : Prop :=
  ∃ d, s.disk = some d ∧ d.identity = identity ∧ d.writes = writes ∧ d.trashed = true ∧ d.purging = false

theorem step_waits (identity : Nat) (writes : List Write) (s : State) (i : Input)
    (h : Waits identity writes s) (back : i ≠ .restore) : Waits identity writes (step Real s i) := by
  have same := h
  obtain ⟨d, hd, identity', writes', trashed, purging⟩ := h
  cases i with
  | restore => exact absurd rfl back
  | tick => simp only [step]; exact same
  | late look =>
    simp only [step, hd]
    split
    · exact same
    · exact ⟨_, rfl, identity', writes', rfl, purging⟩
  | make => simp only [step, hd]; exact same
  | write => simp only [step, hd, trashed]; simpa using same
  | note =>
    simp only [step, hd]
    split
    · exact same
    · exact ⟨_, rfl, identity', writes', trashed, purging⟩
  | trash => simp only [step, hd, purging]; exact ⟨_, rfl, identity', writes', rfl, rfl⟩
  | check seen => simp only [step, hd, asks, trashed]; simpa using same
  | record =>
    simp only [step, hd]
    split
    · simp only [trashed, purging]; simpa using same
    · exact same
  | cancel => simp only [step, hd, purging]; exact ⟨_, rfl, identity', writes', trashed, rfl⟩
  | crash => simp only [step, hd]; exact ⟨_, rfl, identity', writes', trashed, purging⟩
  | finish => simp only [step, hd, purging]; simpa using same

theorem run_waits (identity : Nat) (writes : List Write) (inputs : List Input) (s : State)
    (h : Waits identity writes s) (back : .restore ∉ inputs) :
    Waits identity writes (run Real s inputs) := by
  induction inputs generalizing s with
  | nil => exact h
  | cons i rest ih =>
    simp only [List.mem_cons, not_or] at back
    exact ih _ (step_waits identity writes s i h (Ne.symm back.1)) back.2

/-- A workspace has several disks, and what arrives for one of them says which. -/
def runAll (disks : Nat → State) (inputs : List (Nat × Input)) : Nat → State := fun n =>
  run Real (disks n) (inputs.filterMap fun (m, i) => if m = n then some i else none)

/-- A user deletes a workspace while others close it: a purge may have looked at each of its disks before or
after. Whatever arrives until the restore, every disk that went to the trash comes back with its files. -/
theorem a_restore_gets_every_disk_back (disks : Nat → State) (inputs : List (Nat × Input))
    (deleted : ∀ n, ∃ identity writes, Waits identity writes (disks n))
    (back : ∀ n, (n, .restore) ∉ inputs) (n : Nat) :
    ∃ before after, (disks n).disk = some before ∧
      (step Real (runAll disks inputs n) .restore).disk = some after ∧
      after.identity = before.identity ∧ after.writes = before.writes ∧
      after.trashed = false ∧ after.purging = false := by
  obtain ⟨identity, writes, waits⟩ := deleted n
  have ⟨before, hb, ib, wb, _, _⟩ := waits
  have none : .restore ∉ inputs.filterMap fun (m, i) => if m = n then some i else none := by
    intro h
    obtain ⟨⟨m, i⟩, hm, hi⟩ := List.mem_filterMap.mp h
    by_cases e : m = n
    · simp only [e, ite_true, Option.some.injEq] at hi
      subst e; subst hi; exact back m hm
    · simp [e] at hi
  obtain ⟨d, hd, id, wd, _, pd⟩ := run_waits identity writes _ _ waits none
  refine ⟨before, { d with trashed := false }, hb, ?_, id.trans ib.symm, wd.trans wb.symm, rfl, pd⟩
  simp only [runAll, step, hd, pd]; rfl

/-- The disk is one of those that were there before `next`, or was made at `look` or later. -/
def Since (next look : Nat) (s : State) : Prop :=
  look ≤ s.now ∧ next ≤ s.next ∧ ∀ d, s.disk = some d → d.identity < next ∨ look ≤ d.made

theorem step_since (next look : Nat) (s : State) (i : Input) (h : Since next look s) :
    Since next look (step Real s i) := by
  obtain ⟨hn, hx, hd⟩ := h
  have still : ∀ d d' : Disk, s.disk = some d → d'.identity = d.identity → d'.made = d.made →
      ∀ e : Disk, some d' = some e → e.identity < next ∨ look ≤ e.made := by
    intro d d' h identity made e he
    cases he; rw [identity, made]; exact hd d h
  cases hs : s.disk with
  | none =>
    cases i <;> simp only [step, hs]
    case tick => exact ⟨Nat.le_succ_of_le hn, hx, hs ▸ hd⟩
    case make => exact ⟨hn, Nat.le_succ_of_le hx, by intro e h; cases h; exact .inr hn⟩
    all_goals exact ⟨hn, hx, hd⟩
  | some d =>
    cases i <;> simp only [step, hs] <;> (try split) <;> (try split)
    case tick => exact ⟨Nat.le_succ_of_le hn, hx, hs ▸ hd⟩
    all_goals first
      | exact ⟨hn, hx, hd⟩
      | exact ⟨hn, hx, still d _ hs rfl rfl⟩
      | exact ⟨hn, hx, nofun⟩

theorem run_since (next look : Nat) (inputs : List Input) (s : State) (h : Since next look s) :
    Since next look (run Real s inputs) := by
  induction inputs generalizing s with
  | nil => exact h
  | cons i rest ih => exact ih _ (step_since next look s i h)

/-- Someone looked, whatever happened then, and now their delete arrives. It changes nothing when the disk of
the id is one that was not there at the look: `s.next` is the identity of the first of those. A purge with
the same term is refused by the same check. -/
theorem a_late_delete_leaves_a_new_disk_alone (s : State) (inputs : List Input) (d : Disk)
    (there : (run Real s inputs).disk = some d) (new : s.next ≤ d.identity)
    (old : ∀ e, s.disk = some e → e.identity < s.next) :
    older Real d s.now = false ∧ step Real (run Real s inputs) (.late s.now) = run Real s inputs := by
  have since : Since s.next s.now s :=
    ⟨Nat.le_refl _, Nat.le_refl _, fun e he => .inl (old e he)⟩
  have made : s.now ≤ d.made := by
    rcases (run_since _ _ inputs s since).2.2 d there with h | h
    · omega
    · exact h
  have no : older Real d s.now = false := by simp [older, Nat.not_lt.mpr made]
  exact ⟨no, by simp [step, there, no]⟩

/-- Two closes of one workspace: the first saw the disk, the second purged it, a new one came to the same
seq. The first purge takes the new disk's write when only the seq is checked. -/
def story : List Input :=
  [.make, .write, .check ⟨0, 1⟩, .record, .finish, .make, .write, .check ⟨0, 1⟩, .record]

theorem story_needs_the_identity :
    (run { noIdentity := true } {} story).lost.any (·.2.identity == 1) = true ∧
    (run Real {} story).lost.any (·.2.identity == 1) = false := by decide

theorem reopened_needs_the_seq :
    let late : List Input := [.make, .write, .write, .check ⟨0, 1⟩, .record]
    (run { noSeq := true } {} late).lost.any (·.2.seq == 2) = true ∧ (run Real {} late).lost = [] := by
  decide

theorem check_must_shut_the_door :
    let between : List Input := [.make, .write, .check ⟨0, 1⟩, .write, .record]
    (run { lateWrites := true } {} between).lost.any (·.2.seq == 2) = true ∧
    (run Real {} between).lost.any (·.2.seq == 2) = false := by decide

/-- The close looked, the user deleted the workspace, and the purge arrives. -/
theorem the_trash_must_be_asked_for :
    let late : List Input := [.make, .write, .trash, .check ⟨0, 1⟩, .record, .finish, .restore]
    (run { trashToo := true } {} late).disk = none ∧ (run Real {} late).lost = [] := by decide

/-- A delete is under way, the workspace is restored, purged and made again, and the delete arrives. -/
theorem a_late_delete_must_ask_when_the_disk_was_made :
    let since : List Input :=
      [.make, .tick, .late 1, .restore, .check ⟨0, 0⟩, .record, .finish, .make, .write, .late 1]
    (run { noBirth := true } {} since).disk.map (·.trashed) = some true ∧
    (run Real {} since).disk.map (·.trashed) = some false := by decide

/-- The delete comes from another server, between the check of the purge and its record. -/
theorem the_trash_must_be_asked_for_twice :
    let between : List Input := [.make, .write, .check ⟨0, 1⟩, .trash, .record, .finish, .restore]
    (run { oneLook := true } {} between).disk = none ∧ (run Real {} between).lost = [] := by decide

end FileSystem.Purge
