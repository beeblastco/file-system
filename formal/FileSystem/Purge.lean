/-!
A purge that names the disk its caller saw (`begin_purge` and `purge` in `src/server/admin.rs`,
`begin_delete` and `commit_with` in `src/server/disk.rs`): its identity and the seq it stood at. The steps
of a purge are apart here, with writes, crashes and other purges between them. A disk made again under the
same id has another identity, and its seqs start at 0 again.

The purges here all have terms. One without takes whatever is there, which `Fence.lean` is about.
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
  seq : Nat := 0
  /-- What the disk holds. -/
  writes : List Write := []
  /-- The purge that passed the check, in the server's memory. No commit is taken meanwhile. -/
  begun : Option Seen := none
  /-- The store says that a purge began: from here on it only ends. -/
  purging : Bool := false
  deriving DecidableEq, Repr

structure State where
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
  deriving Repr

inductive Input where
  | make
  | write
  /-- A commit that is no write: numbers for a mount, a note on an upload. -/
  | note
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

def step (b : Broken) (s : State) (i : Input) : State :=
  match s.disk, i with
  | none, .make => { s with next := s.next + 1, disk := some { identity := s.next } }
  | some d, .write =>
    if d.purging ∨ (d.begun ≠ none ∧ b.lateWrites = false) then s
    else
      let w : Write := { identity := d.identity, seq := d.seq + 1 }
      { s with disk := some { d with seq := d.seq + 1, writes := w :: d.writes },
               answered := w :: s.answered }
  | some d, .note =>
    if d.purging ∨ d.begun ≠ none then s else { s with disk := some { d with seq := d.seq + 1 } }
  | some d, .check seen =>
    if d.purging = false ∧ d.begun = none ∧ fits b d seen = true
    then { s with disk := some { d with begun := some seen } } else s
  | some d, .record =>
    match d.begun with
    | some seen =>
      if d.purging then s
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
    cases i <;> simp only [step, hd] <;> try exact same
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
    | check seen =>
      simp only [step, hd]
      split
      · rename_i ok
        refine still d { d with begun := some seen } hd rfl rfl rfl rfl ?_
        intro other h
        simp only [Option.some.injEq] at h
        have := ok.2.2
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

end FileSystem.Purge
