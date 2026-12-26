/-!
How a plain disk gets a rule that hides a folder it shows (`Plain::set_exclude` in
`src/server/plain.rs`, `Disk::exclude` in `src/server/disk.rs`, `LeaseTable::note_hidden` in
`src/server/lease.rs`). Mounts are asked for what they hold and hold back the rest, the entries go in
one commit once the bucket has them all, and only then the rule is stored. The server may be killed
between any two steps; what it committed and stored is there after it.

One folder, and lines written into it. That mounts are held only makes the rule come soon, so it is
not modelled: a line they send too late is named to them as lost.
-/

namespace FileSystem.Hide

structure State where
  /-- `plain.json` has the rule. -/
  stored : Bool := false
  /-- The tree has the folder. -/
  shown : Bool := true
  /-- Lines answered to programs that the mounts have not sent. -/
  pending : List Nat := []
  /-- Lines the server has and the bucket has not. -/
  tree : List Nat := []
  bucket : List Nat := []
  /-- Lines told as lost. -/
  named : List Nat := []
  deriving Repr, DecidableEq

inductive Input where
  | write (line : Nat)
  /-- The mounts send what they hold. -/
  | send
  /-- A round of the mirror. -/
  | upload
  /-- The commit that takes the folder out of the tree. -/
  | hide
  | store
  /-- Without the rule a listing brings back what the bucket has. -/
  | listing
  deriving Repr, DecidableEq

def step (s : State) : Input → State
  | .write line => { s with pending := line :: s.pending }
  | .send =>
    if s.shown then { s with tree := s.pending ++ s.tree, pending := [] }
    else { s with named := s.pending ++ s.named, pending := [] }
  | .upload => { s with bucket := s.tree ++ s.bucket, tree := [] }
  | .hide => if s.tree.isEmpty then { s with shown := false } else s
  | .store => if s.shown then s else { s with stored := true }
  | .listing => if s.stored then s else { s with shown := true }

def run (s : State) (inputs : List Input) : State := inputs.foldl step s

/-- A disk that has the rule shows nothing of the folder. -/
theorem step_hidden (s : State) (i : Input) (h : s.stored = true → s.shown = false) :
    (step s i).stored = true → (step s i).shown = false := by
  cases i <;> simp only [step] <;> (try split) <;> simp_all

theorem run_hidden (inputs : List Input) (s : State) (h : s.stored = true → s.shown = false) :
    (run s inputs).stored = true → (run s inputs).shown = false := by
  induction inputs generalizing s with
  | nil => exact h
  | cons i rest ih => exact ih _ (step_hidden s i h)

/-- Where a line that a program was told is written may be. -/
def Known (s : State) (line : Nat) : Prop :=
  line ∈ s.pending ∨ line ∈ s.tree ∨ line ∈ s.bucket ∨ line ∈ s.named

theorem step_known (s : State) (i : Input) (line : Nat) (h : Known s line) :
    Known (step s i) line := by
  unfold Known at h ⊢
  cases i <;> simp only [step] <;> (try split) <;> simp_all <;> grind

theorem step_written (s : State) (line : Nat) : Known (step s (.write line)) line := by
  simp [Known, step]

theorem run_known (inputs : List Input) (s : State) (line : Nat)
    (h : Known s line ∨ .write line ∈ inputs) : Known (run s inputs) line := by
  induction inputs generalizing s with
  | nil => simpa [run] using h
  | cons i rest ih =>
    refine ih _ ?_
    rcases h with h | h
    · exact .inl (step_known s i line h)
    · rcases List.mem_cons.mp h with h | h
      · subst h
        exact .inl (step_written s line)
      · exact .inr h

/-- What only the server has is never hidden. -/
def Safe (s : State) : Prop := s.shown = false → s.tree = []

theorem step_safe (s : State) (i : Input) (h : Safe s) : Safe (step s i) := by
  unfold Safe at h ⊢
  cases i <;> simp only [step] <;> (try split) <;> simp_all

theorem run_safe (inputs : List Input) (s : State) (h : Safe s) : Safe (run s inputs) := by
  induction inputs generalizing s with
  | nil => exact h
  | cons i rest ih => exact ih _ (step_safe s i h)

end FileSystem.Hide
