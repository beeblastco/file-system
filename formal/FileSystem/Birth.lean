/-!
A disk's identity (`Birth` in `src/server/disk.rs`, `admit` in `src/server/conn.rs`): ids are used
again, identities are not. A mount keeps the identity it started with and says it when it comes
back. A write carries, only here, the disk it was made for.
-/

namespace FileSystem.Birth

structure State where
  /-- The identity of the disk that has the id now, None while there is none. -/
  disk : Option Nat := none
  /-- Identities drawn so far. The code draws 128 random bits; here none comes twice. -/
  next : Nat := 0
  /-- What the disk took: for which disk each write was made. -/
  took : List Nat := []
  deriving Repr, DecidableEq

inductive Input where
  | create
  | purge
  /-- A mount that started on disk `identity` comes back and sends a write it held. -/
  | comeBack (identity : Nat)
  deriving Repr

def step (s : State) : Input → State
  | .create => match s.disk with
    | some _ => s
    | none => { disk := some s.next, next := s.next + 1, took := [] }
  | .purge => { s with disk := none, took := [] }
  | .comeBack identity =>
    if s.disk = some identity then { s with took := identity :: s.took } else s

def run (s : State) (inputs : List Input) : State := inputs.foldl step s

/-- The disk took only what was meant for it, and no identity is drawn again. -/
def Own (s : State) : Prop :=
  (∀ d, s.disk = some d → d < s.next) ∧ (∀ w ∈ s.took, s.disk = some w)

theorem step_own (s : State) (i : Input) (h : Own s) : Own (step s i) := by
  obtain ⟨old, own⟩ := h
  cases i with
  | create =>
    simp only [step]
    split
    · exact ⟨old, own⟩
    · exact ⟨fun d hd => by simp_all, by simp⟩
  | purge => exact ⟨by simp [step], by simp [step]⟩
  | comeBack identity =>
    simp only [step]
    split
    · rename_i same
      refine ⟨old, fun w hw => ?_⟩
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact same
      · exact own w hw
    · exact ⟨old, own⟩

theorem run_own (inputs : List Input) (s : State) (h : Own s) : Own (run s inputs) := by
  induction inputs generalizing s with
  | nil => exact h
  | cons i rest ih => exact ih _ (step_own s i h)

/-- `next` never goes back. -/
theorem step_next (s : State) (i : Input) : s.next ≤ (step s i).next := by
  cases i with
  | create => simp only [step]; split <;> simp
  | purge => simp [step]
  | comeBack identity => simp only [step]; split <;> simp

end FileSystem.Birth
