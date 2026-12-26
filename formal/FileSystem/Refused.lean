/-!
How long a program waits for the server (`No` and `Target::heard` in `src/client/link.rs`). The
mount asks again and again. A server that does not answer says nothing: the program waits on, and a
no from before does not count until it was said for its grace, from one answer to a later one, with
no silence between. A no that stands fails what waits, a yes or another answer starts over. What the
mount holds stays until the server says that this mount is never let in again.

Time is a count of ticks. One kind of no at a time: the code starts over when the kind changes.
-/

namespace FileSystem.Refused

structure State where
  now : Nat := 0
  /-- Since when the server says no, and nothing else. -/
  since : Option Nat := none
  /-- When it said so last. -/
  asked : Nat := 0
  /-- It said so for good: revoked, or purged. -/
  final : Bool := false
  held : Bool := false
  lost : Bool := false
  deriving Repr, DecidableEq

inductive Input where
  | tick
  /-- A try that met no server. -/
  | silence
  | no
  | noForGood
  | yes
  | write
  deriving Repr, DecidableEq

/-- What needs the server fails now instead of waiting. -/
def stands (grace : Nat) (s : State) : Bool :=
  s.final || s.since.any (fun since => decide (since + grace ≤ s.asked))

def step (grace : Nat) (s : State) : Input → State
  | .tick => { s with now := s.now + 1 }
  | .silence => if stands grace s then s else { s with since := none }
  | .no => { s with since := some (s.since.getD s.now), asked := s.now }
  | .noForGood =>
    { s with final := true, held := false, lost := s.lost || s.held }
  | .yes => { s with since := none, held := false }
  /- Refused once the no stands, so nothing is taken that may never be saved. -/
  | .write => if stands grace s then s else { s with held := true }

def run (grace : Nat) (s : State) (inputs : List Input) : State := inputs.foldl (step grace) s

/-- A server that is only away fails nobody, however long, also when a no came before that did not
stand yet. -/
theorem silence_fails_nobody (grace : Nat) (inputs : List Input)
    (away : ∀ i ∈ inputs, i = .tick ∨ i = .silence ∨ i = .write) (s : State)
    (h : stands grace s = false) : stands grace (run grace s inputs) = false := by
  induction inputs generalizing s with
  | nil => exact h
  | cons i rest ih =>
    refine ih (fun j m => away j (List.mem_cons_of_mem _ m)) (step grace s i) ?_
    rcases away i List.mem_cons_self with rfl | rfl | rfl
    · exact h
    · simp only [step, h]
      simp [stands] at h ⊢
      exact h.1
    · simp only [step, h]
      exact h

/-- Nothing but a yes or a silence ends a no. -/
theorem step_no (grace since : Nat) (s : State) (i : Input) (h : s.since = some since)
    (still : i = .tick ∨ i = .no ∨ i = .write) : (step grace s i).since = some since := by
  rcases still with rfl | rfl | rfl
  · exact h
  · simp [step, h]
  · simp only [step]
    split <;> exact h

theorem run_no (grace since : Nat) (inputs : List Input)
    (still : ∀ i ∈ inputs, i = .tick ∨ i = .no ∨ i = .write) (s : State)
    (h : s.since = some since) : (run grace s inputs).since = some since := by
  induction inputs generalizing s with
  | nil => exact h
  | cons i rest ih =>
    exact ih (fun j m => still j (List.mem_cons_of_mem _ m)) _
      (step_no grace since s i h (still i List.mem_cons_self))

/-- The no that comes once the grace is over is heard. -/
theorem a_no_is_heard (grace since : Nat) (inputs : List Input)
    (still : ∀ i ∈ inputs, i = .tick ∨ i = .no ∨ i = .write) (s : State)
    (h : s.since = some since) (late : since + grace ≤ (run grace s inputs).now) :
    stands grace (step grace (run grace s inputs) .no) = true := by
  simp [stands, step, run_no grace since inputs still s h, late]

theorem step_stands (grace : Nat) (s : State) (i : Input) (h : stands grace s = true)
    (away : i = .tick ∨ i = .silence ∨ i = .write) : stands grace (step grace s i) = true := by
  rcases away with rfl | rfl | rfl
  · exact h
  · simp [step, h]
  · simp [step, h]

/-- What was heard stays so while the server is silent after it. -/
theorem heard_stays (grace : Nat) (inputs : List Input)
    (away : ∀ i ∈ inputs, i = .tick ∨ i = .silence ∨ i = .write) (s : State)
    (h : stands grace s = true) : stands grace (run grace s inputs) = true := by
  induction inputs generalizing s with
  | nil => exact h
  | cons i rest ih =>
    exact ih (fun j m => away j (List.mem_cons_of_mem _ m)) _
      (step_stands grace s i h (away i List.mem_cons_self))

theorem step_lost (grace : Nat) (s : State) (i : Input) (h : s.lost = false)
    (open' : i ≠ .noForGood) : (step grace s i).lost = false := by
  cases i <;> simp_all [step] <;> split <;> simp_all

/-- Only a no for good loses what is held. -/
theorem kept_until_final (grace : Nat) (inputs : List Input) (open' : .noForGood ∉ inputs)
    (s : State) (h : s.lost = false) : (run grace s inputs).lost = false := by
  induction inputs generalizing s with
  | nil => exact h
  | cons i rest ih =>
    refine ih (fun m => open' (List.mem_cons_of_mem _ m)) _ (step_lost grace s i h ?_)
    intro final
    exact open' (by simp [final])

end FileSystem.Refused
