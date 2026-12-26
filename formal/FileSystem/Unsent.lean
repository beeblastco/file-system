/-!
A mount's file cache between a write and the server's answer (`src/client/table.rs`,
`build_commit` and `confirm` in `src/client/shared.rs`). `take` hands dirty bytes to the shipper
as ranges, and the shipper reads the bytes from the cache only when it builds the commit. In
between other mounts' changes come in (`adopt_node`, `appended`), reads fill what the cache lacks
(`fill`) and a full cache drops what the server has (`drop_clean`).

One byte per offset of one file. `sending` counts the items that hold the byte and are not
confirmed, as the code keeps one range per item. `mine` is not in the code: it is what this mount
last wrote at the offset, and what a commit must carry.

Not modelled: a cut, which the mount makes itself; and where an append lands, which is `Append`.
-/

namespace FileSystem.Unsent

structure State where
  cache : Nat → Option Nat
  dirty : Nat → Bool
  sending : Nat → Nat
  mine : Nat → Nat

/-- A file of which nothing is cached. -/
def empty : State :=
  { cache := fun _ => none, dirty := fun _ => false, sending := fun _ => 0, mine := fun _ => 0 }

inductive Input where
  | write (at' byte : Nat)
  | take
  | confirm (at' : Nat)
  /-- Another mount wrote the byte, or the cache is full: the cached byte goes, if it may. -/
  | drop (at' : Nat)
  /-- A read brought the byte the server has. It is stored only where the cache lacks one. -/
  | fill (at' byte : Nat)

/-- The byte is only here: written and not confirmed (`FileState::unsent`). -/
def State.unsent (s : State) (i : Nat) : Bool := s.dirty i || s.sending i != 0

/-- One step, with `keeps` saying which bytes a drop must leave alone. -/
def step (keeps : State → Nat → Bool) (s : State) : Input → State
  | .write a b =>
    { s with
      cache := fun i => if i = a then some b else s.cache i
      dirty := fun i => i = a || s.dirty i
      mine := fun i => if i = a then b else s.mine i }
  | .take =>
    { s with
      dirty := fun _ => false
      sending := fun i => if s.dirty i then s.sending i + 1 else s.sending i }
  | .confirm a => { s with sending := fun i => if i = a then s.sending i - 1 else s.sending i }
  | .drop a =>
    if keeps s a then s else { s with cache := fun i => if i = a then none else s.cache i }
  | .fill a b =>
    if (s.cache a).isSome then s
    else { s with cache := fun i => if i = a then some b else s.cache i }

def run (keeps : State → Nat → Bool) (inputs : List Input) : State :=
  inputs.foldl (step keeps) empty

/-- Every byte that is only here is in the cache as this mount wrote it. -/
def Kept (s : State) : Prop := ∀ i, s.unsent i = true → s.cache i = some (s.mine i)

theorem step_kept (s : State) (input : Input) (h : Kept s) : Kept (step State.unsent s input) := by
  intro i u
  cases input with
  | write a b =>
    by_cases e : i = a
    · simp [step, e]
    · have : s.unsent i = true := by simpa [step, State.unsent, e] using u
      simpa [step, e] using h i this
  | take =>
    have : s.unsent i = true := by
      by_cases d : s.dirty i = true
      · simp [State.unsent, d]
      · simpa [step, State.unsent, d] using u
    simpa [step] using h i this
  | confirm a =>
    have : s.unsent i = true := by
      by_cases e : i = a
      · by_cases d : s.dirty i = true
        · simp [State.unsent, d]
        · by_cases z : s.sending i = 0
          · subst e; simp [step, State.unsent, d, z] at u
          · simp [State.unsent, z]
      · simpa [step, State.unsent, e] using u
    simpa [step] using h i this
  | drop a =>
    by_cases k : s.unsent a = true
    · simp only [step, k, ite_true] at u ⊢
      exact h i u
    · simp only [step, k] at u ⊢
      have same : s.unsent i = true := by simpa [State.unsent] using u
      have e : i ≠ a := fun e => k (e ▸ same)
      simpa [e] using h i same
  | fill a b =>
    by_cases c : (s.cache a).isSome = true
    · simp only [step, c, ite_true] at u ⊢
      exact h i u
    · simp only [step, c] at u ⊢
      have same : s.unsent i = true := by simpa [State.unsent] using u
      have e : i ≠ a := by
        intro e
        subst e
        simp [h i same] at c
      simpa [e] using h i same

theorem run_kept (inputs : List Input) : Kept (run State.unsent inputs) := by
  have from' : ∀ (inputs : List Input) (s : State), Kept s →
      Kept (inputs.foldl (step State.unsent) s) := by
    intro inputs
    induction inputs with
    | nil => intro s h; exact h
    | cons input rest ih => intro s h; exact ih _ (step_kept s input h)
  exact from' inputs empty (by intro i u; simp [empty, State.unsent] at u)

end FileSystem.Unsent
