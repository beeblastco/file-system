/-!
Who may work ahead on a disk that leaves folders out by name (`Disk::change_exclude`, `guard`,
`pull` and `rules` in `src/server/disk.rs`, `Table::admits` in `src/client/table.rs`). A mount that
works ahead answers a change before the server sees it, so it has to know the patterns. `Welcome`
and `Pulled` tell them, and a mount says in its next request which ones it keeps to.

A pattern list is a number here. `ahead` are the writers with the whole lease or a delegation; who
of them gets one is `Lease`. A change waits until nobody works ahead (`share`, `conflicts_all`): one
that does not give up in time loses its place, which is `leave`.
-/

namespace FileSystem.Rules

structure State where
  rules : Nat := 0
  writers : List Nat := []
  /-- The writers whose table keeps to `rules`. -/
  knows : List Nat := []
  /-- After a change, those that said so. None once all have. -/
  said : Option (List Nat) := none
  ahead : List Nat := []
  deriving Repr, DecidableEq

inductive Input where
  /-- A mount joins, or comes back: its `Welcome` tells it the rules. -/
  | join (mount : Nat)
  | leave (mount : Nat)
  /-- A `Pulled` reaches it. -/
  | told (mount : Nat)
  /-- Its next pull says which rules it keeps to. -/
  | says (mount : Nat)
  /-- The server hands it the whole lease or a delegation, or gives it back. -/
  | grant (mount : Nat)
  | giveUp (mount : Nat)
  | change

/-- Who still has to say that it knows the rules. -/
def lift (writers : List Nat) (said : Option (List Nat)) : Option (List Nat) :=
  said.filter (fun said => !writers.all said.contains)

def step (s : State) : Input → State
  | .join m => { s with writers := m :: s.writers, knows := m :: s.knows }
  | .leave m =>
    { s with
      writers := s.writers.filter (· != m), knows := s.knows.filter (· != m)
      ahead := s.ahead.filter (· != m) }
  | .told m => if s.writers.contains m then { s with knows := m :: s.knows } else s
  | .says m =>
    if s.knows.contains m then { s with said := lift s.writers (s.said.map (m :: ·)) } else s
  | .grant m =>
    if s.said.isNone && s.knows.contains m then { s with ahead := m :: s.ahead } else s
  | .giveUp m => { s with ahead := s.ahead.filter (· != m) }
  | .change =>
    if s.ahead.isEmpty then
      { s with rules := s.rules + 1, knows := [], said := lift s.writers (some []) }
    else s

def run (s : State) (inputs : List Input) : State := inputs.foldl step s

theorem step_ahead_knows (s : State) (i : Input) (h : ∀ m ∈ s.ahead, m ∈ s.knows) :
    ∀ m ∈ (step s i).ahead, m ∈ (step s i).knows := by
  cases i with
  | join m => exact fun a mem => List.mem_cons_of_mem _ (h a mem)
  | leave m =>
    intro a mem
    simp only [step, List.mem_filter] at mem ⊢
    exact ⟨h a mem.1, mem.2⟩
  | told m =>
    simp only [step]
    split
    · exact fun a mem => List.mem_cons_of_mem _ (h a mem)
    · exact h
  | says m =>
    simp only [step]
    split <;> exact h
  | grant m =>
    simp only [step]
    split
    · rename_i may
      intro a mem
      rcases List.mem_cons.mp mem with rfl | mem
      · simp at may
        exact may.2
      · exact h a mem
    · exact h
  | giveUp m => exact fun a mem => h a (List.mem_filter.mp mem).1
  | change =>
    simp only [step]
    split
    · rename_i none
      intro a mem
      simp [List.isEmpty_iff.mp none] at mem
    · exact h

theorem run_ahead_knows (inputs : List Input) (s : State) (h : ∀ m ∈ s.ahead, m ∈ s.knows) :
    ∀ m ∈ (run s inputs).ahead, m ∈ (run s inputs).knows := by
  induction inputs generalizing s with
  | nil => exact h
  | cons i rest ih => exact ih _ (step_ahead_knows s i h)

end FileSystem.Rules
