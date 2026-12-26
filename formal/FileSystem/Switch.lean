/-!
Switching a live disk between the two rules for when a durable commit is answered (`Disk::set_ack`,
`commit_with`, `upload` in `src/server/disk.rs`): once the log in the data dir has it (`Ack::Local`), or
once the store has it (`Ack::Store`). `StoreAck.lean` is the store's side; here a history is the number
of records it has, and commit `n` is its `n`th record.

A commit is applied first and reads the rule after. An upload puts what there is and then asks whether
the disk is still this server's: another server that took it over goes on from what the store had then,
so what is put later is not in the history. A switch to `Ack::Store` is answered once the store has
everything that was there at the switch.
-/

namespace FileSystem.Switch

structure State where
  /-- Commits applied. -/
  head : Nat := 0
  /-- How many of them the log in the data dir has. -/
  synced : Nat := 0
  /-- How many the server knows to be in the store. -/
  stored : Nat := 0
  /-- What a server that has only the store recovers. -/
  history : Nat := 0
  /-- `Ack::Store` is in force. -/
  byStore : Bool := false
  /-- `head` at the latest switch to `Ack::Store`. -/
  owed : Nat := 0
  /-- That switch was answered ok, and none came after it. -/
  answered : Bool := false
  /-- Another server has the disk. -/
  taken : Bool := false
  /-- This server takes no more commits, or is gone. -/
  dead : Bool := false
  /-- The upload under way: how much it puts, and whether that is in the history. -/
  flight : Option (Nat × Bool) := none
  /-- For the broken order: the owner was asked, and the put comes next. -/
  asked : Bool := false
  /-- Commits that wait, each with the rule it read. -/
  waiting : List (Nat × Bool) := []
  acked : List Nat := []
  /-- Those of `acked` that were answered by the store's rule. -/
  safe : List Nat := []
  deriving Repr

/-- The rule left out, for the controls. -/
structure Broken where
  /-- A switch to the rule in force already is answered at once. -/
  retryAtOnce : Bool := false
  /-- Under `Ack::Local` an upload asks for the owner first and puts then. -/
  asksFirst : Bool := false
  deriving Repr

inductive Input where
  | commit
  /-- Commit `n` reads the rule in force. -/
  | reads (n : Nat)
  | sync
  | put
  | ask
  | ack (n : Nat) (byStore : Bool)
  | toStore
  | toLocal
  /-- The answer to a switch to `Ack::Store`. -/
  | answer
  | takeOver
  /-- The server is gone with its data dir. -/
  | lose
  deriving Repr

/-- How far what a rule asks for has come. -/
def State.reach (s : State) : Bool → Nat
  | true => s.stored
  | false => s.synced

def step (b : Broken) (s : State) : Input → State
  | .commit => if s.dead then s else { s with head := s.head + 1 }
  | .reads n => if n ≤ s.head then { s with waiting := (n, s.byStore) :: s.waiting } else s
  | .sync => if s.dead then s else { s with synced := s.head }
  | .put =>
    if s.dead ∨ s.flight.isSome then s
    else
      let s' := { s with flight := some (s.head, !s.taken),
                         history := if s.taken then s.history else max s.history s.head }
      if s.asked then { s' with flight := none, asked := false, stored := s.head } else s'
  | .ask =>
    if s.dead then s
    else match s.flight with
    | some (n, _) => if s.taken then { s with dead := true }
                     else { s with flight := none, stored := max s.stored n }
    | none =>
      if b.asksFirst ∧ !s.byStore then
        if s.taken then { s with dead := true } else { s with asked := true }
      else s
  | .ack n rule =>
    if !s.dead ∧ (n, rule) ∈ s.waiting ∧ n ≤ s.reach rule then
      { s with acked := n :: s.acked, safe := bif rule then n :: s.safe else s.safe }
    else s
  | .toStore =>
    if s.byStore then { s with answered := s.answered || b.retryAtOnce }
    else { s with byStore := true, owed := s.head, answered := false }
  | .toLocal => { s with byStore := false, answered := false }
  | .answer => if s.byStore ∧ s.owed ≤ s.stored then { s with answered := true } else s
  | .takeOver => { s with taken := true }
  | .lose => { s with dead := true }

def run (b : Broken) (s : State) (inputs : List Input) : State := inputs.foldl (step b) s

/-- The rules as they are. -/
abbrev Real : Broken := {}

structure Inv (s : State) : Prop where
  known : s.stored ≤ s.history
  flying : ∀ n landed, s.flight = some (n, landed) → (landed = false → s.taken = true) ∧
    (landed = true → n ≤ s.history)
  synced : s.synced ≤ s.head
  waits : ∀ w ∈ s.waiting, w.1 ≤ s.head
  acks : ∀ n ∈ s.acked, n ≤ s.head
  /-- Whoever still goes by the data dir was there at the switch. -/
  older : s.byStore = true → ∀ n, (n, false) ∈ s.waiting → n ≤ s.owed
  covered : s.byStore = true → ∀ n ∈ s.acked, n ≤ s.owed ∨ n ≤ s.stored
  paid : s.answered = true → s.owed ≤ s.stored
  safe : ∀ n ∈ s.safe, n ≤ s.stored
  plain : s.asked = false

theorem step_inv (s : State) (i : Input) (inv : Inv s) : Inv (step Real s i) := by
  obtain ⟨known, flying, synced, waits, acks, older, covered, paid, safe, plain⟩ := inv
  cases i with
  | commit =>
    simp only [step]
    split
    · exact ⟨known, flying, synced, waits, acks, older, covered, paid, safe, plain⟩
    · exact ⟨known, flying, Nat.le_succ_of_le synced, fun w hw => Nat.le_succ_of_le (waits w hw),
        fun n hn => Nat.le_succ_of_le (acks n hn), older, covered, paid, safe, plain⟩
  | reads n =>
    simp only [step]
    split
    · rename_i low
      refine ⟨known, flying, synced, ?_, acks, ?_, covered, paid, safe, plain⟩
      · intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact low
        · exact waits w hw
      · intro rule m hm
        simp only [List.mem_cons, Prod.mk.injEq] at hm rule
        rcases hm with ⟨_, no⟩ | hm
        · simp [rule] at no
        · exact older rule m hm
    · exact ⟨known, flying, synced, waits, acks, older, covered, paid, safe, plain⟩
  | sync =>
    simp only [step]
    split
    · exact ⟨known, flying, synced, waits, acks, older, covered, paid, safe, plain⟩
    · exact ⟨known, flying, Nat.le_refl _, waits, acks, older, covered, paid, safe, plain⟩
  | put =>
    simp only [step, plain, Bool.false_eq_true, ite_false]
    split
    · exact ⟨known, flying, synced, waits, acks, older, covered, paid, safe, plain⟩
    · refine ⟨?_, ?_, synced, waits, acks, older, covered, paid, safe, rfl⟩
      · simp only; split <;> omega
      · intro n landed h
        simp only [Option.some.injEq, Prod.mk.injEq] at h ⊢
        obtain ⟨rfl, rfl⟩ := h
        cases s.taken <;> simp <;> omega
  | ask =>
    simp only [step, Bool.false_eq_true, false_and, ite_false]
    split
    · exact ⟨known, flying, synced, waits, acks, older, covered, paid, safe, plain⟩
    · split
      · rename_i n landed h
        split
        · exact ⟨known, flying, synced, waits, acks, older, covered, paid, safe, plain⟩
        · rename_i mine
          have landed_ : landed = true := by
            cases landed with
            | true => rfl
            | false => exact absurd ((flying n false h).1 rfl) mine
          have low := (flying n landed h).2 landed_
          refine ⟨Nat.max_le.2 ⟨known, low⟩, by simp, synced, waits, acks, older, ?_, ?_, ?_, plain⟩
          · intro rule m hm
            rcases covered rule m hm with h | h
            · exact .inl h
            · exact .inr (Nat.le_trans h (Nat.le_max_left _ _))
          · intro h; exact Nat.le_trans (paid h) (Nat.le_max_left _ _)
          · intro m hm; exact Nat.le_trans (safe m hm) (Nat.le_max_left _ _)
      · exact ⟨known, flying, synced, waits, acks, older, covered, paid, safe, plain⟩
  | ack n rule =>
    simp only [step]
    split
    · rename_i h
      obtain ⟨_, held, there⟩ := h
      refine ⟨known, flying, synced, waits, ?_, older, ?_, paid, ?_, plain⟩
      · intro m hm
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hm
        · exact waits _ held
        · exact acks m hm
      · intro byStore m hm
        simp only [List.mem_cons] at hm byStore ⊢
        rcases hm with rfl | hm
        · cases rule with
          | true => exact .inr there
          | false => exact .inl (older byStore _ held)
        · exact covered byStore m hm
      · intro m hm
        cases rule with
        | true =>
          simp only [Bool.cond_true, List.mem_cons] at hm
          rcases hm with rfl | hm
          · exact there
          · exact safe m hm
        | false => exact safe m hm
    · exact ⟨known, flying, synced, waits, acks, older, covered, paid, safe, plain⟩
  | toStore =>
    simp only [step]
    split
    · refine ⟨known, flying, synced, waits, acks, older, covered, ?_, safe, plain⟩
      intro h; exact paid (by simpa using h)
    · exact ⟨known, flying, synced, waits, acks, fun _ m hm => waits _ hm,
        fun _ m hm => .inl (acks m hm), by simp, safe, plain⟩
  | toLocal =>
    exact ⟨known, flying, synced, waits, acks, by simp [step], by simp [step], by simp [step], safe,
      plain⟩
  | answer =>
    simp only [step]
    split
    · rename_i h
      exact ⟨known, flying, synced, waits, acks, older, covered, fun _ => h.2, safe, plain⟩
    · exact ⟨known, flying, synced, waits, acks, older, covered, paid, safe, plain⟩
  | takeOver =>
    exact ⟨known, fun n landed h => ⟨fun _ => rfl, (flying n landed h).2⟩, synced, waits, acks, older,
      covered, paid, safe, plain⟩
  | lose => exact ⟨known, flying, synced, waits, acks, older, covered, paid, safe, plain⟩

theorem run_inv (inputs : List Input) (s : State) (inv : Inv s) : Inv (run Real s inputs) := by
  induction inputs generalizing s with
  | nil => exact inv
  | cons i rest ih => exact ih _ (step_inv s i inv)

theorem start_inv : Inv {} := by constructor <;> simp

/-- Once a switch to `Ack::Store` is answered, and until one back, whatever was ever answered, by either
rule, is in the history that a server with nothing but the store recovers. -/
theorem answered_switch_covers_all (inputs : List Input) :
    let s := run Real {} inputs
    s.byStore = true → s.answered = true → ∀ n ∈ s.acked, n ≤ s.history := by
  intro s rule said n hn
  have inv := run_inv inputs {} start_inv
  have known := inv.known
  have paid := inv.paid said
  rcases inv.covered rule n hn with h | h
  · exact Nat.le_trans (Nat.le_trans h paid) known
  · exact Nat.le_trans h known

/-- What the store's rule answered is in the history, whatever was switched before or after. -/
theorem store_answers_hold (inputs : List Input) :
    let s := run Real {} inputs
    ∀ n ∈ s.safe, n ≤ s.history := by
  intro s n hn
  have inv := run_inv inputs {} start_inv
  exact Nat.le_trans (inv.safe n hn) inv.known

end FileSystem.Switch
