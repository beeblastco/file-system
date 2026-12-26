/-!
Exclusive mounts (`src/server/lease.rs` `LeaseTable::join` with `WriteMode`, `remove`;
`src/server/disk.rs` `Disk::share`). A mount that asks for the disk exclusively gets the whole
lease only while no other mount writes; `force` first takes every other writer's place. While
it holds the disk, a writable mount joins read-only (it never becomes a writer), another
exclusive mount is refused, and an API write is refused instead of recalling the lease. It
holds the disk until it leaves, is passed over after the grace, or an operator releases it.

Abstraction: only who is a writer and who holds the whole lease and the disk; the waits and
recalls of a newcomer while a non-exclusive holder shares are `Lease.lean`'s.
-/

namespace FileSystem.Exclusive

inductive Mode where
  | auto
  | exclusive
  | force
  deriving Repr, DecidableEq

structure State where
  writers : List Nat
  whole : Option Nat
  exclusive : Option Nat
  deriving Repr, DecidableEq

inductive Answer where
  | whole
  | shared
  | readOnly
  | busy
  deriving Repr, DecidableEq

inductive Input where
  | join (c : Nat) (mode : Mode)
  /-- A writer leaves, is passed over after the grace, or is released by an operator. -/
  | remove (c : Nat)
  /-- A write that does not come from a mount; true when it may go ahead. -/
  | api
  deriving Repr, DecidableEq

def init : State := { writers := [], whole := none, exclusive := none }

def remove (s : State) (c : Nat) : State :=
  { writers := s.writers.filter (· != c),
    whole := if s.whole = some c then none else s.whole,
    exclusive := if s.exclusive = some c then none else s.exclusive }

/-- `join`: `honour` false is the fault of a join that ignores an exclusive holder. -/
def join (honour : Bool) (s : State) (c : Nat) (mode : Mode) : Answer × State :=
  let exclOther := honour && s.exclusive.isSome && s.exclusive != some c
  let others := s.writers.filter (· != c)
  match mode with
  | .auto =>
    if exclOther then (.readOnly, s)
    else if others.isEmpty then
      (.whole, { s with writers := c :: others, whole := some c })
    else (.shared, { s with writers := c :: others, whole := none })
  | .exclusive =>
    if exclOther || !others.isEmpty then (.busy, s)
    else (.whole, { writers := [c], whole := some c, exclusive := some c })
  | .force => (.whole, { writers := [c], whole := some c, exclusive := some c })

/-- `Disk::share`: refused while a mount holds the disk exclusively. -/
def api (s : State) : Bool := s.exclusive.isNone

def step (honour : Bool) (s : State) : Input → State
  | .join c mode => (join honour s c mode).2
  | .remove c => remove s c
  | .api => s

def run (honour : Bool) (inputs : List Input) : State :=
  inputs.foldl (step honour) init

/-- While a mount holds the disk exclusively, it is the only writer and holds the whole lease. -/
def Inv (s : State) : Prop :=
  ∀ h, s.exclusive = some h → s.whole = some h ∧ ∀ w ∈ s.writers, w = h

theorem inv_init : Inv init := by intro h hh; simp [init] at hh

theorem inv_remove {s : State} (hs : Inv s) (c : Nat) : Inv (remove s c) := by
  intro h hh
  simp only [remove] at hh ⊢
  by_cases hc : s.exclusive = some c
  · simp [hc] at hh
  · simp only [hc, ite_false] at hh
    obtain ⟨hw, hws⟩ := hs h hh
    have hhc : h ≠ c := fun e => hc (e ▸ hh)
    refine ⟨?_, ?_⟩
    · simp [hw, hhc]
    · intro w hw'
      simp only [List.mem_filter] at hw'
      exact hws w hw'.1

theorem inv_join {s : State} (hs : Inv s) (c : Nat) (mode : Mode) : Inv (join true s c mode).2 := by
  cases he : s.exclusive with
  | some e =>
    have ⟨hwe, hwse⟩ := hs e he
    by_cases hec : e = c
    · subst hec
      have hothers : (s.writers.filter (· != e)) = [] := by
        rw [List.filter_eq_nil_iff]; intro w hw; simp [hwse w hw]
      cases mode <;> simp only [join, he, hothers, List.isEmpty_nil, bne_self_eq_false,
        Bool.and_false, Bool.false_or, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] <;>
        (intro h hh; simp only [Option.some.injEq] at hh; subst hh; simp)
    · have hx : (true && (some e).isSome && (some e != some c)) = true := by simp [hec]
      cases mode
      · simp only [join, he, hx, ite_true]; exact hs
      · simp only [join, he, hx, Bool.true_or, ite_true]; exact hs
      · simp only [join]; intro h hh; simp only [Option.some.injEq] at hh; subst hh; simp
  | none =>
    cases mode
    · simp only [join, he, Option.isSome_none, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ite_false]
      split <;> (intro h hh; simp at hh)
    · simp only [join, he, Option.isSome_none, Bool.and_false, Bool.false_and, Bool.false_or]
      split
      · exact hs
      · intro h hh; simp only [Option.some.injEq] at hh; subst hh; simp
    · simp only [join]; intro h hh; simp only [Option.some.injEq] at hh; subst hh; simp

theorem inv_step {s : State} (hs : Inv s) : ∀ i, Inv (step true s i)
  | .join c mode => inv_join hs c mode
  | .remove c => inv_remove hs c
  | .api => hs

theorem inv_run (inputs : List Input) : Inv (run true inputs) := by
  unfold run
  suffices ∀ s, Inv s → Inv (inputs.foldl (step true) s) from this init inv_init
  induction inputs with
  | nil => intro s h; exact h
  | cons i rest ih => intro s h; exact ih _ (inv_step h i)

/-- While a mount holds the disk exclusively, after any joins, leaves and releases, no other
mount is a writer, so no other mount commits, and an API write is refused. -/
theorem exclusive_holder_writes_alone (inputs : List Input) (h : Nat)
    (hh : (run true inputs).exclusive = some h) :
    ∀ w ∈ (run true inputs).writers, w = h := ((inv_run inputs) h hh).2

theorem exclusive_refuses_api (inputs : List Input) (h : Nat)
    (hh : (run true inputs).exclusive = some h) : api (run true inputs) = false := by
  simp [api, hh]

/-- A writable mount that joins while another holds the disk exclusively is told read-only. -/
theorem join_while_exclusive_is_read_only (inputs : List Input) (h c : Nat) (hc : c ≠ h)
    (hh : (run true inputs).exclusive = some h) :
    (join true (run true inputs) c .auto).1 = .readOnly := by
  simp [join, hh, Ne.symm hc]

end FileSystem.Exclusive
