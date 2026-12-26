/-!
The inode numbers of a disk over every time that a server has it open (`Disk::open`, `append`,
`keep_mark_ahead`, `claim`, `Writers::opened` in `src/server/disk.rs`).

A server may lose the end of its log: with the power of its machine, with its data dir, or because
another server takes the disk over from the store. Then the first may come back with what the other never
had. The owner object names the latest run and where it began, and recovery takes nothing that an earlier
one wrote after that, from the store or a data dir. So what a run finds is the beginning of the latest
log, and one log is enough here, with one exception that is not modelled: the owner object names one run
only. A server that takes the disk over and starts again before its first upload is two runs, and what the
first server wrote after the first of them began and up to the second is then taken for the past of the disk. `mark` lies above every number given out so far and is kept
before any above it is given out, so the next run starts there. Each record names its run by the
first number of it, and so the log says from where on a run went on without what an earlier one had.

`records` are the log: each with its run and the number that is next after it. `given` is ghost
state: all numbers ever given out, to a file or set aside for a mount.
-/

namespace FileSystem.Numbers

/-- How far above the numbers in use the mark goes, less one. -/
abbrev Stride := Nat

structure State where
  records : List (Nat × Nat) := []
  /-- The first number of this run. -/
  run : Nat
  /-- Where the log stood when this run began. -/
  began : Nat := 0
  next : Nat
  mark : Nat
  given : List Nat := []
  deriving Repr, DecidableEq

/-- A new disk: 1 is its root. -/
def fresh (stride : Stride) : State := { run := 2, next := 2, mark := 2 + stride + 1 }

inductive Input where
  /-- A commit that makes or sets aside this many inodes, 0 for any other. -/
  | commit (count : Nat)
  /-- The mark goes up, on stable storage first. -/
  | raise
  /-- The server ends and the next one finds the first `kept` records: all of them after a crash, the
  synced ones after a power loss, the uploaded ones when the data dir is gone. -/
  | restart (kept : Nat)
  deriving Repr

/-- The number that comes after the ones the log knows. -/
def found (records : List (Nat × Nat)) : Nat := (records.getLast?.map (·.2)).getD 2

def step (stride : Stride) (s : State) : Input → State
  | .commit count =>
    if s.next + count ≤ s.mark then
      { s with
        records := s.records ++ [(s.run, s.next + count)], next := s.next + count
        given := List.range' s.next count ++ s.given }
    else s
  | .raise => { s with mark := max s.mark (s.next + stride + 1) }
  | .restart kept =>
    let records := s.records.take kept
    let first := max s.mark (found records)
    { records := records, run := first, began := records.length, next := first,
      mark := first + stride + 1, given := s.given }

def run (stride : Stride) (s : State) (inputs : List Input) : State := inputs.foldl (step stride) s

/-- Where the first run after `known` began, None while that one goes on. -/
def opened (s : State) (known : Nat) : Option Nat :=
  if s.run ≤ known then none else some (s.records.takeWhile (·.1 ≤ known)).length

/-! ## No number twice -/

def Above (s : State) : Prop :=
  s.given.Nodup ∧ (∀ n ∈ s.given, n < s.next) ∧ s.next ≤ s.mark

theorem above_step (stride : Stride) (s : State) (i : Input) (h : Above s) :
    Above (step stride s i) := by
  obtain ⟨once, below, under⟩ := h
  cases i with
  | commit count =>
    simp only [step]
    split
    · rename_i fits
      refine ⟨List.nodup_append.mpr ⟨List.nodup_range', once, ?_⟩, ?_, fits⟩
      · intro a new b old same
        have := List.mem_range'_1.mp new
        have := below b old
        omega
      · intro n mem
        show n < s.next + count
        rcases List.mem_append.mp mem with new | old
        · exact (List.mem_range'_1.mp new).2
        · have := below n old
          omega
    · exact ⟨once, below, under⟩
  | raise => exact ⟨once, below, by simp only [step]; omega⟩
  | restart kept =>
    refine ⟨once, fun n mem => ?_, by simp only [step]; omega⟩
    have := below n mem
    simp only [step]
    omega

theorem above_run (stride : Stride) (inputs : List Input) (s : State) (h : Above s) :
    Above (run stride s inputs) := by
  induction inputs generalizing s with
  | nil => exact h
  | cons i rest ih => exact ih _ (above_step stride s i h)

theorem above_fresh (stride : Stride) : Above (fresh stride) := by
  simp [Above, fresh]
  omega

/-! ## What a mount is told -/

/-- The records are of this run or of ones before it. -/
def Ordered (s : State) : Prop := (∀ e ∈ s.records, e.1 ≤ s.run) ∧ s.run < s.mark

theorem ordered_step (stride : Stride) (s : State) (i : Input) (h : Ordered s) :
    Ordered (step stride s i) := by
  obtain ⟨old, under⟩ := h
  cases i with
  | commit count =>
    simp only [step]
    split
    · refine ⟨fun e mem => ?_, under⟩
      rcases List.mem_append.mp mem with mem | mem
      · exact old e mem
      · simp at mem
        simp [mem]
    · exact ⟨old, under⟩
  | raise => exact ⟨old, by simp only [step]; omega⟩
  | restart kept =>
    refine ⟨fun e mem => ?_, by simp only [step]; omega⟩
    have := old e (List.mem_of_mem_take mem)
    simp only [step]
    omega

/-- How a later state stands to `s`: the run goes on, or the log up to where the first run after it
began is what `s` had with what came to it in the same run. -/
def Follows (s later : State) : Prop :=
  (later.run = s.run ∧ s.records <+: later.records) ∨
    (s.run < later.run ∧ ∃ more : List (Nat × Nat), (∀ e ∈ more, e.1 ≤ s.run) ∧
      later.records.takeWhile (·.1 ≤ s.run) <+: s.records ++ more)

theorem takeWhile_append_not {α : Type} {p : α → Bool} (l : List α) (x : α) (no : p x = false) :
    (l ++ [x]).takeWhile p = l.takeWhile p := by
  induction l with
  | nil => simp [no]
  | cons a rest ih => simp only [List.cons_append, List.takeWhile_cons, ih]

theorem takeWhile_take_prefix {α : Type} {p : α → Bool} (l : List α) (k : Nat) :
    (l.take k).takeWhile p <+: l.takeWhile p := by
  induction l generalizing k with
  | nil => simp
  | cons a rest ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, List.takeWhile_cons]
      split
      · exact List.cons_prefix_cons.mpr ⟨rfl, ih k⟩
      · exact List.prefix_rfl

theorem follows_step (stride : Stride) (s later : State) (i : Input) (ordered : Ordered later)
    (h : Follows s later) : Follows s (step stride later i) := by
  cases i with
  | raise => exact h
  | commit count =>
    simp only [step]
    split
    · rcases h with ⟨same, pre⟩ | ⟨after, more, old, pre⟩
      · exact .inl ⟨same, pre.trans (List.prefix_append _ _)⟩
      · refine .inr ⟨after, more, old, ?_⟩
        show (later.records ++ [_]).takeWhile _ <+: _
        rw [takeWhile_append_not _ _ (by simpa using after)]
        exact pre
    · exact h
  | restart kept =>
    have up : later.run < (step stride later (.restart kept)).run := by
      have := ordered.2
      simp only [step]
      omega
    rcases h with ⟨same, pre⟩ | ⟨after, more, old, pre⟩
    · obtain ⟨more, split⟩ := pre
      refine .inr ⟨by omega, more, fun e mem => ?_, ?_⟩
      · rw [← same]
        exact ordered.1 e (split ▸ List.mem_append_right _ mem)
      · rw [split]
        exact (List.takeWhile_prefix _).trans (List.take_prefix _ _)
    · exact .inr ⟨by omega, more, old, (takeWhile_take_prefix _ _).trans pre⟩

theorem follows_run (stride : Stride) (s : State) (inputs : List Input) (later : State)
    (ordered : Ordered later) (h : Follows s later) : Follows s (run stride later inputs) := by
  induction inputs generalizing later with
  | nil => exact h
  | cons i rest ih =>
    exact ih _ (ordered_step stride later i ordered) (follows_step stride s later i ordered h)

theorem ordered_run (stride : Stride) (inputs : List Input) (s : State) (h : Ordered s) :
    Ordered (run stride s inputs) := by
  induction inputs generalizing s with
  | nil => exact h
  | cons i rest ih => exact ih _ (ordered_step stride s i h)

theorem ordered_fresh (stride : Stride) : Ordered (fresh stride) := by
  simp [Ordered, fresh]
  omega

theorem length_le_takeWhile {α : Type} {p : α → Bool} (l : List α) (n : Nat) (all : ∀ e ∈ l.take n, p e = true) :
    (l.take n).length ≤ (l.takeWhile p).length := by
  induction l generalizing n with
  | nil => simp
  | cons a rest ih =>
    cases n with
    | zero => simp
    | succ n =>
      have first : p a = true := all a (by simp)
      have := ih n (fun e mem => all e (by simp [mem]))
      simp only [List.take_succ_cons, List.length_cons, List.takeWhile_cons, first, ite_true]
      omega

theorem take_of_prefix {α : Type} {a b : List α} (h : a <+: b) (n : Nat) (le : n ≤ a.length) :
    a.take n = b.take n := by
  obtain ⟨rest, rfl⟩ := h
  rw [List.take_append_of_le_length le]

/-- A mount that knows the first `known` records of `s` is told of a loss exactly when one of them is
gone or another's. -/
theorem told_iff_lost (s later : State) (ordered : Ordered s) (h : Follows s later) (known : Nat)
    (had : known ≤ s.records.length) :
    (∃ at', opened later s.run = some at' ∧ at' < known) ↔
      later.records.take known ≠ s.records.take known := by
  rcases h with ⟨same, pre⟩ | ⟨after, more, _, pre⟩
  · simp [opened, same, (take_of_prefix pre known had).symm]
  · have : ¬ later.run ≤ s.run := by omega
    simp only [opened, this, ite_false, Option.some.injEq, exists_eq_left']
    constructor
    · intro short same
      have all : ∀ e ∈ later.records.take known, decide (e.1 ≤ s.run) = true := by
        intro e mem
        rw [same] at mem
        simpa using ordered.1 e (List.mem_of_mem_take mem)
      have := length_le_takeWhile later.records known all
      rw [same, List.length_take] at this
      omega
    · intro differ
      refine Nat.lt_of_not_le fun le => differ ?_
      rw [← take_of_prefix (List.takeWhile_prefix _) known le, take_of_prefix pre known le,
        List.take_append_of_le_length had]

/-! ## The rules before -/

/-- As it was: a run starts at the number that comes after the ones its log knows. -/
def reusing (stride : Stride) (s : State) : Input → State
  | .restart kept =>
    let records := s.records.take kept
    { s with
      records := records, run := s.run + 1, began := records.length, next := found records
      mark := found records + stride + 1 }
  | i => step stride s i

end FileSystem.Numbers
