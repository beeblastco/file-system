/-!
What a mount does with changes the disk has no room for (`Shared::shed`, `drop_files` and `mend`
in `src/client/shared.rs`, `grows_over` in `src/server/disk.rs`). The server refuses a commit that
makes the disk larger while it is over its limit, and takes every other one. The mount sends what
it answered in order; what is refused alone is dropped with what depends on it, and its file named.

`shed` first halves a refused commit until one item is alone. The model starts there: a commit is
one item. A larger one that is taken grows the disk no further than its items one by one would.

Not modelled: a file emptied after its data was refused, whose later data is whole again; the
guess of `beyond_room`, which only drops what the server would refuse now; changes of others.
-/

namespace Byeol.Full

inductive Op where
  /-- Bytes that make file `file` larger. -/
  | data (file bytes : Nat)
  /-- A delete or a cut. -/
  | free (bytes : Nat)
  /-- A rename that puts `file` in the place of a whole one (`Item::Over`). -/
  | over (file : Nat)
  deriving Repr, DecidableEq

structure State where
  used : Nat
  queue : List Op
  saved : List Op := []
  /-- The files told as not saved. -/
  named : List Nat := []
  /-- A whole file was replaced by one that misses data. -/
  harmed : Bool := false
  deriving Repr, DecidableEq

def Op.file : Op → Option Nat
  | .data file _ => some file
  | .over file => some file
  | .free _ => none

def step (limit : Nat) (s : State) : State :=
  match s.queue with
  | [] => s
  | .data file bytes :: rest =>
    if s.used + bytes ≤ limit ∨ bytes = 0 then
      { s with used := s.used + bytes, queue := rest, saved := .data file bytes :: s.saved }
    else
      { s with
        queue := rest.filter (fun op => op.file != some file), named := file :: s.named }
  | .free bytes :: rest =>
    { s with used := s.used - bytes, queue := rest, saved := .free bytes :: s.saved }
  | .over file :: rest =>
    { s with
      queue := rest, saved := .over file :: s.saved
      harmed := s.harmed || s.named.contains file }

def run (limit : Nat) : Nat → State → State
  | 0, s => s
  | n + 1, s => run limit n (step limit s)

theorem step_shorter (limit : Nat) (s : State) : (step limit s).queue.length ≤ s.queue.length - 1 := by
  unfold step
  split
  · simp_all
  · split
    · simp_all
    · rename_i h _
      simp only [h, List.length_cons, Nat.add_sub_cancel]
      exact List.length_filter_le _ _
  · simp_all
  · simp_all

/-- Nothing holds the queue up: every item is sent or dropped. -/
theorem run_ends (limit : Nat) (n : Nat) (s : State) (h : s.queue.length ≤ n) :
    (run limit n s).queue = [] := by
  induction n generalizing s with
  | zero => exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
  | succ n ih =>
    apply ih
    have := step_shorter limit s
    omega

/-- Where an op of the queue may be: still there, on the server, or told as lost. -/
def Known (s : State) (op : Op) : Prop :=
  op ∈ s.queue ∨ op ∈ s.saved ∨ ∃ file, op.file = some file ∧ file ∈ s.named

theorem step_known (limit : Nat) (s : State) (op : Op) (h : Known s op) :
    Known (step limit s) op := by
  unfold step
  split
  · exact h
  · rename_i file bytes rest q
    split
    · rcases h with h | h | h
      · rw [q] at h
        rcases List.mem_cons.mp h with h | h
        · exact .inr (.inl (by simp [h]))
        · exact .inl h
      · exact .inr (.inl (List.mem_cons_of_mem _ h))
      · exact .inr (.inr h)
    · by_cases mine : op.file = some file
      · exact .inr (.inr ⟨file, mine, by simp⟩)
      · rcases h with h | h | ⟨other, of, h⟩
        · rw [q] at h
          rcases List.mem_cons.mp h with h | h
          · exact absurd (by simp [h, Op.file]) mine
          · exact .inl (by simp [h, mine])
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨other, of, List.mem_cons_of_mem _ h⟩)
  · rename_i bytes rest q
    rcases h with h | h | h
    · rw [q] at h
      rcases List.mem_cons.mp h with h | h
      · exact .inr (.inl (by simp [h]))
      · exact .inl h
    · exact .inr (.inl (List.mem_cons_of_mem _ h))
    · exact .inr (.inr h)
  · rename_i file rest q
    rcases h with h | h | h
    · rw [q] at h
      rcases List.mem_cons.mp h with h | h
      · exact .inr (.inl (by simp [h]))
      · exact .inl h
    · exact .inr (.inl (List.mem_cons_of_mem _ h))
    · exact .inr (.inr h)

theorem run_known (limit n : Nat) (s : State) (op : Op) (h : Known s op) :
    Known (run limit n s) op := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih => exact ih _ (step_known limit s op h)

/-- No rename is left of a file that lost data, and none happened. -/
def Kept (s : State) : Prop :=
  s.harmed = false ∧ ∀ file ∈ s.named, .over file ∉ s.queue

theorem step_kept (limit : Nat) (s : State) (h : Kept s) : Kept (step limit s) := by
  obtain ⟨fine, h⟩ := h
  unfold step
  split
  · exact ⟨fine, h⟩
  · rename_i file bytes rest q
    split
    · exact ⟨fine, fun f m over => h f m (by rw [q]; exact List.mem_cons_of_mem _ over)⟩
    · refine ⟨fine, fun f m over => ?_⟩
      have over := List.mem_filter.mp over
      rcases List.mem_cons.mp m with m | m
      · simp [m, Op.file] at over
      · exact h f m (by rw [q]; exact List.mem_cons_of_mem _ over.1)
  · rename_i bytes rest q
    exact ⟨fine, fun f m over => h f m (by rw [q]; exact List.mem_cons_of_mem _ over)⟩
  · rename_i file rest q
    refine ⟨?_, fun f m over => h f m (by rw [q]; exact List.mem_cons_of_mem _ over)⟩
    have : file ∉ s.named := fun m => h file m (by rw [q]; exact List.mem_cons_self)
    simp [fine, this]

theorem run_kept (limit n : Nat) (s : State) (h : Kept s) : Kept (run limit n s) := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih => exact ih _ (step_kept limit s h)

theorem run_within (limit n : Nat) (s : State) :
    (run limit n s).used ≤ max limit s.used := by
  induction n generalizing s with
  | zero => exact Nat.le_max_right _ _
  | succ n ih =>
    refine Nat.le_trans (ih _) ?_
    have : (step limit s).used ≤ max limit s.used := by
      unfold step
      split
      · exact Nat.le_max_right _ _
      · split
        · rename_i fits
          simp only
          omega
        · exact Nat.le_max_right _ _
      · simp only
        omega
      · exact Nat.le_max_right _ _
    omega

end Byeol.Full
