/-!
The local log file as `src/server/disk.rs` writes it: records go over a tail of zeros the
server wrote ahead of them (`Active::zeroed`), so the file does not grow on most commits and an
fdatasync flushes data only. Recovery (`segment::parse` in `replay`) takes records up to the
first cell that fails its check (magic and CRC).

A cell is a whole record or anything the check refuses: zeros, or a record a power loss tore.
A power loss keeps every synced cell; a later cell is what was written there or fails the
check (torn, or still the zeros under it). This is A1 for one file: it is why "a log keeps its
synced prefix and maybe more, never a hole" holds over a zeroed tail.
-/

namespace FileSystem.Prealloc

inductive Cell where
  | record (r : Nat)
  | bad
  deriving DecidableEq, Repr

/-- `replay`: the records before the first cell that fails the check. -/
def recover : List Cell → List Nat
  | .record r :: rest => r :: recover rest
  | _ => []

/-- The file after `written` went over a zeroed tail, `zeros` cells of it still zero. -/
def file (written : List Nat) (zeros : Nat) : List Cell :=
  written.map .record ++ List.replicate zeros .bad

/-- What a power loss may leave of a file whose first `s` cells were synced: those as they
were, each later one as written or failing the check. -/
inductive Survives : Nat → List Cell → List Cell → Prop
  | nil (s : Nat) : Survives s [] []
  | synced {s : Nat} {f a : List Cell} (c : Cell) : Survives s f a → Survives (s + 1) (c :: f) (c :: a)
  | kept {f a : List Cell} (c : Cell) : Survives 0 f a → Survives 0 (c :: f) (c :: a)
  | torn {f a : List Cell} (c : Cell) : Survives 0 f a → Survives 0 (c :: f) (.bad :: a)

/-- Recovery over a zeroed tail yields the synced records and maybe more of what was written,
in order: `written.take k` for some `k` from the synced count on. Nothing that was not written
in this file comes back, and nothing in between goes missing. -/
theorem recover_after_power_loss (written : List Nat) (zeros s : Nat) (after : List Cell)
    (hs : s ≤ written.length) (survives : Survives s (file written zeros) after) :
    ∃ k, s ≤ k ∧ k ≤ written.length ∧ recover after = written.take k := by
  induction written generalizing s after with
  | nil =>
    refine ⟨0, by simpa using hs, Nat.le_refl _, ?_⟩
    have s0 : s = 0 := by simpa using hs
    subst s0
    cases zeros with
    | zero => cases survives; rfl
    | succ z =>
      simp only [file, List.map_nil, List.nil_append, List.replicate_succ] at survives
      cases survives <;> rfl
  | cons r rest ih =>
    simp only [file, List.map_cons, List.cons_append] at survives
    cases survives with
    | synced _ tail =>
      obtain ⟨k, h1, h2, h3⟩ := ih _ _ (by simp at hs; omega) tail
      exact ⟨k + 1, by omega, by simp; omega, by simp [recover, h3]⟩
    | kept _ tail =>
      obtain ⟨k, _, h2, h3⟩ := ih _ _ (Nat.zero_le _) tail
      exact ⟨k + 1, by omega, by simp; omega, by simp [recover, h3]⟩
    | torn _ _ => exact ⟨0, Nat.zero_le _, Nat.zero_le _, rfl⟩

/-- A power loss right after a sync of everything written yields exactly what was written. -/
theorem recover_synced_is_exact (written : List Nat) (zeros : Nat) (after : List Cell)
    (survives : Survives written.length (file written zeros) after) :
    recover after = written := by
  obtain ⟨k, h1, h2, h3⟩ := recover_after_power_loss written zeros _ after (Nat.le_refl _) survives
  rw [h3, show k = written.length by omega, List.take_length]

/-- The recovery of a repair that skips a cell failing the check and reads on. -/
def recoverSkipping : List Cell → List Nat
  | .record r :: rest => r :: recoverSkipping rest
  | .bad :: rest => recoverSkipping rest
  | [] => []

end FileSystem.Prealloc
