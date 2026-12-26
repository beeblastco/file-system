/-!
The turns of the admin calls that make, change or delete disks (`Server::turn` in
`src/server/mod.rs`, `create_disk`, `create_branch`, `delete_disk`, `undelete_disk` in
`src/server/admin.rs`, `purge_due`). Each disk id has a lock of its own, held shared by a call
that needs the disk to stay (a PUT of a disk that is there, a branch of its parent) and alone by
one that makes or removes it. Bucket and store I/O happen under it, so it may be held for long:
what counts is who waits for it.

A held turn is `(call, disk, alone)`. A call is granted all its turns at once here; the code
takes a branch's two in the order of their ids, which `waits_never_ring` is about.
-/

namespace FileSystem.Turns

structure Turn where
  call : Nat
  disk : Nat
  alone : Bool
  deriving Repr, DecidableEq

/-- `a` may not be granted while `b` is held. -/
def blocks (a b : Turn) : Bool := a.disk == b.disk && (a.alone || b.alone)

def free (held wanted : List Turn) : Bool := wanted.all fun a => held.all fun b => !blocks a b

inductive Input where
  | take (wanted : List Turn)
  | done (call : Nat)
  deriving Repr

def step (held : List Turn) : Input → List Turn
  | .take wanted => if free held wanted then wanted ++ held else held
  | .done call => held.filter (·.call != call)

def run (held : List Turn) (inputs : List Input) : List Turn := inputs.foldl step held

/-- A call waits only for calls on its own disks: with turns held on other disks alone, however
long, it goes ahead. -/
theorem other_disks_never_wait (held wanted : List Turn)
    (h : ∀ a ∈ wanted, ∀ b ∈ held, a.disk ≠ b.disk) :
    step held (.take wanted) = wanted ++ held := by
  have : free held wanted = true := by
    simp only [free, List.all_eq_true, blocks]
    intro a ha b hb
    simp [h a ha b hb]
  simp [step, this]

/-- No two calls hold turns that exclude each other. -/
def Apart (held : List Turn) : Prop :=
  ∀ a ∈ held, ∀ b ∈ held, a.call ≠ b.call → blocks a b = false

theorem blocks_comm (a b : Turn) : blocks a b = blocks b a := by
  unfold blocks
  rw [Bool.or_comm, show (a.disk == b.disk) = (b.disk == a.disk) from by
    cases h : a.disk == b.disk <;> cases h' : b.disk == a.disk <;> simp_all]

/-- `wanted` is one call's: all its turns have the same number. -/
def OneCall : Input → Prop
  | .take wanted => ∀ a ∈ wanted, ∀ b ∈ wanted, a.call = b.call
  | .done _ => True

theorem step_apart (held : List Turn) (i : Input) (one : OneCall i) (h : Apart held) :
    Apart (step held i) := by
  cases i with
  | take wanted =>
    simp only [step]
    split
    · rename_i hf
      simp only [free, List.all_eq_true, Bool.not_eq_true'] at hf
      intro a ha b hb ne
      simp only [List.mem_append] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact absurd (one a ha b hb) ne
      · exact hf a ha b hb
      · rw [blocks_comm]; exact hf b hb a ha
      · exact h a ha b hb ne
    · exact h
  | done c =>
    intro a ha b hb ne
    simp only [step, List.mem_filter] at ha hb
    exact h a ha.1 b hb.1 ne

/-- Whatever calls come and go, a disk is never purged, trashed or made while another call has
it: a branch that holds its parent's turn never sees the parent go. -/
theorem run_apart (inputs : List Input) (one : ∀ i ∈ inputs, OneCall i) (held : List Turn)
    (h : Apart held) : Apart (run held inputs) := by
  induction inputs generalizing held with
  | nil => exact h
  | cons i rest ih =>
    exact ih (fun j hj => one j (List.mem_cons_of_mem _ hj)) (step held i)
      (step_apart held i (one i List.mem_cons_self) h)

/-- Calls that take their turns in the order of the ids never wait in a ring: each waits for a
disk above every one it holds, so along a chain of waits the disks only rise. -/
theorem waits_never_ring (disk : Nat → Nat) (rises : ∀ i, disk i < disk (i + 1)) (n : Nat)
    (positive : 0 < n) : disk n ≠ disk 0 := by
  have : ∀ k, disk 0 < disk (k + 1) := by
    intro k
    induction k with
    | zero => exact rises 0
    | succ k ih => exact Nat.lt_trans ih (rises (k + 1))
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact Nat.ne_of_gt (this k)

end FileSystem.Turns
