/-!
`Writers::stale` (disk.rs): "True when someone other than `client_id` changed the tree after
`seq`". `join` uses it to decide whether a reconnecting writer gets its whole lease or
delegations back. The code keeps the latest changer, its seq, and `other_seq`, the latest
change by anyone else (`fixed` here). `code` is the check before F6 was fixed: the latest
changer alone, which answers false when the latest change is the client's own even though
someone else changed the tree in between.

A history is newest first: `(seq, writer)` of every record that changed the tree, `none` for
the API. Seqs strictly decrease along it.
-/

namespace FileSystem.Stale

abbrev History := List (Nat × Option Nat)

/-- What the doc comment promises. -/
def spec (h : History) (seq c : Nat) : Bool := h.any (fun e => decide (e.1 > seq) && e.2 != some c)

/-- What the code kept before F6: the latest changer and its seq. -/
def codeState : History → Option Nat × Nat
  | [] => (none, 0)
  | e :: _ => (e.2, e.1)

def code (h : History) (seq c : Nat) : Bool :=
  let (by_, at_) := codeState h
  decide (at_ > seq) && by_ != some c

/-- What the code keeps: also the latest seq changed by anyone but the latest changer. -/
def fixedState : History → Option Nat × Nat × Nat
  | [] => (none, 0, 0)
  | (s, w) :: older =>
    let (lb, ls, os) := fixedState older
    if w = lb then (lb, s, os) else (w, s, ls)

def fixed (h : History) (seq c : Nat) : Bool :=
  let (lb, ls, os) := fixedState h
  if lb = some c then decide (os > seq) else decide (ls > seq)

def Sorted : History → Prop
  | [] => True
  | e :: older => (∀ x ∈ older, x.1 < e.1) ∧ Sorted older

theorem fixed_inv (h : History) (hs : Sorted h) :
    let st := fixedState h
    (∀ seq, st.2.2 > seq ↔ ∃ e ∈ h, e.2 ≠ st.1 ∧ e.1 > seq) ∧
      (∀ seq, st.2.1 > seq ↔ ∃ e ∈ h, e.1 > seq) ∧
      ((h = [] ∧ st.2.1 = 0 ∧ st.1 = none) ∨ (st.2.1, st.1) ∈ h) := by
  induction h with
  | nil => simp [fixedState]
  | cons e older ih =>
    obtain ⟨s, w⟩ := e
    obtain ⟨newest, hs'⟩ := hs
    obtain ⟨ios, ils, imem⟩ := ih hs'
    generalize hst : fixedState older = st at ios ils imem
    obtain ⟨lb, ls, os⟩ := st
    simp only at ios ils imem
    have older_le : ∀ x ∈ older, x.1 ≤ ls := by
      intro x hx
      apply Decidable.byContradiction
      intro hlt
      have := (ils ls).2 ⟨x, hx, by omega⟩
      omega
    simp only [fixedState, hst]
    split
    · rename_i hw
      subst hw
      dsimp only
      refine ⟨fun seq => ?_, fun seq => ?_, Or.inr List.mem_cons_self⟩
      · rw [ios seq]
        constructor
        · rintro ⟨x, hx, h1, h2⟩; exact ⟨x, List.mem_cons_of_mem _ hx, h1, h2⟩
        · rintro ⟨x, hx, h1, h2⟩
          rcases List.mem_cons.1 hx with hx | hx
          · subst hx; exact absurd rfl h1
          · exact ⟨x, hx, h1, h2⟩
      · constructor
        · intro h; exact ⟨(s, w), List.mem_cons_self, h⟩
        · rintro ⟨x, hx, h⟩
          rcases List.mem_cons.1 hx with hx | hx
          · subst hx; exact h
          · have := newest x hx; omega
    · rename_i hw
      dsimp only
      refine ⟨fun seq => ?_, fun seq => ?_, Or.inr List.mem_cons_self⟩
      · constructor
        · intro h
          rcases imem with ⟨e, e1, e2⟩ | m
          · simp only [e1] at h; omega
          · exact ⟨(ls, lb), List.mem_cons_of_mem _ m, fun e => hw e.symm, h⟩
        · rintro ⟨x, hx, h1, h2⟩
          rcases List.mem_cons.1 hx with hx | hx
          · subst hx; exact absurd rfl h1
          · have := older_le x hx; omega
      · constructor
        · intro h; exact ⟨(s, w), List.mem_cons_self, h⟩
        · rintro ⟨x, hx, h⟩
          rcases List.mem_cons.1 hx with hx | hx
          · subst hx; exact h
          · have := newest x hx; omega

/-- The fix answers exactly what the doc comment promises. -/
theorem fixed_eq_spec (h : History) (hs : Sorted h) (seq c : Nat) : fixed h seq c = spec h seq c := by
  obtain ⟨ios, ils, imem⟩ := fixed_inv h hs
  unfold fixed spec
  generalize hst : fixedState h = st at ios ils imem
  obtain ⟨lb, ls, os⟩ := st
  simp only at ios ils imem ⊢
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  split
  · rename_i hc
    subst hc
    simp only [decide_eq_true_eq]
    rw [ios seq]
    constructor
    · rintro ⟨x, hx, h1, h2⟩; exact ⟨x, hx, h2, h1⟩
    · rintro ⟨x, hx, h2, h1⟩; exact ⟨x, hx, h1, h2⟩
  · rename_i hc
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      rcases imem with ⟨_, e1, _⟩ | m
      · omega
      · exact ⟨(ls, lb), m, h, hc⟩
    · rintro ⟨x, hx, h, _⟩
      exact (ils seq).2 ⟨x, hx, h⟩

end FileSystem.Stale
