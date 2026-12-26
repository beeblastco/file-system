import FileSystem.LeaseProofs

/-!
Delegations never overlap between writers (lease.rs:7), over a directory tree that holds still
while the leases move. A shared writer gets a delegation on a directory it just made
(`grantFresh`): a leaf of the tree, after `conflicts` recalled what others held above it.

A writer that comes back claiming delegations is covered: `Disk::join` folds `nests` into
`stale`, so a client the server forgot gets none near another holder's (F6), and a known one
only gets back what it holds. Not covered: renames that move delegated subtrees (they go
through `conflicts` too, but the tree and the leases are not one model; README A5).
-/

namespace FileSystem.Lease

/-- A fixed tree: each entry is a directory and its parent. -/
def parentIn (tree : List (Nat × Nat)) (d : Nat) : Option Nat :=
  (tree.find? (·.1 == d)).map (·.2)

def FUEL : Nat := 64

/-- No two holders' delegations sit one inside the other. -/
def Disjoint (parent : Nat → Option Nat) (s : Leases) : Prop :=
  ∀ a ∈ s.delegs, ∀ b ∈ s.delegs, a.holder ≠ b.holder → Leases.inside parent a.dir b.dir FUEL = false

/-- Every delegation of `s'` was one of `s` (maybe now recalled). -/
def SubDelegs (s s' : Leases) : Prop :=
  ∀ d ∈ s'.delegs, ∃ d0 ∈ s.delegs, d0.dir = d.dir ∧ d0.holder = d.holder

theorem disjoint_sub {parent : Nat → Option Nat} {s s' : Leases} (h : Disjoint parent s)
    (sub : SubDelegs s s') : Disjoint parent s' := by
  intro a ha b hb hne
  obtain ⟨a0, ha0, e1, e2⟩ := sub a ha
  obtain ⟨b0, hb0, e3, e4⟩ := sub b hb
  rw [← e1, ← e3]
  exact h a0 ha0 b0 hb0 (by rw [e2, e4]; exact hne)

theorem sub_refl (s : Leases) : SubDelegs s s := fun d hd => ⟨d, hd, rfl, rfl⟩

theorem sub_trans {a b c : Leases} (h1 : SubDelegs a b) (h2 : SubDelegs b c) : SubDelegs a c := by
  intro d hd
  obtain ⟨d1, hd1, e1, e2⟩ := h2 d hd
  obtain ⟨d0, hd0, e3, e4⟩ := h1 d1 hd1
  exact ⟨d0, hd0, e3.trans e1, e4.trans e2⟩

theorem sub_filter (s : Leases) (p : Deleg → Bool) : SubDelegs s { s with delegs := s.delegs.filter p } :=
  fun d hd => ⟨d, (List.mem_filter.1 hd).1, rfl, rfl⟩

theorem sub_same (s s' : Leases) (e : s'.delegs = s.delegs) : SubDelegs s s' := by
  intro d hd; rw [e] at hd; exact ⟨d, hd, rfl, rfl⟩

namespace Leases

theorem sub_removeAll (s : Leases) (cs : List Nat) (t : Nat) : SubDelegs s (s.removeAll cs t) := by
  intro d hd
  rw [removeAll_delegs] at hd
  exact ⟨d, (List.mem_filter.1 hd).1, rfl, rfl⟩

theorem sub_remove (s : Leases) (c t : Nat) : SubDelegs s (s.remove c t) := by
  have := sub_removeAll s [c] t
  simpa [removeAll] using this

theorem sub_overdue (s : Leases) (now : Nat) : SubDelegs s (s.overdue now) := by
  unfold overdue
  split
  · split
    · exact sub_remove _ _ _
    · exact sub_refl _
  · exact sub_refl _

theorem sub_expire (s : Leases) (now : Nat) : SubDelegs s (s.expire now) :=
  sub_trans (sub_overdue s now) (sub_removeAll _ _ _)

theorem sub_recall (s : Leases) (now : Nat) : SubDelegs s (s.recall now).1 := by
  apply sub_trans (sub_expire s now)
  have mark : SubDelegs (s.expire now) ((s.expire now).markRecalled now) :=
    sub_same _ _ (markRecalled_delegs _ _)
  unfold recall
  simp only
  split
  · exact sub_same _ _ rfl
  · split
    · exact sub_same _ _ rfl
    · split
      · exact sub_trans mark (sub_same _ _ rfl)
      · exact sub_trans mark (sub_trans (sub_remove _ _ _) (sub_same _ _ rfl))

theorem sub_recallDelegs (s : Leases) (w : List Nat) (now : Nat) :
    SubDelegs s (s.recallDelegs w now).1 := by
  apply sub_trans (sub_trans (sub_expire s now) (sub_removeAll _ _ now))
  intro d hd
  simp only [recallDelegs, List.mem_map] at hd
  obtain ⟨d0, hd0, e⟩ := hd
  refine ⟨d0, hd0, ?_, ?_⟩ <;> (rw [← e]; split <;> rfl)

/-- Delegations a `conflicts` leaves were there before, with the same directory and holder. -/
theorem sub_conflicts (s : Leases) (cl : Option Nat) (parent : Nat → Option Nat) (fuel : Nat)
    (dirs subs : List Nat) (now : Nat) : SubDelegs s (s.conflicts cl parent fuel dirs subs now).1 :=
  sub_recallDelegs _ _ _

end Leases

/-- `Disjoint` survives every step that does not grant: they only drop or flag delegations. -/
theorem sub_step (parent : Nat → Option Nat) (s : Leases) (i : Input)
    (ok : match i with
      | .grant _ _ => False
      | .join _ _ (.delegations _) _ _ => False
      | _ => True) : SubDelegs s (step parent s i) := by
  cases i with
  | join c conn r st now =>
    simp only [step]
    unfold Leases.join
    simp only
    apply sub_trans (Leases.sub_expire s now)
    by_cases later : (s.expire now).late c conn = true
    · rw [if_pos later]; exact sub_same _ _ rfl
    rw [if_neg later]
    split
    · exact Leases.sub_remove _ _ _
    · have adm : ∀ (x : Leases), SubDelegs x (x.admit c conn r now).1 := by
        intro x
        unfold Leases.admit
        simp only
        split
        · rename_i dirs; simp at ok
        · split <;> exact sub_same _ _ rfl
      split
      · split
        · rename_i s' u hrec
          have := Leases.sub_recall (s.expire now) now
          rw [hrec] at this; exact this
        · rename_i s' hrec
          have := Leases.sub_recall (s.expire now) now
          rw [hrec] at this
          exact sub_trans this (adm s')
      · exact adm _
  | poll c conn now =>
    simp only [step]
    unfold Leases.poll
    simp only
    apply sub_trans (Leases.sub_expire s now)
    split
    · exact sub_refl _
    · split
      · exact sub_same _ _ rfl
      · split
        · intro d hd; cases hd
        · exact sub_same _ _ rfl
  | recall now => exact Leases.sub_recall s now
  | share c conn now =>
    simp only [step]; unfold Leases.share; split <;> exact sub_same _ _ rfl
  | leave c conn clean now =>
    simp only [step]; unfold Leases.leave
    split
    · split
      · split
        · exact Leases.sub_remove _ _ _
        · exact sub_same _ _ rfl
      · exact sub_refl _
    · exact sub_refl _
  | touch c conn now => exact sub_same _ _ rfl
  | release c conn dirs =>
    simp only [step]; unfold Leases.release
    split
    · exact sub_filter _ _
    · exact sub_refl _
  | conflicts cl dirs subs now => exact Leases.sub_conflicts _ _ _ _ _ _ _
  | grant c dirs => exact ok.elim
  | askFlush now => exact sub_same _ _ rfl
  | answerFlush c conn f now => exact sub_same _ _ rfl
  | unflushed f now =>
    simp only [step]; unfold Leases.unflushed; simp only
    exact sub_trans (Leases.sub_expire s now) (Leases.sub_removeAll _ _ _)
  | guard on => exact sub_same _ _ rfl
  | shipped c now =>
    simp only [step]; unfold Leases.shipped
    simp only
    split
    · split <;> exact sub_same _ _ rfl
    · exact sub_same _ _ rfl
  | stalled c now =>
    have same : (s.shipped c now).delegs = s.delegs := by
      unfold Leases.shipped
      simp only
      split
      · split <;> rfl
      · rfl
    simp only [step]; unfold Leases.stalled
    simp only
    split
    · split <;> exact sub_same _ _ same
    · exact sub_same _ _ same
  | tick now => exact Leases.sub_expire s now
  | evict c now => simp only [step]; split
                   · exact Leases.sub_remove s c now
                   · exact sub_refl _

theorem inside_succ {parent : Nat → Option Nat} {x a : Nat} :
    ∀ {f : Nat}, Leases.inside parent x a f = true → Leases.inside parent x a (f + 1) = true := by
  intro f
  induction f generalizing x with
  | zero => intro h; cases h
  | succ f ih =>
    intro h
    unfold Leases.inside at h ⊢
    simp only [Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · right
      split at h
      · exact ih h
      · cases h

/-- Nothing but `n` itself sits at or below a directory no entry of the tree has as parent. -/
theorem inside_leaf {parent : Nat → Option Nat} {n : Nat} (leaf : ∀ x, parent x ≠ some n) :
    ∀ {f : Nat} {x : Nat}, Leases.inside parent x n f = true → x = n := by
  intro f
  induction f with
  | zero => intro x h; cases h
  | succ f ih =>
    intro x h
    unfold Leases.inside at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact h
    · split at h
      · rename_i p hp
        have := ih h
        subst this
        exact absurd hp (leaf x)
      · cases h

/-- A delegation step of the model: everything but blind grants, plus a commit that makes
directory `n` under `p` and hands it to its writer when nobody else's delegation is in the way. -/
inductive TInput where
  | base (i : Input)
  | grantFresh (c p n now : Nat)

def tstep (tree : List (Nat × Nat)) (s : Leases) : TInput → Leases
  | .base (.grant _ _) => s
  | .base (.join c conn (.delegations dirs) st now) =>
    step (parentIn tree) s (.join c conn (.delegations dirs) (st || s.nests (parentIn tree) FUEL c dirs) now)
  | .base i => step (parentIn tree) s i
  | .grantFresh c p n now =>
    let (s1, waiting) := s.conflicts (some c) (parentIn tree) FUEL [p] [] now
    if waiting then s1
    else if parentIn tree n = some p && tree.all (·.2 != n) && !s1.delegs.any (·.dir == n) then
      s1.grant c [n]
    else s1

theorem parentIn_leaf {tree : List (Nat × Nat)} {n : Nat} (h : tree.all (·.2 != n) = true) :
    ∀ x, parentIn tree x ≠ some n := by
  intro x e
  unfold parentIn at e
  cases hf : tree.find? (·.1 == x) with
  | none => rw [hf] at e; cases e
  | some pr =>
    rw [hf] at e
    simp only [Option.map_some, Option.some.injEq] at e
    have hm := List.mem_of_find?_eq_some hf
    have := List.all_eq_true.1 h pr hm
    rw [e] at this
    simp at this

theorem disjoint_congr {parent : Nat → Option Nat} {s s' : Leases} (h : Disjoint parent s)
    (e : s'.delegs = s.delegs) : Disjoint parent s' := by
  intro a ha b hb hne; rw [e] at ha hb; exact h a ha b hb hne

/-- Nothing another holder has is at, above or below any of `dirs`. -/
def Clear (parent : Nat → Option Nat) (s : Leases) (c : Nat) (dirs : List Nat) : Prop :=
  ∀ d ∈ dirs, ∀ x ∈ s.delegs, x.holder ≠ c →
    Leases.inside parent d x.dir FUEL = false ∧ Leases.inside parent x.dir d FUEL = false

theorem clear_sub {parent : Nat → Option Nat} {s s' : Leases} {c : Nat} {dirs : List Nat}
    (h : Clear parent s c dirs) (sub : SubDelegs s s') : Clear parent s' c dirs := by
  intro d hd x hx hne
  obtain ⟨x0, hx0, e1, e2⟩ := sub x hx
  rw [← e1]
  exact h d hd x0 hx0 (by rw [e2]; exact hne)

/-- Granting `dirs` to `c` keeps delegations disjoint when nothing of another holder is near them. -/
theorem disjoint_grant {parent : Nat → Option Nat} {s : Leases} {c : Nat} {dirs : List Nat}
    (h : Disjoint parent s) (clear : Clear parent s c dirs) : Disjoint parent (s.grant c dirs) := by
  intro a ha b hb hne
  simp only [Leases.grant, List.mem_append, List.mem_map, List.mem_filter] at ha hb
  rcases ha with ⟨d, hd, rfl⟩ | ⟨ha, _⟩ <;> rcases hb with ⟨e, he, rfl⟩ | ⟨hb, _⟩
  · exact absurd rfl hne
  · exact (clear d hd b hb (fun x => hne x.symm)).1
  · exact (clear e he a ha hne).2
  · exact h a ha b hb hne

/-- A resume of delegations that the join keeps leaves them clear: a known holder already had
them, and an unknown one passed the nest check. -/
theorem kept_clear {parent : Nat → Option Nat} {s : Leases} (h : Disjoint parent s) {c : Nat}
    {dirs : List Nat} {st : Bool} {now : Nat}
    (kept : (s.expire now).kept c (.delegations dirs) (st || s.nests parent FUEL c dirs) = true) :
    Clear parent s c dirs := by
  unfold Leases.kept at kept
  simp only at kept
  split at kept
  · cases kept
  · split at kept
    · -- the client holds every one of `dirs` already
      intro d hd x hx hne
      obtain ⟨y, hy, hyd⟩ := List.any_eq_true.1 (List.all_eq_true.1 kept d hd)
      simp only [Bool.and_eq_true, beq_iff_eq] at hyd
      obtain ⟨y0, hy0, e1, e2⟩ := Leases.sub_expire s now y hy
      have hne' : y0.holder ≠ x.holder := by rw [e2, hyd.2]; exact fun e => hne e.symm
      have a := h y0 hy0 x hx hne'
      have b := h x hx y0 hy0 (fun e => hne' e.symm)
      rw [e1, hyd.1] at a b
      exact ⟨a, b⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at kept
      have hn := kept.1.1.2
      intro d hd x hx hne
      unfold Leases.nests at hn
      have hx' := List.any_eq_false.1 hn x hx
      have hb : (x.holder != c) = true := by simp [hne]
      rw [hb, Bool.true_and, Bool.not_eq_true, List.any_eq_false] at hx'
      have hd' := hx' d hd
      rw [Bool.not_eq_true, Bool.or_eq_false_iff] at hd'
      exact hd'

/-- A join that resumes delegations keeps delegations disjoint. -/
theorem disjoint_join_delegations {parent : Nat → Option Nat} {s : Leases} (h : Disjoint parent s)
    (c conn : Nat) (dirs : List Nat) (st : Bool) (now : Nat) :
    Disjoint parent (s.join c conn (.delegations dirs) (st || s.nests parent FUEL c dirs) now).1 := by
  have h1 := disjoint_sub h (Leases.sub_expire s now)
  have adm : ∀ x, SubDelegs s x → Clear parent s c dirs →
      Disjoint parent (x.admit c conn (.delegations dirs) now).1 := by
    intro x sub clear
    unfold Leases.admit
    simp only
    apply disjoint_congr _ rfl
    apply disjoint_grant
    · exact disjoint_congr (disjoint_sub h sub) rfl
    · exact clear_sub clear sub
  unfold Leases.join
  simp only
  by_cases later : (s.expire now).late c conn = true
  · rw [if_pos later]; exact h1
  rw [if_neg later]
  split
  · exact disjoint_sub h1 (Leases.sub_remove _ _ _)
  · rename_i hkept
    have clear := kept_clear h (by simpa using hkept)
    split
    · split
      · rename_i s' u hrec
        have := Leases.sub_recall (s.expire now) now
        rw [hrec] at this
        exact disjoint_sub h1 this
      · rename_i s' hrec
        have := Leases.sub_recall (s.expire now) now
        rw [hrec] at this
        exact adm s' (sub_trans (Leases.sub_expire s now) this) clear
    · exact adm _ (Leases.sub_expire s now) clear

theorem disjoint_tstep (tree : List (Nat × Nat)) {s : Leases}
    (h : Disjoint (parentIn tree) s) (i : TInput) : Disjoint (parentIn tree) (tstep tree s i) := by
  cases i with
  | base i =>
    cases i with
    | grant c dirs => exact h
    | join c conn r st now =>
      cases r with
      | delegations dirs => exact disjoint_join_delegations h c conn dirs st now
      | nothing => exact disjoint_sub h (sub_step _ s _ trivial)
      | whole => exact disjoint_sub h (sub_step _ s _ trivial)
    | _ => exact disjoint_sub h (sub_step _ s _ trivial)
  | grantFresh c p n now =>
    simp only [tstep]
    generalize hc : s.conflicts (some c) (parentIn tree) FUEL [p] [] now = res
    obtain ⟨s1, waiting⟩ := res
    have h1 : Disjoint (parentIn tree) s1 := by
      have := Leases.sub_conflicts s (some c) (parentIn tree) FUEL [p] [] now
      rw [hc] at this
      exact disjoint_sub h this
    simp only
    split
    · exact h1
    · rename_i hw
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
        obtain ⟨⟨hpar, hleaf⟩, hfree⟩ := hcond
        have leaf := parentIn_leaf hleaf
        have clear := Leases.conflicts_clear (by rw [hc]; simp at hw; rw [hw])
        have src := Leases.sub_conflicts s (some c) (parentIn tree) FUEL [p] [] now
        rw [hc] at src
        -- a delegation of `s1` that is not on `n`
        have notN : ∀ b ∈ s1.delegs, b.dir ≠ n := by
          intro b hb e
          have : s1.delegs.any (·.dir == n) = true := List.any_eq_true.2 ⟨b, hb, by simp [e]⟩
          rw [this] at hfree; cases hfree
        intro a ha b hb hne
        simp only [Leases.grant, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.mem_cons, List.contains_cons, List.contains_nil, Bool.or_false] at ha hb
        have keep : ∀ x, x ∈ s1.delegs.filter (fun d => !(d.dir == n)) → x ∈ s1.delegs :=
          fun x hx => (List.mem_filter.1 hx).1
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · subst ha; subst hb; exact absurd rfl hne
        · -- the new delegation is not inside anyone else's
          subst ha
          have hb' := keep b hb
          simp only at hne ⊢
          have foreign : (some b.holder != some c) = true := by simp; exact fun e => hne e.symm
          cases e : Leases.inside (parentIn tree) n b.dir FUEL with
          | false => rfl
          | true =>
            exfalso
            unfold FUEL at e
            unfold Leases.inside at e
            simp only [Bool.or_eq_true, beq_iff_eq, hpar] at e
            rcases e with e | e
            · exact notN b hb' e.symm
            · obtain ⟨b0, hb0, e1, e2⟩ := src b hb'
              apply clear b hb'
              simp only [Leases.wanted, List.mem_map, List.mem_filter]
              refine ⟨b0, ⟨hb0, ?_⟩, e1⟩
              simp only [Bool.and_eq_true, List.any_cons, List.any_nil, Bool.or_false]
              refine ⟨by rw [e2]; exact foreign, ?_⟩
              rw [e1]
              exact inside_succ e
        · -- nobody else's delegation is inside the new one
          subst hb
          have ha' := keep a ha
          cases e : Leases.inside (parentIn tree) a.dir n FUEL with
          | false => rfl
          | true => exact absurd (inside_leaf leaf e) (notN a ha')
        · exact h1 a (keep a ha) b (keep b hb) hne
      · exact h1

/-- Delegations never overlap between writers, over any run of the model. -/
theorem delegations_disjoint (tree : List (Nat × Nat)) (inputs : List TInput) :
    Disjoint (parentIn tree) (inputs.foldl (tstep tree) empty) := by
  suffices ∀ s, Disjoint (parentIn tree) s → Disjoint (parentIn tree) (inputs.foldl (tstep tree) s) from
    this _ (fun a ha => by cases ha)
  induction inputs with
  | nil => intro s h; exact h
  | cons i rest ih => intro s h; exact ih _ (disjoint_tstep tree h i)

end FileSystem.Lease

namespace FileSystem.Lease

/-- A recall's deadline lies at most `SHIP_LIMIT` after the recall. -/
def DlOk (o : Option (Nat × Nat)) : Prop := ∀ r d, o = some (r, d) → d ≤ r + SHIP_LIMIT

theorem dlOk_none : DlOk none := fun _ _ e => by cases e

namespace Leases

theorem dl_remove {s : Leases} (h : DlOk s.recallDeadline) (c t : Nat) :
    DlOk (s.remove c t).recallDeadline := by
  unfold remove; split
  · exact dlOk_none
  · exact h

theorem dl_removeAll {s : Leases} (h : DlOk s.recallDeadline) (cs : List Nat) (t : Nat) :
    DlOk (s.removeAll cs t).recallDeadline := by
  induction cs generalizing s with
  | nil => exact h
  | cons c rest ih =>
    simp only [removeAll, List.foldl_cons] at ih ⊢
    exact ih (dl_remove h c t)

theorem dl_expire {s : Leases} (h : DlOk s.recallDeadline) (now : Nat) :
    DlOk (s.expire now).recallDeadline := by
  unfold expire
  apply dl_removeAll
  unfold overdue
  split
  · split
    · exact dl_remove h _ _
    · exact h
  · exact h

theorem dl_markRecalled {s : Leases} (h : DlOk s.recallDeadline) (now : Nat) :
    DlOk (s.markRecalled now).recallDeadline := by
  unfold markRecalled
  split
  · intro r d e
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    unfold GRACE SHIP_LIMIT; omega
  · exact h

theorem dl_recall {s : Leases} (h : DlOk s.recallDeadline) (now : Nat) :
    DlOk (s.recall now).1.recallDeadline := by
  have h1 := dl_expire h now
  have hm := dl_markRecalled h1 now
  unfold recall
  simp only
  split
  · exact h1
  · split
    · exact h1
    · split
      · exact hm
      · exact dl_remove hm _ _

theorem dl_shipped {s : Leases} (h : DlOk s.recallDeadline) (c now : Nat) :
    DlOk (s.shipped c now).recallDeadline := by
  unfold shipped
  simp only
  split
  · rename_i hh r d hw hd
    split
    · intro r' d' e
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have := h r d hd
      omega
    · exact h
  · exact h

theorem dl_stalled {s : Leases} (h : DlOk s.recallDeadline) (c now : Nat) :
    DlOk (s.stalled c now).recallDeadline := by
  have h := dl_shipped h c now
  unfold stalled
  simp only
  split
  · split
    · intro r' d' e
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      simp only [GRACE, SHIP_LIMIT]
      omega
    · exact h
  · exact h

theorem dl_admit {s : Leases} (h : DlOk s.recallDeadline) (c conn : Nat) (r : Resume) (now : Nat) :
    DlOk (s.admit c conn r now).1.recallDeadline := by
  unfold admit
  simp only
  split
  · exact h
  · split <;> exact h

theorem dl_join {s : Leases} (h : DlOk s.recallDeadline) (c conn : Nat) (r : Resume) (st : Bool)
    (now : Nat) : DlOk (s.join c conn r st now).1.recallDeadline := by
  have h1 := dl_expire h now
  unfold join
  simp only
  by_cases later : (s.expire now).late c conn = true
  · rw [if_pos later]; exact h1
  rw [if_neg later]
  split
  · exact dl_remove h1 _ _
  · split
    · have hr := dl_recall h1 now
      split
      · rename_i s' u hrec
        rw [hrec] at hr; exact hr
      · rename_i s' hrec
        rw [hrec] at hr; exact dl_admit hr _ _ _ _
    · exact dl_admit h1 _ _ _ _

theorem dl_poll {s : Leases} (h : DlOk s.recallDeadline) (c conn now : Nat) :
    DlOk (s.poll c conn now).1.recallDeadline := by
  have h1 := dl_expire h now
  unfold poll
  simp only
  split
  · exact h1
  · split
    · exact h1
    · split <;> exact h1

theorem dl_step (parent : Nat → Option Nat) {s : Leases} (h : DlOk s.recallDeadline) (i : Input) :
    DlOk (step parent s i).recallDeadline := by
  cases i with
  | join c conn r st now => exact dl_join h c conn r st now
  | poll c conn now => exact dl_poll h c conn now
  | recall now => exact dl_recall h now
  | share c conn now => simp only [step]; unfold share; split <;> first | exact dlOk_none | exact h
  | leave c conn clean now =>
    simp only [step]; unfold leave
    split
    · split
      · split
        · exact dl_remove h _ _
        · exact h
      · exact h
    · exact h
  | touch c conn now => exact h
  | release c conn dirs => simp only [step]; unfold release; split <;> exact h
  | conflicts cl dirs subs now =>
    simp only [step, conflicts, recallDelegs]
    exact dl_removeAll (dl_expire h now) _ _
  | grant c dirs => exact h
  | askFlush now => exact h
  | answerFlush c conn f now => exact h
  | unflushed f now =>
    simp only [step, unflushed]
    exact dl_removeAll (dl_expire h now) _ _
  | guard on => exact h
  | shipped c now => exact dl_shipped h c now
  | stalled c now => exact dl_stalled h c now
  | tick now => exact dl_expire h now
  | evict c now => simp only [step]; split
                   · exact dl_remove h c now
                   · exact h

theorem dl_run (parent : Nat → Option Nat) (inputs : List Input) :
    DlOk (run parent inputs).recallDeadline := by
  unfold run
  suffices ∀ s, DlOk s.recallDeadline → DlOk (inputs.foldl (step parent) s).recallDeadline from
    this _ dlOk_none
  induction inputs with
  | nil => intro s h; exact h
  | cons i rest ih => intro s h; exact ih _ (dl_step parent h i)

/-- Over any run, a holder recalled at `r`, or last kept waiting by the server at `r`, has lost the whole lease by `r + SHIP_LIMIT`, alive
and shipping or not: the commit path's expiry takes it, and its commits are refused. -/
theorem recalled_holder_bounded (parent : Nat → Option Nat) (inputs : List Input) {h r d now : Nat}
    (hw : (run parent inputs).whole = some h) (hd : (run parent inputs).recallDeadline = some (r, d))
    (late : r + SHIP_LIMIT ≤ now) (conn : Nat) :
    ((run parent inputs).expire now).writes h conn = false := by
  exact overdue_holder_loses hw hd (Nat.le_trans (dl_run parent inputs r d hd) late) conn

end Leases
end FileSystem.Lease
