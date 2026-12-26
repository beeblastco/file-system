import FileSystem.Lease

/-! Lemmas about the lease table. -/

namespace FileSystem.Lease
namespace Leases

theorem removeAll_writers (s : Leases) (cs : List Nat) (t : Nat) :
    (s.removeAll cs t).writers = s.writers.filter (fun w => !cs.contains w.client) := by
  induction cs generalizing s with
  | nil => simp only [removeAll, List.foldl_nil]; exact (List.filter_eq_self.2 (fun _ _ => by simp)).symm
  | cons c rest ih =>
    simp only [removeAll, List.foldl_cons] at ih ⊢
    rw [ih]
    have : (s.remove c t).writers = s.writers.filter (·.client != c) := by
      unfold remove; split <;> rfl
    rw [this, List.filter_filter]
    congr 1
    funext w
    by_cases h1 : w.client = c <;> simp [h1]

theorem removeAll_delegs (s : Leases) (cs : List Nat) (t : Nat) :
    (s.removeAll cs t).delegs = s.delegs.filter (fun d => !cs.contains d.holder) := by
  induction cs generalizing s with
  | nil => simp only [removeAll, List.foldl_nil]; exact (List.filter_eq_self.2 (fun _ _ => by simp)).symm
  | cons c rest ih =>
    simp only [removeAll, List.foldl_cons] at ih ⊢
    rw [ih]
    have : (s.remove c t).delegs = s.delegs.filter (·.holder != c) := by
      unfold remove; split <;> rfl
    rw [this, List.filter_filter]
    congr 1
    funext w
    by_cases h1 : w.holder = c <;> simp [h1]

theorem removeAll_whole (s : Leases) (cs : List Nat) (t : Nat) :
    (s.removeAll cs t).whole = s.whole.filter (fun h => !cs.contains h) := by
  induction cs generalizing s with
  | nil => cases h : s.whole <;> simp [removeAll, h, Option.filter]
  | cons c rest ih =>
    simp only [removeAll, List.foldl_cons] at ih ⊢
    rw [ih]
    unfold remove
    split
    · rename_i hc
      simp [hc, Option.filter]
    · rename_i hc
      cases hw : s.whole with
      | none => simp
      | some h =>
        have : h ≠ c := fun e => hc (e ▸ hw)
        simp [List.contains_cons, this, Option.filter]

theorem removeAll_guarded (s : Leases) (cs : List Nat) (t : Nat) :
    (s.removeAll cs t).guarded = s.guarded := by
  induction cs generalizing s with
  | nil => rfl
  | cons c rest ih =>
    simp only [removeAll, List.foldl_cons] at ih ⊢
    rw [ih]; unfold remove; split <;> rfl

/-- The whole lease is exclusive: while a client holds it, it is the only writer, and it is one. -/
def Inv (s : Leases) : Prop :=
  ∀ h, s.whole = some h → (∀ w ∈ s.writers, w.client = h) ∧ ∃ w ∈ s.writers, w.client = h

theorem inv_removeAll {s : Leases} (inv : Inv s) (cs : List Nat) (t : Nat) :
    Inv (s.removeAll cs t) := by
  intro h hh
  rw [removeAll_whole] at hh
  cases hw : s.whole with
  | none => simp [hw] at hh
  | some h0 =>
    simp only [hw, Option.filter, Bool.not_eq_true'] at hh
    split at hh
    · rename_i hin
      cases hh
      obtain ⟨all, w, hw1, hw2⟩ := inv h hw
      rw [removeAll_writers]
      refine ⟨fun x hx => all x (List.mem_filter.1 hx).1, w, ?_, hw2⟩
      simp only [List.mem_filter]
      exact ⟨hw1, by rw [hw2]; simpa using hin⟩
    · cases hh

theorem inv_remove {s : Leases} (inv : Inv s) (c t : Nat) : Inv (s.remove c t) := by
  have := inv_removeAll inv [c] t
  simpa [removeAll] using this

/-- `Inv` reads only the writers and the whole lease. -/
theorem inv_congr {s s' : Leases} (inv : Inv s) (hw : s'.writers = s.writers)
    (hh : s'.whole = s.whole) : Inv s' := by
  intro h e
  rw [hh] at e
  rw [hw]
  exact inv h e

theorem inv_overdue {s : Leases} (inv : Inv s) (now : Nat) : Inv (s.overdue now) := by
  unfold overdue
  split
  · split
    · exact inv_remove inv _ _
    · exact inv
  · exact inv

theorem inv_expire {s : Leases} (inv : Inv s) (now : Nat) : Inv (s.expire now) :=
  inv_removeAll (inv_overdue inv now) _ _

theorem markRecalled_writers (s : Leases) (now : Nat) : (s.markRecalled now).writers = s.writers := by
  unfold markRecalled; split <;> rfl

theorem markRecalled_whole (s : Leases) (now : Nat) : (s.markRecalled now).whole = s.whole := by
  unfold markRecalled; split <;> rfl

theorem markRecalled_delegs (s : Leases) (now : Nat) : (s.markRecalled now).delegs = s.delegs := by
  unfold markRecalled; split <;> rfl

theorem inv_writers_map {s : Leases} (inv : Inv s) (f : Writer → Writer)
    (hf : ∀ w, (f w).client = w.client) : Inv { s with writers := s.writers.map f } := by
  intro h hh
  obtain ⟨all, w, hw, hc⟩ := inv h hh
  refine ⟨?_, f w, List.mem_map_of_mem hw, by rw [hf, hc]⟩
  intro x hx
  obtain ⟨y, hy, e⟩ := List.mem_map.1 hx
  rw [← e, hf]
  exact all y hy

theorem inv_touch {s : Leases} (inv : Inv s) (c conn now : Nat) : Inv (s.touch c conn now) :=
  inv_writers_map inv _ (fun w => by split <;> rfl)

theorem inv_recall {s : Leases} (inv : Inv s) (now : Nat) : Inv (s.recall now).1 := by
  have i1 := inv_expire inv now
  have im := inv_congr i1 (markRecalled_writers _ now) (markRecalled_whole _ now)
  unfold recall
  simp only
  split
  · exact fun h hh => i1 h hh
  · split
    · exact fun h hh => i1 h hh
    · split
      · exact fun h hh => im h hh
      · exact fun h hh => inv_remove im _ now h hh

theorem inv_leave {s : Leases} (inv : Inv s) (c conn : Nat) (clean : Bool) (now : Nat) :
    Inv (s.leave c conn clean now) := by
  unfold leave
  split
  · split
    · split
      · exact inv_remove inv _ _
      · exact inv_writers_map inv _ (fun w => by split <;> rfl)
    · exact inv
  · exact inv

theorem inv_share {s : Leases} (inv : Inv s) (c conn now : Nat) : Inv (s.share c conn now) := by
  unfold share
  split
  · intro h hh; cases hh
  · exact inv

theorem inv_otherAt {s : Leases} (inv : Inv s) (o : Option Nat) : Inv { s with otherAt := o } :=
  fun h hh => inv h hh

theorem inv_delegs {s : Leases} (inv : Inv s) (ds : List Deleg) : Inv { s with delegs := ds } :=
  fun h hh => inv h hh

theorem inv_grant {s : Leases} (inv : Inv s) (c : Nat) (dirs : List Nat) : Inv (s.grant c dirs) :=
  inv_delegs inv _

theorem inv_release {s : Leases} (inv : Inv s) (c conn : Nat) (dirs : List Nat) :
    Inv (s.release c conn dirs) := by
  unfold release; split
  · exact inv_delegs inv _
  · exact inv

theorem inv_recallDelegs {s : Leases} (inv : Inv s) (wanted : List Nat) (now : Nat) :
    Inv (s.recallDelegs wanted now).1 := by
  unfold recallDelegs
  exact inv_delegs (inv_removeAll (inv_expire inv now) _ _) _

theorem inv_askFlush {s : Leases} (inv : Inv s) (now : Nat) : Inv (s.askFlush now).1 := by
  have := inv_writers_map inv
    (fun w => { w with asked := s.flushes + 1, owes := some (w.owes.getD now) }) (fun _ => rfl)
  exact fun h hh => this h hh

theorem inv_renewed {s : Leases} (inv : Inv s) (c now : Nat) : Inv (s.renewed c now) :=
  inv_writers_map inv _ (fun w => by split <;> rfl)

theorem inv_answerFlush {s : Leases} (inv : Inv s) (c conn f now : Nat) :
    Inv (s.answerFlush c conn f now) :=
  inv_writers_map inv _ (fun w => by split <;> rfl)

theorem inv_unflushed {s : Leases} (inv : Inv s) (f now : Nat) : Inv (s.unflushed f now).1 :=
  inv_removeAll (inv_expire inv now) _ _

theorem writes_mem {s : Leases} {c conn : Nat} (h : s.writes c conn = true) :
    ∃ w ∈ s.writers, w.client = c := by
  unfold writes at h
  obtain ⟨w, hw, e⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at e
  exact ⟨w, hw, e.1.1⟩

theorem find_mem {s : Leases} {c : Nat} {w : Writer} (h : s.find c = some w) :
    w ∈ s.writers ∧ w.client = c := by
  unfold find at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem recall_none_whole {s : Leases} (inv : Inv s) (now : Nat)
    (h : (s.recall now).2 = none) : (s.recall now).1.whole = none := by
  have i1 := inv_expire inv now
  unfold recall at h ⊢
  simp only at h ⊢
  split
  · assumption
  · rename_i hh0 holder hh
    split
    · rename_i hf
      exfalso
      obtain ⟨_, w, hw1, hw2⟩ := i1 holder hh
      have : (s.expire now).find holder ≠ none := by
        intro hf'
        unfold find at hf'
        rw [List.find?_eq_none] at hf'
        exact absurd (hf' w hw1) (by simp [hw2])
      exact this hf
    · split
      · rename_i hfind _
        rw [hh] at h; simp only [hfind] at h; split at h <;> simp_all
      · show (((s.expire now).markRecalled now).remove holder now).whole = none
        have hm : ((s.expire now).markRecalled now).whole = some holder := by
          rw [markRecalled_whole]; exact hh
        unfold remove; rw [if_pos hm]

theorem inv_admit {s : Leases} (inv : Inv s) (c conn : Nat) (r : Resume) (now : Nat)
    (fr : s.whole = none ∨ s.whole = some c) : Inv (s.admit c conn r now).1 := by
  unfold admit
  simp only
  -- the writer list after putting the client in
  have base : ∀ (w : Writer), w.client = c →
      Inv { s.notAway c with writers := w :: s.writers.filter (·.client != c) } := by
    intro w hw h hh
    rcases fr with e | e
    · simp only [notAway] at hh; rw [e] at hh; cases hh
    · simp only [notAway] at hh; rw [e] at hh; cases hh
      have none_other : s.writers.filter (·.client != c) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp [(inv c e).1 x hx]
      rw [none_other]
      exact ⟨fun x hx => by simp at hx; rw [hx, hw], w, List.mem_cons_self, hw⟩
  split
  · exact inv_otherAt (inv_grant (base _ rfl) _ _) _
  · split
    · exact inv_otherAt (base _ rfl) _
    · rename_i hother
      intro h hh
      simp only [Option.some.injEq] at hh
      subst hh
      have none_other : s.writers.filter (·.client != c) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp only [Bool.or_eq_true, not_or] at hother
        have := hother.1
        simp only [List.any_eq_true, bne_iff_ne, ne_eq, not_exists, not_and, Decidable.not_not] at this
        simp [this x hx]
      simp only
      rw [none_other]
      exact ⟨fun x hx => by simp at hx; rw [hx], _, List.mem_cons_self, rfl⟩

theorem inv_join {s : Leases} (inv : Inv s) (c conn : Nat) (r : Resume) (st : Bool) (now : Nat) :
    Inv (s.join c conn r st now).1 := by
  have i1 := inv_expire inv now
  unfold join
  simp only
  by_cases later : (s.expire now).late c conn = true
  · rw [if_pos later]; exact i1
  rw [if_neg later]
  split
  · exact inv_remove i1 _ _
  · split
    · rename_i held
      have i2 := inv_recall i1 now
      have rn := recall_none_whole i1 now
      split
      · rename_i s' u hrec
        rw [hrec] at i2; exact i2
      · rename_i s' hrec
        rw [hrec] at i2 rn
        exact inv_admit i2 _ _ _ _ (Or.inl (rn rfl))
    · rename_i held
      apply inv_admit i1
      cases hh : (s.expire now).whole with
      | none => left; rfl
      | some h =>
        right
        rw [hh] at held
        simp at held
        rw [held]

/-- A hello that comes after a later one of the same mount changes nothing, however stale it is: the
later connection goes on writing. -/
theorem late_join_changes_nothing (s : Leases) (c conn : Nat) (r : Resume) (st : Bool) (now : Nat)
    (later : (s.expire now).late c conn = true) :
    s.join c conn r st now = (s.expire now, .late) := by
  unfold join
  simp only
  rw [if_pos later]

theorem inv_poll {s : Leases} (inv : Inv s) (c conn now : Nat) : Inv (s.poll c conn now).1 := by
  have i1 := inv_expire inv now
  unfold poll
  simp only
  split
  · exact i1
  · rename_i hw
    have hw' : (s.expire now).writes c conn = true := by simpa using hw
    have i2 := inv_touch i1 c conn now
    split
    · exact i2
    · split
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨⟨⟨⟨_, hlen⟩, _⟩, _⟩, _⟩ := hcond
        obtain ⟨w, hw1, hw2⟩ := writes_mem hw'
        have mem : ∃ x ∈ ((s.expire now).touch c conn now).writers, x.client = c := by
          refine ⟨_, List.mem_map_of_mem hw1, ?_⟩
          split <;> exact hw2
        intro h hh
        simp only [Option.some.injEq] at hh
        subst hh
        obtain ⟨x, hx, hxc⟩ := mem
        refine ⟨?_, x, hx, hxc⟩
        intro y hy
        obtain ⟨z, hz⟩ := List.length_eq_one_iff.1 hlen
        simp only at hy
        rw [hz] at hx hy
        simp at hx hy
        rw [hy, ← hx, hxc]
      · exact i2

/-- While a writer that went silent may come back, nobody is handed the whole lease. -/
theorem poll_waits {s : Leases} (c conn now : Nat) (free : (s.expire now).whole = none)
    (away : (s.expire now).awaits now = true) : (s.poll c conn now).2.1 ≠ .whole := by
  have h1 : ((s.expire now).touch c conn now).whole = none := free
  have h2 : ((s.expire now).touch c conn now).awaits now = true := away
  unfold poll
  simp only [h1, h2]
  split <;> simp

theorem inv_shipped {s : Leases} (inv : Inv s) (c now : Nat) : Inv (s.shipped c now) := by
  have inv := inv_renewed inv c now
  unfold Leases.shipped
  simp only
  split
  · split
    · exact inv_congr inv rfl rfl
    · exact inv
  · exact inv

theorem inv_step (parent : Nat → Option Nat) {s : Leases} (inv : Inv s) (i : Input) :
    Inv (step parent s i) := by
  cases i with
  | join c conn r st now => exact inv_join inv c conn r st now
  | poll c conn now => exact inv_poll inv c conn now
  | recall now => exact inv_recall inv now
  | share c conn now => exact inv_share inv c conn now
  | leave c conn clean now => exact inv_leave inv c conn clean now
  | touch c conn now => exact inv_touch inv c conn now
  | release c conn dirs => exact inv_release inv c conn dirs
  | conflicts cl dirs subs now => exact inv_recallDelegs inv _ _
  | grant c dirs => exact inv_grant inv c dirs
  | askFlush now => exact inv_askFlush inv now
  | answerFlush c conn f now => exact inv_answerFlush inv c conn f now
  | unflushed f now => exact inv_unflushed inv f now
  | guard on => exact fun h hh => inv h hh
  | shipped c now => exact inv_shipped inv c now
  | stalled c now =>
    have inv := inv_shipped inv c now
    simp only [step]; unfold Leases.stalled
    simp only
    split
    · split
      · exact inv_congr inv rfl rfl
      · exact inv
    · exact inv
  | tick now => exact inv_expire inv now
  | evict c now => simp only [step]; split
                   · exact inv_remove inv c now
                   · exact inv

theorem inv_run (parent : Nat → Option Nat) (inputs : List Input) : Inv (run parent inputs) := by
  unfold run
  suffices ∀ s, Inv s → Inv (inputs.foldl (step parent) s) from
    this _ (fun h hh => by cases hh)
  induction inputs with
  | nil => intro s h; exact h
  | cons i rest ih => intro s h; exact ih _ (inv_step parent h i)

/-- While a client holds the whole lease, no other connection may commit. -/
theorem whole_only_holder_writes {s : Leases} (inv : Inv s) {h c conn : Nat}
    (hw : s.whole = some h) (wr : s.writes c conn = true) : c = h := by
  obtain ⟨w, hm, hc⟩ := writes_mem wr
  rw [← hc]
  exact (inv h hw).1 w hm

theorem writes_false_of_absent {s : Leases} {h : Nat} (abs : ∀ w ∈ s.writers, w.client ≠ h)
    (conn : Nat) : s.writes h conn = false := by
  cases e : s.writes h conn with
  | false => rfl
  | true =>
    obtain ⟨w, hm, hc⟩ := writes_mem e
    exact absurd hc (abs w hm)

theorem remove_writers (s : Leases) (c t : Nat) :
    (s.remove c t).writers = s.writers.filter (·.client != c) := by
  unfold remove; split <;> rfl

theorem overdue_writers_sub {s : Leases} (now : Nat) : ∀ w ∈ (s.overdue now).writers, w ∈ s.writers := by
  intro w hw
  unfold overdue at hw
  split at hw
  · rename_i h0 _ _ _ _
    split at hw
    · rw [remove_writers] at hw
      exact (List.mem_filter.1 hw).1
    · exact hw
  · exact hw

/-- Whoever holds the whole lease after `overdue` held it before. -/
theorem overdue_whole_some {s : Leases} {now h : Nat} (e : (s.overdue now).whole = some h) :
    s.whole = some h := by
  unfold overdue at e
  split at e
  · rename_i h0 _ _ _ hw0 _
    split at e
    · unfold remove at e; rw [if_pos hw0] at e; cases e
    · exact e
  · exact e

/-- When `overdue` took the whole lease from `h`, `h` is no writer any more. -/
theorem overdue_holder_gone {s : Leases} {now h : Nat} (hw : s.whole = some h)
    (e : (s.overdue now).whole = none) : ∀ w ∈ (s.overdue now).writers, w.client ≠ h := by
  intro w hm hc
  cases hd : s.recallDeadline with
  | none =>
    have : s.overdue now = s := by unfold overdue; simp [hw, hd]
    rw [this, hw] at e; cases e
  | some p =>
    obtain ⟨r, d⟩ := p
    by_cases late : d ≤ now
    · have : s.overdue now = s.remove h now := by unfold overdue; simp [hw, hd, late]
      rw [this, remove_writers] at hm
      have := (List.mem_filter.1 hm).2
      simp [hc] at this
    · have : s.overdue now = s := by unfold overdue; simp [hw, hd, late]
      rw [this, hw] at e; cases e

theorem expire_whole_some {s : Leases} {now h : Nat} (e : (s.expire now).whole = some h) :
    s.whole = some h := by
  unfold expire at e
  rw [removeAll_whole] at e
  apply overdue_whole_some (now := now)
  cases ho : (s.overdue now).whole with
  | none => rw [ho] at e; cases e
  | some h0 =>
    rw [ho] at e
    simp only [Option.filter] at e
    split at e
    · cases e; rfl
    · cases e

/-- When the expiry took the whole lease from `h`, `h` is no writer any more. -/
theorem expire_holder_gone {s : Leases} {now h : Nat} (hw : s.whole = some h)
    (e : (s.expire now).whole = none) : ∀ w ∈ (s.expire now).writers, w.client ≠ h := by
  intro w hm hc
  have hm' := hm
  unfold expire at e hm'
  rw [removeAll_whole] at e
  rw [removeAll_writers] at hm'
  obtain ⟨hmo, hkeep⟩ := List.mem_filter.1 hm'
  cases ho : (s.overdue now).whole with
  | none => exact overdue_holder_gone hw ho w hmo hc
  | some h0 =>
    have := overdue_whole_some ho
    rw [hw] at this; cases this
    rw [ho] at e
    simp only [Option.filter] at e
    split at e
    · cases e
    · rename_i hin
      rw [hc] at hkeep
      exact absurd hkeep hin

theorem expire_writers_sub {s : Leases} (now : Nat) : ∀ w ∈ (s.expire now).writers, w ∈ s.writers := by
  intro w hw
  unfold expire at hw
  rw [removeAll_writers] at hw
  exact overdue_writers_sub now w (List.mem_filter.1 hw).1

theorem remove_writes {s : Leases} (h conn t : Nat) : (s.remove h t).writes h conn = false := by
  apply writes_false_of_absent
  intro w hw hc
  rw [remove_writers] at hw
  have := (List.mem_filter.1 hw).2
  simp [hc] at this

theorem removeAll_writes_false {s : Leases} {h conn : Nat} (cs : List Nat) (t : Nat)
    (hf : s.writes h conn = false) : (s.removeAll cs t).writes h conn = false := by
  cases e : (s.removeAll cs t).writes h conn with
  | false => rfl
  | true =>
    obtain ⟨w, hw, hc⟩ := writes_mem e
    rw [removeAll_writers] at hw
    exfalso
    unfold writes at e hf
    rw [removeAll_writers] at e
    obtain ⟨x, hx, hxc⟩ := List.any_eq_true.1 e
    have := List.any_eq_false.1 hf x (List.mem_filter.1 hx).1
    simp_all

/-- A recalled holder past its deadline loses the whole lease at the next expiry, which every
commit runs first, whether it is alive or not. -/
theorem overdue_holder_loses {s : Leases} {h r d now : Nat} (hw : s.whole = some h)
    (hd : s.recallDeadline = some (r, d)) (late : d ≤ now) (conn : Nat) :
    (s.expire now).writes h conn = false := by
  unfold expire
  apply removeAll_writes_false
  have : s.overdue now = s.remove h now := by
    unfold overdue; simp [hw, hd, late]
  rw [this]
  exact remove_writes h conn now

/-- A writer that has owed a flush for `OWED_LIMIT` commits nothing more, heard from or not, so
no edit and no checkpoint waits for it any longer. -/
theorem owing_writer_loses {s : Leases} {w : Writer} {t now : Nat} (hw : w ∈ s.writers)
    (owes : w.owes = some t) (late : t + OWED_LIMIT ≤ now) (conn : Nat) :
    (s.expire now).writes w.client conn = false := by
  apply writes_false_of_absent
  intro x hx hc
  unfold expire at hx
  rw [removeAll_writers] at hx
  have hx := List.mem_filter.1 hx
  by_cases stays : w ∈ (s.overdue now).writers
  · have : w.client ∈ (((s.overdue now).writers.filter (isOut · now)).map (·.client)) :=
      List.mem_map_of_mem (List.mem_filter.2 ⟨stays, by simp [isOut, owes, late]⟩)
    have no := hx.2
    simp only [hc] at no
    simp_all
  · have kept := hx.1
    unfold overdue at stays kept
    split at stays
    · rename_i h _ _ _ _
      split at stays
      · rw [remove_writers] at stays
        have same : w.client = h := by
          by_cases e : w.client = h
          · exact e
          · exact absurd (List.mem_filter.2 ⟨hw, by simp [e]⟩) stays
        simp_all [remove_writers]
      · exact stays hw
    · exact stays hw

/-- When a recall answers that nobody holds the whole lease any more, the holder it found can
no longer commit. -/
theorem recall_none_holder_out {s : Leases} (inv : Inv s) {h now : Nat} (hw : s.whole = some h)
    (none_ : (s.recall now).2 = none) (conn : Nat) : (s.recall now).1.writes h conn = false := by
  have i1 := inv_expire inv now
  cases hwh : (s.expire now).whole with
  | none =>
    have hr : (s.recall now).1 = { s.expire now with otherAt := some now } := by
      simp [recall, hwh]
    rw [hr]
    exact writes_false_of_absent (expire_holder_gone hw hwh) conn
  | some h' =>
    have e := expire_whole_some hwh
    rw [hw] at e; cases e
    cases hf : (s.expire now).find h with
    | none =>
      exfalso
      obtain ⟨_, w, hw1, hw2⟩ := i1 h hwh
      unfold find at hf
      rw [List.find?_eq_none] at hf
      exact absurd (hf w hw1) (by simp [hw2])
    | some w =>
      by_cases hlt : now < ((s.expire now).markRecalled now).limitOf w
      · simp [recall, hwh, hf, hlt] at none_
      · have hr : (s.recall now).1 =
            { ((s.expire now).markRecalled now).remove h now with otherAt := some now } := by
          simp [recall, hwh, hf, hlt]
        rw [hr]
        exact remove_writes h conn now

/-- A holder silent for the grace is passed over at the next recall. -/
theorem recall_silent_none {s : Leases} {h now : Nat} {w : Writer}
    (hw : (s.expire now).whole = some h) (hf : (s.expire now).find h = some w)
    (quiet : w.seen + GRACE ≤ now) : (s.recall now).2 = none := by
  have : ¬ now < ((s.expire now).markRecalled now).limitOf w := by
    unfold limitOf
    split <;> omega
  simp [recall, hw, hf, this]

/-- A holder that spoke within the grace and is within its deadline keeps the whole lease:
the caller waits. -/
theorem recall_live_holder {s : Leases} {h now : Nat} {w : Writer}
    (hw : (s.expire now).whole = some h) (hf : (s.expire now).find h = some w)
    (live : now < ((s.expire now).markRecalled now).limitOf w) :
    (s.recall now).2 = some (((s.expire now).markRecalled now).limitOf w) ∧
      (s.recall now).1.whole = some h := by
  simp [recall, hw, hf, live, markRecalled_whole]

/-- The deadline of a recall never lies more than `SHIP_LIMIT` after it. -/
def DeadlineInv (s : Leases) : Prop := ∀ r d, s.recallDeadline = some (r, d) → d ≤ r + SHIP_LIMIT

/-- After `conflicts` lets a commit through, no delegation of anyone else is left at or above a
directory it changes, nor at or below one it moves or removes. -/
theorem conflicts_clear {s s' : Leases} {cl : Option Nat} {parent : Nat → Option Nat}
    {fuel : Nat} {dirs subs : List Nat} {now : Nat}
    (h : s.conflicts cl parent fuel dirs subs now = (s', false)) :
    ∀ d ∈ s'.delegs, d.dir ∉ s.wanted cl parent fuel dirs subs := by
  intro d hd hin
  unfold conflicts recallDelegs at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hs, hwait⟩ := h
  subst hs
  simp only [List.mem_map] at hd
  obtain ⟨d0, hd0, e⟩ := hd
  rw [removeAll_delegs] at hd0
  obtain ⟨hd0m, hkeep⟩ := List.mem_filter.1 hd0
  have hdir : d0.dir = d.dir := by rw [← e]; split <;> rfl
  have live : d0 ∈ (s.expire now).delegs.filter
      (fun x => (s.wanted cl parent fuel dirs subs).contains x.dir) :=
    List.mem_filter.2 ⟨hd0m, by rw [hdir]; simpa using hin⟩
  have notWaiting := List.any_eq_false.1 hwait d0 live
  have isSilent : (s.expire now).silent d0.holder now = true := by simpa using notWaiting
  have gone : ((((s.expire now).delegs.filter (fun x => (s.wanted cl parent fuel dirs subs).contains x.dir)).filter
      (fun x => (s.expire now).silent x.holder now)).map (·.holder)).contains d0.holder = true := by
    simp only [List.contains_iff_mem, List.mem_map]
    exact ⟨d0, List.mem_filter.2 ⟨live, isSilent⟩, rfl⟩
  rw [gone] at hkeep
  cases hkeep

/-- A snapshot goes ahead only once every writer asked to flush has answered or lost its place. -/
theorem unflushed_none_all_answered {s : Leases} {f now : Nat}
    (h : (s.unflushed f now).2 = none) :
    ∀ w ∈ (s.unflushed f now).1.writers, f ≤ w.asked → f ≤ w.flushed := by
  intro w hw hasked
  unfold unflushed at h hw
  simp only at h hw
  rw [removeAll_writers] at hw
  obtain ⟨hm, hkeep⟩ := List.mem_filter.1 hw
  apply Decidable.byContradiction
  intro hlt
  have owing : w ∈ (s.expire now).writers.filter (fun w => f ≤ w.asked && w.flushed < f) :=
    List.mem_filter.2 ⟨hm, by simp [hasked]; omega⟩
  by_cases quiet : w.seen + GRACE ≤ now
  · have : ((((s.expire now).writers.filter (fun w => f ≤ w.asked && w.flushed < f)).filter
        (fun w => w.seen + GRACE ≤ now)).map (·.client)).contains w.client = true := by
      simp only [List.contains_iff_mem, List.mem_map]
      exact ⟨w, List.mem_filter.2 ⟨owing, by simpa using quiet⟩, rfl⟩
    rw [this] at hkeep
    cases hkeep
  · have mem : w.seen + GRACE ∈ (((s.expire now).writers.filter (fun w => f ≤ w.asked && w.flushed < f)).filter
        (fun w => now < w.seen + GRACE)).map (·.seen + GRACE) :=
      List.mem_map.2 ⟨w, List.mem_filter.2 ⟨owing, by simp; omega⟩, rfl⟩
    rw [List.min?_eq_none_iff] at h
    rw [h] at mem
    cases mem

end Leases
end FileSystem.Lease
