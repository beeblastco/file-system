import FileSystem.Table

/-!
Lemmas about the inode table: every change a record makes leaves an inode as it was but for its
atime, removes it, or stamps it with the record's time. Everything the file API's `if_version`
and the commit clock rely on follows from that.
-/

namespace FileSystem
namespace Table

/-- `t'` differs from `t` only in atimes and in inodes that are gone or carry `time` as their
ctime. -/
def Stamped (t t' : Table) (time : Nat) : Prop :=
  ∀ j, (t'.get j).map Inode.sansAtime = (t.get j).map Inode.sansAtime ∨
    ∀ m, t'.get j = some m → m.ctime = time

/-- An inode whose content (`sansAtime`) another option holds is there, with the same ctime. -/
theorem sansAtime_some {o : Option Inode} {m : Inode}
    (h : some m.sansAtime = o.map Inode.sansAtime) : ∃ m1, o = some m1 ∧ m1.ctime = m.ctime := by
  cases o with
  | none => cases h
  | some m1 =>
    simp only [Option.map_some, Option.some.injEq] at h
    exact ⟨m1, rfl, by have := congrArg Inode.ctime h; simpa [Inode.sansAtime] using this.symm⟩

theorem stamped_refl (t : Table) (time : Nat) : Stamped t t time :=
  fun _ => Or.inl rfl

theorem stamped_trans {t t1 t2 : Table} {time : Nat} (h1 : Stamped t t1 time)
    (h2 : Stamped t1 t2 time) : Stamped t t2 time := by
  intro j
  rcases h2 j with e2 | s2
  · rcases h1 j with e1 | s1
    · exact Or.inl (e2.trans e1)
    · refine Or.inr (fun m hm => ?_)
      rw [hm] at e2
      obtain ⟨m1, h1, c1⟩ := sansAtime_some e2
      rw [← c1]; exact s1 m1 h1
  · exact Or.inr s2

theorem stamped_put (t : Table) (i : Ino) (n : Inode) (time : Nat) :
    Stamped t (t.put i n time) time := by
  intro j
  by_cases h : j = i
  · right
    intro m hm
    simp [put, h] at hm
    rw [← hm]
  · left
    simp [put, h]

/-- A read's atime move changes no inode's content: `if_version` and the clock never see it. -/
theorem accessed_sansAtime (t : Table) (i : Ino) (a j : Nat) :
    ((t.accessed i a).get j).map Inode.sansAtime = (t.get j).map Inode.sansAtime := by
  unfold accessed
  split
  · rfl
  · rename_i n hn
    by_cases h : j = i
    · subst h; simp [hn, Inode.sansAtime]
    · simp [h]

theorem stamped_accessed (t : Table) (i : Ino) (a time : Nat) :
    Stamped t (t.accessed i a) time :=
  fun j => Or.inl (accessed_sansAtime t i a j)

theorem stamped_erase (t : Table) (i : Ino) (time : Nat) : Stamped t (t.erase i) time := by
  intro j
  by_cases h : j = i
  · right
    intro m hm
    simp [erase, h] at hm
  · left
    simp [erase, h]

theorem stamped_next (t : Table) (k time : Nat) : Stamped t { t with nextIno := k } time :=
  fun _ => Or.inl rfl

theorem stamped_dropLink (t : Table) (i : Ino) (time : Nat) :
    Stamped t (t.dropLink i time) time := by
  unfold dropLink
  split
  · split
    · exact stamped_put _ _ _ _
    · exact stamped_erase _ _ _
  · exact stamped_erase _ _ _

theorem stamped_entriesMut {t t' : Table} {i : Ino} {f : List (Name × Ino) → List (Name × Ino)}
    {time : Nat} (h : t.entriesMut i f time = .ok t') : Stamped t t' time := by
  unfold entriesMut at h
  split at h
  · cases h
  · split at h
    · cases h
      exact stamped_put _ _ _ _
    · cases h

theorem stamped_replaceStep {t t1 : Table} {d : Bool} {r : Option Ino} {time : Nat}
    (h : t.replaceStep d r time = .ok t1) : Stamped t t1 time := by
  unfold replaceStep at h
  split at h
  · cases h; exact stamped_refl _ _
  · split at h
    · split at h
      · cases h; exact stamped_dropLink _ _ _
      · cases h
    · cases h
    · cases h
    · cases h; exact stamped_dropLink _ _ _

theorem stamped_renameFinish (t : Table) (m p time : Nat) :
    Stamped t (t.renameFinish m p time) time := by
  unfold renameFinish
  split
  · exact stamped_put _ _ _ _
  · exact stamped_refl _ _

theorem stamped_create {t t' : Table} {p : Ino} {n : Name} {i : Ino} {k : Kind} {m : Nat}
    {tg : Option (List Char)} {time : Nat} (h : t.create p n i k m tg time = .ok t') :
    Stamped t t' time := by
  unfold create at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · dsimp only at h
            split at h
            · cases h
            · rename_i h2
              cases h
              exact stamped_trans (stamped_put _ _ _ _)
                (stamped_trans (stamped_entriesMut h2) (stamped_next _ _ _))

theorem stamped_link {t t' : Table} {p : Ino} {n : Name} {i : Ino} {time : Nat}
    (h : t.link p n i time = .ok t') : Stamped t t' time := by
  unfold link at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · exact stamped_trans (stamped_put _ _ _ _) (stamped_entriesMut h)

theorem stamped_rename {t t' : Table} {p : Ino} {n : Name} {np : Ino} {nn : Name} {time : Nat}
    (h : t.rename p n np nn time = .ok t') : Stamped t t' time := by
  unfold rename at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h; exact stamped_refl _ _
          · split at h
            · cases h
            · split at h
              · cases h
              · rename_i h1
                split at h
                · cases h
                · rename_i h2
                  split at h
                  · cases h
                  · rename_i h3
                    cases h
                    exact stamped_trans (stamped_replaceStep h1)
                      (stamped_trans (stamped_entriesMut h2)
                        (stamped_trans (stamped_entriesMut h3) (stamped_renameFinish _ _ _ _)))

theorem stamped_setattr {t t' : Table} {i : Ino} {m s a : Option Nat} {time : Nat}
    (h : t.setattr i m s a time = .ok t') : Stamped t t' time := by
  unfold setattr at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; exact stamped_put _ _ _ _

theorem stamped_unlink {t t' : Table} {p : Ino} {n : Name} {time : Nat}
    (h : t.unlink p n time = .ok t') : Stamped t t' time := by
  unfold unlink at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i h1
          cases h
          exact stamped_trans (stamped_entriesMut h1) (stamped_dropLink _ _ _)

theorem stamped_write {t t' : Table} {i o : Nat} {d : List Nat} {time : Nat}
    (h : t.write i o d time = .ok t') : Stamped t t' time := by
  unfold write at h
  split at h
  · cases h
  · split at h
    · cases h
      exact stamped_put _ _ _ _
    · cases h
    · cases h

/-- `Except` bind, as a rewriting rule. -/
theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem stamped_applyOp {t t' : Table} {op : Op} {time : Nat}
    (h : t.applyOp op time = .ok t') : Stamped t t' time := by
  cases op with
  | create => exact stamped_create h
  | link => exact stamped_link h
  | rename => exact stamped_rename h
  | setattr => exact stamped_setattr h
  | accessed =>
    cases h
    exact stamped_accessed _ _ _ _
  | unlink => exact stamped_unlink h
  | write => exact stamped_write h
  | reserve =>
    cases h
    exact stamped_next _ _ _

theorem stamped_applyOps {t t' : Table} {ops : List Op} {time : Nat}
    (h : t.applyOps ops time = .ok t') : Stamped t t' time := by
  induction ops generalizing t with
  | nil =>
    cases h
    exact stamped_refl _ _
  | cons op rest ih =>
    unfold applyOps at h
    simp only [List.foldlM] at h
    obtain ⟨t1, h1, h⟩ := bind_ok h
    exact stamped_trans (stamped_applyOp h1) (ih h)

theorem stamped_restore (cur snap : Table) (time : Nat) :
    Stamped cur (restoreFrom cur snap time) time := by
  intro j
  simp only [restoreFrom]
  split
  · rename_i n hn
    split
    · rename_i heq
      exact Or.inl (by simp only [heq])
    · right
      intro m hm
      cases hm
      rfl
  · right
    intro m hm
    cases hm

/-- Every ctime in the table is at most `seq`. -/
def CtimeLe (t : Table) (seq : Nat) : Prop :=
  ∀ j m, t.get j = some m → m.ctime ≤ seq

theorem ctimeLe_step {t t' : Table} {seq : Nat} (inv : CtimeLe t seq)
    (h : Stamped t t' (seq + 1)) : CtimeLe t' (seq + 1) := by
  intro j m hm
  rcases h j with e | s
  · rw [hm] at e
    obtain ⟨m1, h1, c1⟩ := sansAtime_some e
    rw [← c1]
    exact Nat.le_succ_of_le (inv j m1 h1)
  · exact Nat.le_of_eq (s m hm)

theorem ctimeLe_mono {t : Table} {a b : Nat} (inv : CtimeLe t a) (h : a ≤ b) : CtimeLe t b :=
  fun j m hm => Nat.le_trans (inv j m hm) h

end Table

/-- A disk's table and its seq: the head that commits, restores and other records move. -/
structure Head where
  table : Table
  seq : Nat

/-- One record. A commit that the table refuses changes nothing and is not a record; a
snapshot, a snapshot delete or plain bookkeeping is a record that leaves the tree alone. -/
inductive Step : Head → Head → Prop
  | commit (h : Head) (ops : List Op) (t' : Table)
      (ok : h.table.applyOps ops (h.seq + 1) = .ok t') : Step h ⟨t', h.seq + 1⟩
  | restore (h : Head) (snap : Table) : Step h ⟨Table.restoreFrom h.table snap (h.seq + 1), h.seq + 1⟩
  | record (h : Head) : Step h ⟨h.table, h.seq + 1⟩

/-- Any number of records. -/
inductive Reach : Head → Head → Prop
  | refl (h : Head) : Reach h h
  | step {a b c : Head} : Step a b → Reach b c → Reach a c

theorem step_stamped {a b : Head} (s : Step a b) : b.seq = a.seq + 1 ∧ Table.Stamped a.table b.table b.seq := by
  cases s with
  | commit _ _ ok => exact ⟨rfl, Table.stamped_applyOps ok⟩
  | restore => exact ⟨rfl, Table.stamped_restore _ _ _⟩
  | record => exact ⟨rfl, Table.stamped_refl _ _⟩

theorem reach_ctimeLe {a b : Head} (r : Reach a b) (inv : Table.CtimeLe a.table a.seq) :
    Table.CtimeLe b.table b.seq ∧ a.seq ≤ b.seq := by
  induction r with
  | refl => exact ⟨inv, Nat.le_refl _⟩
  | step s _ ih =>
    obtain ⟨hseq, hst⟩ := step_stamped s
    have inv' := Table.ctimeLe_step inv (hseq ▸ hst)
    obtain ⟨i2, l2⟩ := ih (hseq ▸ inv')
    exact ⟨i2, by omega⟩

/-- The heart of `if_version`: an inode that has the same ctime later is the same inode value
but for its atime, so nothing but reads touched it in between. -/
theorem same_ctime_same_inode {a b : Head} (r : Reach a b) (inv : Table.CtimeLe a.table a.seq)
    {x : Ino} {n n' : Inode} (hn : a.table.get x = some n) (hn' : b.table.get x = some n')
    (hc : n'.ctime = n.ctime) : n'.sansAtime = n.sansAtime := by
  have key : ∀ {c d : Head}, Reach c d → Table.CtimeLe c.table c.seq → a.seq ≤ c.seq →
      ((c.table.get x).map Inode.sansAtime = some n.sansAtime ∨
        ∀ m, c.table.get x = some m → a.seq < m.ctime) →
      ((d.table.get x).map Inode.sansAtime = some n.sansAtime ∨
        ∀ m, d.table.get x = some m → a.seq < m.ctime) := by
    intro c d rc
    induction rc with
    | refl => intro _ _ q; exact q
    | step s _ ih =>
      intro ic lc q
      obtain ⟨hseq, hst⟩ := step_stamped s
      apply ih (hseq ▸ Table.ctimeLe_step ic (hseq ▸ hst)) (by omega)
      rename_i c' e _ _
      rcases hst x with same | stamped
      · rcases q with q | q
        · exact Or.inl (same.trans q)
        · right
          intro m hm
          rw [hm] at same
          obtain ⟨m1, h1, c1⟩ := Table.sansAtime_some same
          rw [← c1]; exact q m1 h1
      · right
        intro m hm
        have := stamped m hm
        omega
  have hle := inv x n hn
  rcases key r inv (Nat.le_refl _) (Or.inl (by rw [hn]; rfl)) with e | big
  · rw [hn'] at e; exact Option.some.inj e
  · have := big n' hn'
    omega

end FileSystem
