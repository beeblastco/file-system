import FileSystem.TableProofs

/-!
A mount token confined to a directory (`Claims::root`, `src/server/conn.rs`). The server checks
every op of such a session against `inside`: the directories at or below the root, and the files
a directory there names (`Table::inside`, which follows a directory's parent and a file's
`links`). A read, a listing or a lookup names one inode and is answered only when it is inside.
The parent of the root is not, so `..` at the root reaches nothing.

`inside` is taken as a predicate closed under names: a name in a directory inside names an
inode inside. `Table::inside` is that by construction; the Rust tests check it.
-/

namespace FileSystem.Confine

/-- The check `confine` makes in `conn.rs` before an op of a confined session is committed. -/
def opInside (inside : Ino → Bool) : Op → Bool
  | .create p _ _ _ _ _ => inside p
  | .link p _ i => inside p && inside i
  | .rename p _ np _ => inside p && inside np
  | .setattr i _ _ _ => inside i
  | .accessed i _ => inside i
  | .unlink p _ => inside p
  | .write i _ _ => inside i
  | .reserve _ _ => true

/-- `t'` differs from `t` only at inodes where `S` holds. -/
def Within (t t' : Table) (S : Ino → Prop) : Prop :=
  ∀ j, t'.get j ≠ t.get j → S j

/-- A name in a directory inside names an inode inside. -/
def Closed (t : Table) (inside : Ino → Bool) : Prop :=
  ∀ p es n i, inside p = true → t.dir p = .ok es → lookup es n = some i → inside i = true

theorem within_refl (t : Table) (S : Ino → Prop) : Within t t S := fun _ h => absurd rfl h

theorem within_trans {t t1 t2 : Table} {S : Ino → Prop} (h1 : Within t t1 S)
    (h2 : Within t1 t2 S) : Within t t2 S := by
  intro j hj
  by_cases e : t2.get j = t1.get j
  · exact h1 j (by rw [← e]; exact hj)
  · exact h2 j e

theorem within_mono {t t' : Table} {S T : Ino → Prop} (h : Within t t' S) (hst : ∀ j, S j → T j) :
    Within t t' T := fun j hj => hst j (h j hj)

theorem within_put (t : Table) (i : Ino) (n : Inode) (time : Nat) :
    Within t (t.put i n time) (· = i) := by
  intro j hj
  by_cases h : j = i
  · exact h
  · exact absurd (by simp [Table.put, h]) hj

theorem within_erase (t : Table) (i : Ino) : Within t (t.erase i) (· = i) := by
  intro j hj
  by_cases h : j = i
  · exact h
  · exact absurd (by simp [Table.erase, h]) hj

theorem within_next (t : Table) (k : Nat) (S : Ino → Prop) :
    Within t { t with nextIno := k } S := fun _ h => absurd rfl h

theorem within_entriesMut {t t' : Table} {i : Ino} {f : List (Name × Ino) → List (Name × Ino)}
    {time : Nat} (h : t.entriesMut i f time = .ok t') : Within t t' (· = i) := by
  unfold Table.entriesMut at h
  split at h
  · cases h
  · split at h
    · cases h; exact within_put _ _ _ _
    · cases h

theorem within_dropLink (t : Table) (i time : Nat) : Within t (t.dropLink i time) (· = i) := by
  unfold Table.dropLink
  split
  · split
    · exact within_put _ _ _ _
    · exact within_erase _ _
  · exact within_erase _ _

theorem within_accessed (t : Table) (i a : Nat) : Within t (t.accessed i a) (· = i) := by
  intro j hj
  by_cases h : j = i
  · exact h
  · unfold Table.accessed at hj
    split at hj
    · exact absurd rfl hj
    · exact absurd (by simp [h]) hj

/-- An op of a confined session the server lets through changes only inodes inside the root,
and makes new ones. -/
theorem confined_op_stays_inside {t t' : Table} {inside : Ino → Bool} (closed : Closed t inside)
    {op : Op} {time : Nat} (checked : opInside inside op = true)
    (ok : t.applyOp op time = .ok t') :
    Within t t' (fun j => inside j = true ∨ t.get j = none) := by
  cases op with
  | create p n i k m tg =>
    simp only [opInside] at checked
    simp only [Table.applyOp, Table.create] at ok
    split at ok; · cases ok
    split at ok; · cases ok
    split at ok; · cases ok
    split at ok
    · cases ok
    · rename_i fresh
      split at ok; · cases ok
      split at ok
      · cases ok
      · rename_i h2
        cases ok
        refine within_trans (within_mono (within_put _ _ _ _) ?_)
          (within_trans (within_mono (within_entriesMut h2) ?_) (within_next _ _ _))
        · intro j hj; subst hj; right
          simp only [not_or] at fresh
          cases e : t.get j with
          | none => rfl
          | some _ => exact absurd (by simp [e]) fresh.2
        · intro j hj; subst hj; exact Or.inl checked
  | link p n i =>
    simp only [opInside, Bool.and_eq_true] at checked
    simp only [Table.applyOp, Table.link] at ok
    split at ok; · cases ok
    split at ok; · cases ok
    split at ok; · cases ok
    split at ok; · cases ok
    split at ok; · cases ok
    exact within_trans (within_mono (within_put _ _ _ _) (fun j hj => by subst hj; exact Or.inl checked.2))
      (within_mono (within_entriesMut ok) (fun j hj => by subst hj; exact Or.inl checked.1))
  | rename p n np nn =>
    simp only [opInside, Bool.and_eq_true] at checked
    simp only [Table.applyOp, Table.rename] at ok
    split at ok; · cases ok
    split at ok; · cases ok
    rename_i es hes
    split at ok; · cases ok
    rename_i moved hmoved
    split at ok; · cases ok
    rename_i nes hnes
    have movedIn := closed p es n moved checked.1 hes hmoved
    split at ok
    · cases ok; exact within_refl _ _
    split at ok; · cases ok
    split at ok; · cases ok
    rename_i t1 h1
    split at ok; · cases ok
    rename_i t2 h2
    split at ok; · cases ok
    rename_i t3 h3
    cases ok
    have step1 : Within t t1 (fun j => inside j = true ∨ t.get j = none) := by
      unfold Table.replaceStep at h1
      split at h1
      · cases h1; exact within_refl _ _
      · rename_i r hr
        have rIn := closed np nes nn r checked.2 hnes hr
        have drop : ∀ t1', t1' = t.dropLink r time →
            Within t t1' (fun j => inside j = true ∨ t.get j = none) := by
          intro t1' e; subst e
          exact within_mono (within_dropLink _ _ _) (fun j hj => by subst hj; exact Or.inl rIn)
        split at h1
        · split at h1
          · cases h1; exact drop _ rfl
          · cases h1
        · cases h1
        · cases h1
        · cases h1; exact drop _ rfl
    have finish : Within t3 (t3.renameFinish moved np time)
        (fun j => inside j = true ∨ t.get j = none) := by
      unfold Table.renameFinish
      split
      · exact within_mono (within_put _ _ _ _) (fun j hj => by subst hj; exact Or.inl movedIn)
      · exact within_refl _ _
    exact within_trans step1 (within_trans
      (within_mono (within_entriesMut h2) (fun j hj => by subst hj; exact Or.inl checked.1))
      (within_trans
        (within_mono (within_entriesMut h3) (fun j hj => by subst hj; exact Or.inl checked.2))
        finish))
  | setattr i m s a =>
    simp only [opInside] at checked
    simp only [Table.applyOp, Table.setattr] at ok
    split at ok; · cases ok
    split at ok; · cases ok
    cases ok
    exact within_mono (within_put _ _ _ _) (fun j hj => by subst hj; exact Or.inl checked)
  | accessed i a =>
    simp only [opInside] at checked
    simp only [Table.applyOp] at ok
    cases ok
    exact within_mono (within_accessed _ _ _) (fun j hj => by subst hj; exact Or.inl checked)
  | unlink p n =>
    simp only [opInside] at checked
    simp only [Table.applyOp, Table.unlink] at ok
    split at ok; · cases ok
    rename_i es hes
    split at ok; · cases ok
    rename_i i hi
    have iIn := closed p es n i checked hes hi
    split at ok; · cases ok
    split at ok; · cases ok
    rename_i t1 h1
    cases ok
    exact within_trans
      (within_mono (within_entriesMut h1) (fun j hj => by subst hj; exact Or.inl checked))
      (within_mono (within_dropLink _ _ _) (fun j hj => by subst hj; exact Or.inl iIn))
  | write i o d =>
    simp only [opInside] at checked
    simp only [Table.applyOp, Table.write] at ok
    split at ok; · cases ok
    split at ok
    · cases ok
      exact within_mono (within_put _ _ _ _) (fun j hj => by subst hj; exact Or.inl checked)
    · cases ok
    · cases ok
  | reserve first count =>
    simp only [Table.applyOp] at ok
    cases ok
    exact within_next _ _ _

end FileSystem.Confine
