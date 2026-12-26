import FileSystem.Api

/-!
`Request::Replace` (`src/server/conn.rs`), what `file-system replace` sends: a rename over a file that
goes ahead only while the entry there is still the inode, with the ctime, that the editor asked
the version of. The check and the rename are one commit, under the disk lock, so nothing comes
between them.

Not modelled: the client, which ships what its mount kept back before it asks, and has the
kernel hold writes to both files during the rename; `tests/edits.rs` covers those. What other
mounts hold back is `Hold.lean`.
-/

namespace FileSystem.Replace

/-- The check: the entry `name` of `dir` is inode `ino` with ctime `ctime`. -/
def unchanged (t : Table) (dir : Ino) (name : Name) (ino ctime : Nat) : Bool :=
  match t.dir dir with
  | .ok es => lookup es name == some ino && (t.get ino).map (·.ctime) == some ctime
  | .error _ => false

/-- The ops the commit makes, or ECANCELED. -/
def ops (t : Table) (parent : Ino) (name : Name) (newParent : Ino) (newName : Name)
    (ino ctime : Nat) : Except Nat (List Op) :=
  match t.dir newParent with
  | .error e => .error e
  | .ok _ =>
    if unchanged t newParent newName ino ctime then .ok [.rename parent name newParent newName]
    else .error Errno.ECANCELED

/-- A replace that goes ahead replaces the very file the editor asked the version of, as it was
then but for its atime: whatever other mounts, the API and deletes committed in between, none of
it touched that file or its name. -/
theorem replaces_what_was_read {a b : Head} (r : Reach a b) (inv : Table.CtimeLe a.table a.seq)
    {parent newParent ino ctime : Nat} {name newName : Name} {n : Inode} {made : List Op}
    (read : a.table.get ino = some n) (version : n.ctime = ctime)
    (h : ops b.table parent name newParent newName ino ctime = .ok made) :
    made = [.rename parent name newParent newName] ∧
      (∃ es, b.table.dir newParent = .ok es ∧ lookup es newName = some ino) ∧
      (b.table.get ino).map Inode.sansAtime = some n.sansAtime := by
  unfold ops at h
  split at h
  · cases h
  · rename_i es hes
    split at h
    · rename_i hu
      simp only [Except.ok.injEq] at h
      simp only [unchanged, hes, Bool.and_eq_true, beq_iff_eq] at hu
      refine ⟨h.symm, ⟨es, hes, hu.1⟩, ?_⟩
      cases hb : b.table.get ino with
      | none => simp [hb] at hu
      | some n' =>
        simp only [hb, Option.map_some, Option.some.injEq] at hu ⊢
        exact same_ctime_same_inode r inv read hb (hu.2.trans version.symm)
    · cases h

/-- And one of a file nobody changed is not refused. -/
theorem unchanged_goes_ahead (t : Table) (parent newParent ino : Nat) (name newName : Name)
    (es : List (Name × Ino)) (n : Inode) (hd : t.dir newParent = .ok es)
    (he : lookup es newName = some ino) (hn : t.get ino = some n) :
    ops t parent name newParent newName ino n.ctime = .ok [.rename parent name newParent newName] := by
  simp [ops, unchanged, hd, he, hn]

end FileSystem.Replace
