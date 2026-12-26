import FileSystem.TableProofs

/-!
The file API of `src/server/admin.rs`: how a path becomes names, how a file's version is read,
and the `if_version` check `commit_if` makes under the disk lock.
-/

namespace FileSystem

/-- Splits on `/`, as Rust's `str::split('/')` does: `a//b` gives `a`, ``, `b`. -/
def splitSlash : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c = '/' then [] :: splitSlash cs
    else match splitSlash cs with
      | w :: ws => (c :: w) :: ws
      | [] => [[c]]

/-- Joins names with `/`, as a plain disk builds an object key (plain.rs:1179). -/
def joinSlash : List (List Char) → List Char
  | [] => []
  | [n] => n
  | n :: ns => n ++ '/' :: joinSlash ns

/-- Checks every name, keeping them in order. -/
def checkAll : List Name → Except Nat (List Name)
  | [] => .ok []
  | n :: ns =>
    match checkName n with
    | .error e => .error e
    | .ok () =>
      match checkAll ns with
      | .error e => .error e
      | .ok rest => .ok (n :: rest)

/-- `components` (admin.rs:903): empty parts are skipped, every other part must be a name. -/
def components (path : List Char) : Except Nat (List Name) :=
  checkAll ((splitSlash path).filter (fun part => !part.isEmpty))

/-- A file's version before F2 was fixed: the ctime alone of whatever `names` resolves to. -/
def versionCtimeOnly (t : Table) (names : List Name) : Option Nat :=
  match t.resolve names with
  | .ok i => (t.get i).map (·.ctime)
  | .error _ => none

/-- A file's version as the code reads it (admin.rs `version`): `<inode>-<ctime>`. -/
def version (t : Table) (names : List Name) : Option (Ino × Nat) :=
  match t.resolve names with
  | .ok i => (t.get i).map (fun n => (i, n.ctime))
  | .error _ => none

theorem checkName_ok {n : Name} (h : checkName n = .ok ()) :
    n ≠ [] ∧ n ≠ ['.'] ∧ n ≠ ['.', '.'] ∧ n.contains '/' = false ∧
      n.contains (Char.ofNat 0) = false ∧ utf8Len n ≤ 255 := by
  unfold checkName at h
  split at h
  · cases h
  · rename_i hbad
    split at h
    · cases h
    · rename_i hlen
      simp only [Bool.or_eq_true, not_or] at hbad
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hbad
      refine ⟨?_, ?_, ?_, ?_, ?_, by omega⟩
      · intro e; subst e; exact h1 rfl
      · intro e; subst e; exact h2 rfl
      · intro e; subst e; exact h3 rfl
      · simpa using h4
      · simpa using h5

theorem checkAll_ok {ns rest : List Name} (h : checkAll ns = .ok rest) :
    rest = ns ∧ ∀ n ∈ ns, checkName n = .ok () := by
  induction ns generalizing rest with
  | nil => cases h; exact ⟨rfl, fun _ hn => by cases hn⟩
  | cons n ns ih =>
    unfold checkAll at h
    split at h
    · cases h
    · rename_i hn
      split at h
      · cases h
      · rename_i r hr
        cases h
        obtain ⟨e, all⟩ := ih hr
        refine ⟨by rw [e], ?_⟩
        intro m hm
        cases hm with
        | head => exact hn
        | tail _ hm => exact all m hm

/-- Every name a path gives the API is a real name: never empty, `.` or `..`, with no `/`
or NUL, at most 255 bytes. -/
theorem components_safe {path : List Char} {names : List Name} (h : components path = .ok names) :
    ∀ n ∈ names, n ≠ [] ∧ n ≠ ['.'] ∧ n ≠ ['.', '.'] ∧ n.contains '/' = false ∧
      n.contains (Char.ofNat 0) = false ∧ utf8Len n ≤ 255 := by
  intro n hn
  obtain ⟨e, all⟩ := checkAll_ok h
  rw [e] at hn
  exact checkName_ok (all n hn)

theorem splitSlash_append {n rest : List Char} (hn : '/' ∉ n) :
    splitSlash (n ++ rest) =
      match splitSlash rest with
      | w :: ws => (n ++ w) :: ws
      | [] => [n] := by
  induction n with
  | nil =>
    simp only [List.nil_append]
    cases h : splitSlash rest with
    | nil => cases rest with
      | nil => simp [splitSlash] at h
      | cons c cs =>
        unfold splitSlash at h
        split at h
        · cases h
        · split at h <;> cases h
    | cons w ws => rfl
  | cons c cs ih =>
    have hc : c ≠ '/' := fun e => hn (e ▸ List.mem_cons_self)
    have hcs : '/' ∉ cs := fun m => hn (List.mem_cons_of_mem _ m)
    simp only [List.cons_append, splitSlash, hc, if_false]
    rw [ih hcs]
    cases splitSlash rest <;> rfl

theorem splitSlash_single {n : List Char} (hn : '/' ∉ n) : splitSlash n = [n] := by
  have := splitSlash_append (rest := []) hn
  simp only [List.append_nil] at this
  rw [this]
  simp [splitSlash]

/-- A plain disk's object key splits back into the names it was made of, so a key built from
names the API accepts stays below the disk's prefix. -/
theorem split_join {names : List Name} (hne : names ≠ []) (h : ∀ n ∈ names, '/' ∉ n) :
    splitSlash (joinSlash names) = names := by
  induction names with
  | nil => exact absurd rfl hne
  | cons n ns ih =>
    cases ns with
    | nil => exact splitSlash_single (h n List.mem_cons_self)
    | cons m ms =>
      have hn : '/' ∉ n := h n List.mem_cons_self
      have rest := ih (List.cons_ne_nil _ _) (fun k hk => h k (List.mem_cons_of_mem _ hk))
      show splitSlash (n ++ '/' :: joinSlash (m :: ms)) = n :: m :: ms
      rw [splitSlash_append hn]
      simp only [splitSlash, if_true, rest, List.append_nil]

/-- Names the API accepts have no `/` in them. -/
theorem components_no_slash {path : List Char} {names : List Name} (h : components path = .ok names) :
    ∀ n ∈ names, '/' ∉ n := by
  intro n hn hmem
  have := (components_safe h n hn).2.2.2.1
  simp [List.contains_iff_mem] at this
  exact this hmem

/-- The key a plain disk writes for an accepted path names exactly the path's names, none of
them `.`, `..` or empty: it cannot climb out of the disk's prefix. -/
theorem api_path_stays_inside {path : List Char} {names : List Name}
    (h : components path = .ok names) (hne : names ≠ []) :
    splitSlash (joinSlash names) = names ∧ ∀ n ∈ names, n ≠ [] ∧ n ≠ ['.'] ∧ n ≠ ['.', '.'] :=
  ⟨split_join hne (components_no_slash h),
   fun n hn => ⟨(components_safe h n hn).1, (components_safe h n hn).2.1,
                 (components_safe h n hn).2.2.1⟩⟩

/-- A table that differs from another only in atimes lists the same entries everywhere. -/
theorem dir_sansAtime {t t' : Table}
    (h : ∀ j, (t'.get j).map Inode.sansAtime = (t.get j).map Inode.sansAtime) :
    t'.dir = t.dir := by
  funext j
  have hj := h j
  unfold Table.dir
  cases e1 : t'.get j <;> cases e2 : t.get j <;> simp only [e1, e2, Option.map] at hj ⊢
  · cases hj
  · cases hj
  · rename_i n' n
    have hk := congrArg Inode.kind (Option.some.inj hj)
    have he := congrArg Inode.entries (Option.some.inj hj)
    simp only [Inode.sansAtime] at hk he
    rw [hk, he]

/-- A read (`Op::Accessed`) keeps the version of every path: `if_version` never refuses a write
because someone read the file. -/
theorem accessed_keeps_version (t : Table) (i : Ino) (a : Nat) (names : List Name) :
    version (t.accessed i a) names = version t names := by
  have h := Table.accessed_sansAtime t i a
  have hr : (t.accessed i a).resolve names = t.resolve names := by
    unfold Table.resolve
    rw [dir_sansAtime h]
  unfold version
  rw [hr]
  split
  · rename_i x _
    have hx := h x
    cases e1 : (t.accessed i a).get x <;> cases e2 : t.get x <;>
      simp only [e1, e2, Option.map] at hx ⊢
    · cases hx
    · cases hx
    · have := congrArg Inode.ctime (Option.some.inj hx)
      simp only [Inode.sansAtime] at this
      rw [this]
  · rfl

/-- `if_version` as the code checks it: a write it lets through reaches the inode that was
read, unchanged since but for its atime. -/
theorem if_version_sound {a b : Head} (r : Reach a b) (inv : Table.CtimeLe a.table a.seq)
    {names : List Name} {v : Ino × Nat} (read : version a.table names = some v)
    (now : version b.table names = some v) :
    ∃ x, a.table.resolve names = .ok x ∧ b.table.resolve names = .ok x ∧
      (b.table.get x).map Inode.sansAtime = (a.table.get x).map Inode.sansAtime := by
  unfold version at read now
  split at read
  · rename_i x hx
    split at now
    · rename_i y hy
      cases ha : a.table.get x with
      | none => simp [ha] at read
      | some n =>
        cases hb : b.table.get y with
        | none => simp [hb] at now
        | some n' =>
          simp only [ha, hb, Option.map_some, Option.some.injEq] at read now
          rw [← now] at read
          simp only [Prod.mk.injEq] at read
          obtain ⟨e1, e2⟩ := read
          subst e1
          refine ⟨x, hx, hy, ?_⟩
          rw [hb, ha]
          simp only [Option.map_some]
          rw [same_ctime_same_inode r inv ha hb e2.symm]
    · cases now
  · cases read

/-- The ctime-only `if_version` of before F2, where the path still names the inode that was
read: that inode is unchanged. It did not promise the path names the same inode. -/
theorem if_version_ctime_only_same_inode {a b : Head} (r : Reach a b)
    (inv : Table.CtimeLe a.table a.seq) {names : List Name} {x : Ino} {v : Nat}
    (ra : a.table.resolve names = .ok x) (rb : b.table.resolve names = .ok x)
    (read : versionCtimeOnly a.table names = some v) (now : versionCtimeOnly b.table names = some v) :
    (b.table.get x).map Inode.sansAtime = (a.table.get x).map Inode.sansAtime := by
  unfold versionCtimeOnly at read now
  rw [ra] at read
  rw [rb] at now
  cases ha : a.table.get x with
  | none => simp [ha] at read
  | some n =>
    cases hb : b.table.get x with
    | none => simp [hb] at now
    | some n' =>
      simp only [ha, hb, Option.map_some, Option.some.injEq] at read now
      simp only [Option.map_some]
      rw [same_ctime_same_inode r inv ha hb (now.trans read.symm)]

end FileSystem
