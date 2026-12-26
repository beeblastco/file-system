/-!
Extended attributes (`Op::SetXattr`, `Op::RemoveXattr`, `Table::set_xattr` in
`src/server/table.rs`). They ride the commit path every other op rides: the server takes commits
one at a time, applies a commit's ops in order, all or nothing, and logs only the commits it
applied; recovery replays the log over the checkpoint. One inode's attributes are a list of
`(name, value)`; `create` and `replace` are setxattr's `XATTR_CREATE` and `XATTR_REPLACE`.

Not modelled: the size limits (a refusal like any other), other inodes, the mount's cache (it
drops an inode's attributes whenever a pull brings the inode).
-/

namespace FileSystem.Xattr

abbrev Attrs := List (Nat × Nat)

inductive Op where
  | set (name value : Nat) (create replace : Bool)
  | remove (name : Nat)
  deriving DecidableEq, Repr

def get (a : Attrs) (n : Nat) : Option Nat := (a.find? (·.1 = n)).map (·.2)

def put (a : Attrs) (n : Nat) : Option Nat → Attrs
  | some v => a.filter (·.1 ≠ n) ++ [(n, v)]
  | none => a.filter (·.1 ≠ n)

/-- One op: EEXIST, ENODATA as `none`. -/
def step (a : Attrs) : Op → Option Attrs
  | .set n v create replace =>
    if create && (get a n).isSome then none
    else if replace && (get a n).isNone then none
    else some (put a n (some v))
  | .remove n => if (get a n).isNone then none else some (put a n none)

/-- A commit: every op in order, or nothing. -/
def commit (a : Attrs) (ops : List Op) : Option Attrs := ops.foldlM step a

/-- The server takes `commits` in order; a refused commit changes nothing. -/
def serve (a : Attrs) : List (List Op) → Attrs
  | [] => a
  | c :: cs => serve ((commit a c).getD a) cs

/-- What the log holds: the commits the server applied, in the order it took them. -/
def logged (a : Attrs) : List (List Op) → List (List Op)
  | [] => []
  | c :: cs =>
    match commit a c with
    | some b => c :: logged b cs
    | none => logged a cs

/-- Recovery: the logged commits replayed over the state they started from. -/
def replay (a : Attrs) (log : List (List Op)) : Attrs :=
  log.foldl (fun s c => (commit s c).getD s) a

/-- Replaying the log gives exactly the attributes the server answered with. -/
theorem replay_logged (a : Attrs) (cs : List (List Op)) : replay a (logged a cs) = serve a cs := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih =>
    unfold logged serve
    cases h : commit a c with
    | some b =>
      simp only [replay, List.foldl_cons, h, Option.getD_some]
      exact ih b
    | none => simpa [Option.getD_none] using ih a

/-- A crash keeps a prefix of the log; its replay is what the server held after some prefix of
the commits it took. -/
theorem replay_prefix (a : Attrs) (cs : List (List Op)) (k : Nat) :
    ∃ j, replay a ((logged a cs).take k) = serve a (cs.take j) := by
  induction cs generalizing a k with
  | nil => exact ⟨0, by simp [logged, replay, serve]⟩
  | cons c cs ih =>
    unfold logged
    cases h : commit a c with
    | some b =>
      cases k with
      | zero => exact ⟨0, by simp [replay, serve]⟩
      | succ k =>
        obtain ⟨j, hj⟩ := ih b k
        refine ⟨j + 1, ?_⟩
        simp only [List.take_succ_cons, replay, List.foldl_cons, h, Option.getD_some, serve]
        exact hj
    | none =>
      obtain ⟨j, hj⟩ := ih a k
      refine ⟨j + 1, ?_⟩
      simp only [hj, List.take_succ_cons, serve, h, Option.getD_none]

/-- A refused commit changes nothing, whatever ops before the refused one did. -/
theorem refused_changes_nothing (a : Attrs) (c : List Op) (cs : List (List Op))
    (h : commit a c = none) : serve a (c :: cs) = serve a cs := by
  simp [serve, h]

theorem get_put_same (a : Attrs) (n v : Nat) : get (put a n (some v)) n = some v := by
  induction a with
  | nil => simp [get, put]
  | cons x xs ih =>
    by_cases hx : x.1 = n
    · simpa [get, put, List.filter_cons, hx] using ih
    · simpa [get, put, List.filter_cons, hx] using ih

/-- Two mounts create the same name with `XATTR_CREATE`: the one the server takes first sets
it, the other is refused, in either order. -/
theorem create_once (a : Attrs) (n v w : Nat) (h : get a n = none) :
    get (serve a [[.set n v true false], [.set n w true false]]) n = some v := by
  simp [serve, commit, step, h, get_put_same]

end FileSystem.Xattr
