import FileSystem.Api
import FileSystem.Plain

/-!
The ops each file API call commits (`src/server/admin.rs`: `parent_ops`, `file_ops`,
`upload_ops`, `append_ops`, and the builders in `rename_file`, `chmod_file`, `delete_file`),
and how a refusal becomes an HTTP status (`From<Refusal> for ApiError`). Executable; the replay
runs it. uid, gid and mtimes are left out.
-/

namespace FileSystem.Admin

/-- `From<Refusal> for ApiError` (admin.rs:173). -/
def status (errno : Nat) : Nat :=
  if errno = Errno.ENOENT then 404
  else if errno = Errno.EACCES ∨ errno = Errno.EROFS then 403
  else if errno = Errno.EBUSY ∨ errno = Errno.EEXIST ∨ errno = Errno.ENOTEMPTY then 409
  else if errno = Errno.E2BIG then 413
  else if errno = Errno.EAGAIN ∨ errno = Errno.ESTALE then 503
  else if errno = Errno.EIO then 500
  else 400

/-- The mode of a file the caller names none for: of read and write (`DEFAULT_FILE_MODE`) what the
disk's root has. -/
def defaultFileMode (t : Table) : Nat := 438 &&& ((t.get rootIno).map (·.mode)).getD 0

/-- `parent_ops`: creates for the missing directories of `names`, each taking its parent's
mode, numbered from `nextIno`. Returns the ops, the last directory, whether it is new, and the
next free number. -/
def parentOps (t : Table) (names : List Name) : Except Nat (List Op × Ino × Bool × Nat × Nat) := do
  let root ← match t.get rootIno with | some n => pure n | none => throw Errno.ENOENT
  names.foldlM (fun (acc : List Op × Ino × Bool × Nat × Nat) name => do
    let (ops, ino, isNew, next, mode) := acc
    let found ← if isNew then pure none else do
      let es ← t.dir ino
      pure (lookup es name)
    match found with
    | some i =>
      let m ← match t.get i with | some n => pure n.mode | none => throw Errno.ENOENT
      pure (ops, i, false, next, m)
    | none => pure (ops ++ [.create ino name next .dir mode none], next, true, next + 1, mode))
    ([], rootIno, false, t.nextIno, root.mode)

/-- `file_ops`: the creates that make the file at `names`, its inode, and its size when it
exists already. -/
def fileOps (t : Table) (names : List Name) (mode : Option Nat) :
    Except Nat (List Op × Ino × Option Nat) := do
  let some name := names.getLast? | throw Errno.EISDIR
  let (ops, parent, isNew, next, _) ← parentOps t names.dropLast
  let found ← if isNew then pure none else do
    let es ← t.dir parent
    pure (lookup es name)
  match found with
  | some i =>
    match t.get i with
    | some n =>
      match n.kind with
      | .file => pure (ops, i, some n.data.length)
      | .dir => throw Errno.EISDIR
      | .symlink => throw Errno.EINVAL
    | none => throw Errno.ENOENT
  | none => pure (ops ++ [.create parent name next .file (mode.getD (defaultFileMode t)) none], next, none)

def uploadOps (t : Table) (names : List Name) (mode : Option Nat) (data : List Nat) :
    Except Nat (List Op) := do
  let (ops, ino, existing) ← fileOps t names mode
  let ops := if existing.isSome then ops ++ [.setattr ino mode (some 0) none] else ops
  pure (ops ++ [.write ino 0 data])

def appendOps (t : Table) (names : List Name) (create : Bool) (data : List Nat) :
    Except Nat (List Op × Nat) := do
  let (ops, ino, size) ← fileOps t names none
  let size ← match size with
    | some s => pure s
    | none => if create then pure 0 else throw Errno.ENOENT
  pure (if data.isEmpty then ops else ops ++ [.write ino size data], size + data.length)

def chmodOps (t : Table) (names : List Name) (mode : Nat) : Except Nat (List Op) := do
  let ino ← t.resolve names
  pure [.setattr ino (some mode) none none]

def deleteOps (t : Table) (names : List Name) : Except Nat (List Op) := do
  let some name := names.getLast? | throw Errno.EINVAL
  let parent ← t.resolve names.dropLast
  pure [.unlink parent name]

def renameOps (t : Table) (src dst : List Name) : Except Nat (List Op) := do
  let some name := src.getLast? | throw Errno.EINVAL
  let some newName := dst.getLast? | throw Errno.EINVAL
  let (ops, newParent, _, _, _) ← parentOps t dst.dropLast
  let parent ← t.resolve src.dropLast
  pure (ops ++ [.rename parent name newParent newName])

/-- `in_the_way`: whether something is at `names`, or above it and no directory. -/
def inTheWay (t : Table) (names : List Name) : Bool :=
  (List.range names.length).any fun i =>
    match t.resolve (names.take (i + 1)) with
    | .ok ino => i + 1 == names.length || !t.isDir ino
    | .error _ => false

/-- A rename with `"replace": false`. -/
def renameApartOps (t : Table) (src dst : List Name) : Except Nat (List Op) := do
  if src.isEmpty || dst.isEmpty then throw Errno.EINVAL
  if src != dst then
    let moved ← t.resolve src
    let emptyDir := match t.resolve dst >>= t.dir with
      | .ok entries => entries.isEmpty
      | .error _ => false
    if inTheWay t dst && !(t.isDir moved && emptyDir) then throw Errno.EEXIST
  renameOps t src dst

/-- Keys a plain disk's mirror wants in a `file://` bucket for `t`: every file and symlink,
not hidden by `exclude` (plain.rs:1161; a `file://` bucket keeps no `dir/` markers). -/
def wantedKeys (t : Table) (exclude : List Plain.Key) : List String :=
  let rec walk (fuel : Nat) (dir : Ino) (pre : List Name) : List String :=
    match fuel with
    | 0 => []
    | fuel + 1 =>
      match t.dir dir with
      | .error _ => []
      | .ok es => es.flatMap (fun (name, ino) =>
          let names := pre ++ [name]
          let key := joinSlash names
          if Plain.hidden exclude key then []
          else match t.get ino with
            | some n =>
              match n.kind with
              | .dir => walk fuel ino names
              | _ => [String.ofList key]
            | none => [])
  walk 64 rootIno []

end FileSystem.Admin
