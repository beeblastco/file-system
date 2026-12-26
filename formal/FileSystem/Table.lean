/-!
The inode table of one disk, as `src/server/table.rs` changes it. Executable: the replay runs it.

Abstractions, all named in `README.md`:
- Time is logical. A record's time is its seq, so a ctime is the seq of the record that last
  changed the inode. The real clock is `max(now, clock + 1)` (disk.rs:1168): strictly increasing
  within a run, which is all the seq stands for. Replay binds each seq to the real nanoseconds.
- File bytes are a list, not extents; plain bookkeeping (`objects`, `uploads`, `source`) and mtimes
  are left out here (`Plain.lean` models the bucket side).
- uid and gid are not tracked.
- atime is kept: a read moves it (`accessed`) without stamping the ctime, as relatime does.
-/

namespace FileSystem

abbrev Ino := Nat
/-- A name is its characters, so the kernel can evaluate checks on it. -/
abbrev Name := List Char

def rootIno : Ino := 1

-- Linux errno values the server answers with (libc).
namespace Errno
def EPERM : Nat := 1
def ENOENT : Nat := 2
def EIO : Nat := 5
def E2BIG : Nat := 7
def EAGAIN : Nat := 11
def EACCES : Nat := 13
def EBUSY : Nat := 16
def EEXIST : Nat := 17
def ENOTDIR : Nat := 20
def EISDIR : Nat := 21
def EINVAL : Nat := 22
def EROFS : Nat := 30
def ENAMETOOLONG : Nat := 36
def ENOTEMPTY : Nat := 39
def EPROTO : Nat := 71
def ESTALE : Nat := 116
def ECANCELED : Nat := 125
def EKEYEXPIRED : Nat := 127
end Errno

instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error x, .error y =>
    if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok _, .error _ => isFalse (by intro e; cases e)
  | .error _, .ok _ => isFalse (by intro e; cases e)

inductive Kind where
  | dir
  | file
  | symlink
  deriving DecidableEq, Repr, Inhabited

/-- One inode. `entries` and `parent` are a directory's, `data` a file's, `target` a symlink's. -/
structure Inode where
  kind : Kind
  entries : List (Name × Ino)
  parent : Ino
  data : List Nat
  target : List Char
  mode : Nat
  nlink : Nat
  atime : Nat
  ctime : Nat
  deriving DecidableEq, Repr, Inhabited

/-- An inode as `if_version` and a reader of its content see it: everything but the atime. -/
def Inode.sansAtime (n : Inode) : Inode := { n with atime := 0 }

/-- All inodes of a disk, as a map, and the next inode number the server hands out. -/
structure Table where
  get : Ino → Option Inode
  nextIno : Nat

/-- A change to a disk (`proto::Op` plus `LogOp::Reserve`). Write data is carried inline. -/
inductive Op where
  | create (parent : Ino) (name : Name) (ino : Ino) (kind : Kind) (mode : Nat)
      (target : Option (List Char))
  | link (parent : Ino) (name : Name) (ino : Ino)
  | rename (parent : Ino) (name : Name) (newParent : Ino) (newName : Name)
  | setattr (ino : Ino) (mode : Option Nat) (size : Option Nat) (atime : Option Nat)
  | accessed (ino : Ino) (atime : Nat)
  | unlink (parent : Ino) (name : Name)
  | write (ino : Ino) (offset : Nat) (data : List Nat)
  | reserve (first count : Nat)
  deriving Repr, Inhabited

namespace Table

/-- Replaces inode `i`, stamping it with `time`: every change the table makes goes through here. -/
def put (t : Table) (i : Ino) (n : Inode) (time : Nat) : Table :=
  { t with get := fun j => if j = i then some { n with ctime := time } else t.get j }

def erase (t : Table) (i : Ino) : Table :=
  { t with get := fun j => if j = i then none else t.get j }

/-- An empty disk: only the root directory (`Table::fresh`). -/
def fresh (mode : Nat) (time : Nat) : Table :=
  { get := fun j =>
      if j = rootIno then
        some { kind := .dir, entries := [], parent := rootIno, data := [], target := [],
               mode := mode % 4096, nlink := 1, atime := time, ctime := time }
      else none
    nextIno := rootIno + 1 }

end Table

def lookup (es : List (Name × Ino)) (n : Name) : Option Ino :=
  (es.find? (fun e => e.1 == n)).map (·.2)

def insertEntry (es : List (Name × Ino)) (n : Name) (i : Ino) : List (Name × Ino) :=
  (n, i) :: es.filter (fun e => e.1 != n)

def removeEntry (es : List (Name × Ino)) (n : Name) : List (Name × Ino) :=
  es.filter (fun e => e.1 != n)

/-- Bytes of a name in UTF-8. -/
def utf8Len (n : List Char) : Nat :=
  n.foldl (fun acc c => acc + c.utf8Size) 0

/-- `table::check_name`: no empty name, `.`, `..`, `/` or NUL, at most 255 bytes. -/
def checkName (n : Name) : Except Nat Unit :=
  if n.isEmpty || n == ['.'] || n == ['.', '.'] || n.contains '/' || n.contains (Char.ofNat 0) then
    .error Errno.EINVAL
  else if utf8Len n > 255 then .error Errno.ENAMETOOLONG
  else .ok ()

namespace Table

def dir (t : Table) (i : Ino) : Except Nat (List (Name × Ino)) :=
  match t.get i with
  | some n => if n.kind = .dir then .ok n.entries else .error Errno.ENOTDIR
  | none => .error Errno.ENOENT

def isDir (t : Table) (i : Ino) : Bool :=
  match t.get i with
  | some n => n.kind == .dir
  | none => false

/-- The directory above directory `i`; none for the root and for anything else. -/
def parentOf (t : Table) (i : Ino) : Option Ino :=
  match t.get i with
  | some n => if n.kind = .dir ∧ n.parent ≠ i then some n.parent else none
  | none => none

/-- `Table::is_inside`, with a fuel bound in place of the loop (a table has no cycles). -/
def isInside (t : Table) (i anc : Ino) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if i = anc then true
    else match t.parentOf i with
      | some p => t.isInside p anc fuel
      | none => false

def depthFuel : Nat := 4096

/-- `entries_mut`: changes a directory's entries and stamps it. -/
def entriesMut (t : Table) (i : Ino) (f : List (Name × Ino) → List (Name × Ino)) (time : Nat) :
    Except Nat Table :=
  match t.get i with
  | none => .error Errno.ENOENT
  | some n =>
    if n.kind = .dir then .ok (t.put i { n with entries := f n.entries } time)
    else .error Errno.ENOTDIR

/-- `drop_link`: one link less, and the inode goes with its last. -/
def dropLink (t : Table) (i : Ino) (time : Nat) : Table :=
  match t.get i with
  | some n => if n.nlink > 1 then t.put i { n with nlink := n.nlink - 1 } time else t.erase i
  | none => t.erase i

def bodyFor (kind : Kind) (target : Option (List Char)) : Except Nat (List Char) :=
  match kind, target with
  | .dir, none => .ok []
  | .file, none => .ok []
  | .symlink, some tg =>
    if !tg.isEmpty && utf8Len tg ≤ 4095 then .ok tg else .error Errno.EINVAL
  | _, _ => .error Errno.EINVAL

def create (t : Table) (parent : Ino) (name : Name) (ino : Ino) (kind : Kind) (mode : Nat)
    (target : Option (List Char)) (time : Nat) : Except Nat Table :=
  match checkName name with
  | .error e => .error e
  | .ok () =>
  match t.dir parent with
  | .error e => .error e
  | .ok es =>
  if (lookup es name).isSome then .error Errno.EEXIST else
  if ino ≤ rootIno ∨ (t.get ino).isSome then .error Errno.EEXIST else
  match bodyFor kind target with
  | .error e => .error e
  | .ok tg =>
  let n : Inode := { kind := kind, entries := [], parent := parent, data := [], target := tg,
                     mode := mode % 4096, nlink := 1, atime := time, ctime := time }
  match (t.put ino n time).entriesMut parent (fun es => insertEntry es name ino) time with
  | .error e => .error e
  | .ok t2 => .ok { t2 with nextIno := max t2.nextIno (ino + 1) }

def link (t : Table) (parent : Ino) (name : Name) (ino : Ino) (time : Nat) :
    Except Nat Table :=
  match checkName name with
  | .error e => .error e
  | .ok () =>
  match t.dir parent with
  | .error e => .error e
  | .ok es =>
  if (lookup es name).isSome then .error Errno.EEXIST else
  match t.get ino with
  | none => .error Errno.ENOENT
  | some n =>
    if n.kind = .dir then .error Errno.EPERM
    else (t.put ino { n with nlink := n.nlink + 1 } time).entriesMut parent
      (fun es => insertEntry es name ino) time

/-- The check `rename` makes on what it replaces, in the order of table.rs:653, and the link
it then drops. -/
def replaceStep (t : Table) (movedIsDir : Bool) (replaced : Option Ino) (time : Nat) :
    Except Nat Table :=
  match replaced with
  | none => .ok t
  | some r =>
    match movedIsDir, t.dir r with
    | true, .ok es => if es.isEmpty then .ok (t.dropLink r time) else .error Errno.ENOTEMPTY
    | true, .error _ => .error Errno.ENOTDIR
    | false, .ok _ => .error Errno.EISDIR
    | false, .error _ => .ok (t.dropLink r time)

/-- Stamps the moved inode and points a moved directory at its new parent. -/
def renameFinish (t : Table) (moved newParent : Ino) (time : Nat) : Table :=
  match t.get moved with
  | some n => t.put moved { n with parent := if n.kind = .dir then newParent else n.parent } time
  | none => t

def rename (t : Table) (parent : Ino) (name : Name) (newParent : Ino) (newName : Name)
    (time : Nat) : Except Nat Table :=
  match checkName newName with
  | .error e => .error e
  | .ok () =>
  match t.dir parent with
  | .error e => .error e
  | .ok es =>
  match lookup es name with
  | none => .error Errno.ENOENT
  | some moved =>
  match t.dir newParent with
  | .error e => .error e
  | .ok nes =>
  if lookup nes newName = some moved then .ok t else
  if t.isDir moved && t.isInside newParent moved depthFuel then .error Errno.EINVAL else
  match t.replaceStep (t.isDir moved) (lookup nes newName) time with
  | .error e => .error e
  | .ok t1 =>
  match t1.entriesMut parent (fun es => removeEntry es name) time with
  | .error e => .error e
  | .ok t2 =>
  match t2.entriesMut newParent (fun es => insertEntry es newName moved) time with
  | .error e => .error e
  | .ok t3 => .ok (t3.renameFinish moved newParent time)

def setSize (d : List Nat) (n : Nat) : List Nat :=
  if n ≤ d.length then d.take n else d ++ List.replicate (n - d.length) 0

/-- The inode after a size change, or why there is none to make. -/
def resized (n : Inode) : Option Nat → Except Nat Inode
  | none => .ok n
  | some s =>
    match n.kind with
    | .file => .ok { n with data := setSize n.data s }
    | .dir => .error Errno.EISDIR
    | .symlink => .error Errno.EINVAL

def setattr (t : Table) (ino : Ino) (mode : Option Nat) (size : Option Nat) (atime : Option Nat)
    (time : Nat) : Except Nat Table :=
  match t.get ino with
  | none => .error Errno.ENOENT
  | some n =>
    match resized n size with
    | .error e => .error e
    | .ok n1 => .ok (t.put ino { n1 with mode := (mode.map (· % 4096)).getD n1.mode,
                                         atime := atime.getD n1.atime } time)

/-- `Op::Accessed`: a read moves the atime forward, leaves the ctime as it is and skips an inode
that is gone. -/
def accessed (t : Table) (ino : Ino) (atime : Nat) : Table :=
  match t.get ino with
  | none => t
  | some n => { t with get := fun j => if j = ino then some { n with atime := max n.atime atime }
                                       else t.get j }

/-- True for a directory with entries. -/
def nonEmptyDir (t : Table) (i : Ino) : Bool :=
  match t.dir i with
  | .ok ces => !ces.isEmpty
  | .error _ => false

def unlink (t : Table) (parent : Ino) (name : Name) (time : Nat) : Except Nat Table :=
  match t.dir parent with
  | .error e => .error e
  | .ok es =>
  match lookup es name with
  | none => .error Errno.ENOENT
  | some ino =>
  if t.nonEmptyDir ino then .error Errno.ENOTEMPTY
  else
  match t.entriesMut parent (fun es => removeEntry es name) time with
  | .error e => .error e
  | .ok t1 => .ok (t1.dropLink ino time)

def writeAt (d : List Nat) (off : Nat) (bs : List Nat) : List Nat :=
  let padded := d ++ List.replicate (off - d.length) 0
  padded.take off ++ bs ++ padded.drop (off + bs.length)

def write (t : Table) (ino : Ino) (off : Nat) (bs : List Nat) (time : Nat) :
    Except Nat Table :=
  match t.get ino with
  | none => .error Errno.ENOENT
  | some n =>
    match n.kind with
    | .file => .ok (t.put ino { n with data := writeAt n.data off bs } time)
    | .dir => .error Errno.EISDIR
    | .symlink => .error Errno.EINVAL

def applyOp (t : Table) (op : Op) (time : Nat) : Except Nat Table :=
  match op with
  | .create p n i k m tg => t.create p n i k m tg time
  | .link p n i => t.link p n i time
  | .rename p n np nn => t.rename p n np nn time
  | .setattr i m s a => t.setattr i m s a time
  | .accessed i a => .ok (t.accessed i a)
  | .unlink p n => t.unlink p n time
  | .write i o d => t.write i o d time
  | .reserve first count => .ok { t with nextIno := max t.nextIno (first + count) }

/-- Ops of one commit, in order, all or nothing. -/
def applyOps (t : Table) (ops : List Op) (time : Nat) : Except Nat Table :=
  ops.foldlM (fun acc op => acc.applyOp op time) t

/-- Walks `names` down from the root without following symlinks (`Table::resolve`). -/
def resolve (t : Table) : List Name → Except Nat Ino
  | [] => .ok rootIno
  | names => names.foldlM (fun ino n => do
      let es ← t.dir ino
      match lookup es n with
      | some i => pure i
      | none => throw Errno.ENOENT) rootIno

/-- What a restore puts in place of `cur`: the snapshot `snap`, every inode that differs from
`cur` stamped with `time` (`next_table` + `Table::stamp_changed`). -/
def restoreFrom (cur snap : Table) (time : Nat) : Table :=
  { get := fun j =>
      match snap.get j with
      | some n => if cur.get j = some n then some n else some { n with ctime := time }
      | none => none
    nextIno := max snap.nextIno cur.nextIno }

end Table

/-- `number_creates`: a `Create` with inode 0 gets the next free number, and so does a
`Reserve` with `first` 0. Returns the numbered ops and the numbers given to creates. -/
def numberCreates : List Op → Nat → List Op × List Ino
  | [], _ => ([], [])
  | .create p n i k m tg :: rest, next =>
    let i' := if i = 0 then next else i
    let (ops, made) := numberCreates rest (max next (i' + 1))
    (.create p n i' k m tg :: ops, if i = 0 then next :: made else made)
  | .reserve first count :: rest, next =>
    let f := if first = 0 then next else first
    let (ops, made) := numberCreates rest (max next (f + count))
    (.reserve f count :: ops, made)
  | op :: rest, next =>
    let (ops, made) := numberCreates rest next
    (op :: ops, made)

end FileSystem
