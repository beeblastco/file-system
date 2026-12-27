import Lean.Data.Json
import FileSystem.Admin
import FileSystem.Snapshot
import FileSystem.Token
import FileSystem.Replace
import FileSystem.Hold
import FileSystem.Numbers
import FileSystem.Import
import FileSystem.Listing
import FileSystem.Absent
import FileSystem.Fence
import FileSystem.Purge
import FileSystem.Switch

/-!
`lake exe file-system-replay [--fault <name>]... <trace.jsonl>...` runs the model over steps the real
server answered (`tests/formal_replay.rs`) and prints every place they disagree.

Times are bound, not predicted: the model numbers records by seq, and the first answer that
shows a seq's time binds it. Later answers must show the same time, and times must rise with
seq on each disk: that is the commit clock checked on the real binary.

Faults (`--fault`) run a broken variant of the model, several the code as it was before a
finding was fixed; `scripts/replay.sh` requires
each to disagree with the recording somewhere.
-/

open Lean FileSystem

structure Faults where
  revocationLe : Bool := false
  noExcludeCheck : Bool := false
  oldExcludeCheck : Bool := false
  ctimeOnlyVersion : Bool := false
  noRestoreStamp : Bool := false
  noIfVersion : Bool := false
  storeOnlyRecovery : Bool := false
  /-- `Request::Replace` renames without the check. -/
  noReplaceCheck : Bool := false
  /-- A rename with `"replace": false` replaces. -/
  replacesAnyway : Bool := false
  /-- `Request::Replace` checks the version and waits for no other mount. -/
  noHold : Bool := false
  twoRecordRestore : Bool := false
  labelsIgnored : Bool := false
  accessedStamps : Bool := false
  /-- A restarted server goes on with the number after the ones its log knows. -/
  numbersReused : Bool := false
  /-- The variants of `Import.Broken`. -/
  imports : Import.Broken := {}
  /-- A create lists again on top of a listing that was cut short. -/
  listsOnTop : Bool := false
  /-- The object `prefix/` is a file. -/
  rootIsFile : Bool := false
  excludeIgnored : Bool := false
  /-- Every 403 is "not there". -/
  deniedIsAbsent : Bool := false
  /-- The listing that tells what a 403 means goes on from the key itself. -/
  offsetTooFar : Bool := false
  /-- The variants of `Fence.Broken`. -/
  fence : Fence.Broken := {}
  /-- The variants of `Purge.Broken`. -/
  purge : Purge.Broken := {}
  /-- A switch to `ack: store` is answered with nothing put in the store. -/
  switchPutsNothing : Bool := false
  /-- A commit under `ack: store` is answered from the data dir. -/
  storeIsLocal : Bool := false

structure DiskM where
  table : Table
  seq : Nat
  snaps : List (String × Table)
  exclude : Option (List (List FileSystem.Name))
  /-- The exclude list as the server answers it. -/
  excludeKeys : List String
  label : Option String
  cut : Nat
  times : List (Nat × Nat)
  acked : Nat
  /-- The mounts that write, and the edit of `edited` by mount `editor` that holds them. -/
  hold : Hold.State := {}
  editor : Nat := 0
  edited : Nat := 0
  /-- The holder of the whole lease gave it up. One that is only silent loses its place. -/
  released : Bool := false
  history : List (Nat × Table)
  restarted : Bool
  /-- Its runs and the mark, with a record for each seq. -/
  numbers : Numbers.State
  /-- The ranges `[first, end)` set aside, each with the mount that asked. -/
  pools : List (String × Nat × Nat) := []

/-- A disk that imports a bucket. Keys are relative to the prefix, so "" is the object `prefix/`. -/
structure ImportM where
  /-- Every object of the bucket. -/
  bucket : List (String × List Nat) := []
  made : Listing.Disk := Listing.new
  /-- A create was asked for before: also one whose listing failed or was cut off made the disk. -/
  asked : Bool := false
  /-- The files of the listing. -/
  files : List (String × Import.File) := []
  /-- The files removed on the disk: nothing reads their objects any more. -/
  gone : List String := []
  /-- What the copier found changed: it does not ask again before the server starts anew. -/
  failed : List String := []
  /-- The files that the latest round of the copier left out. -/
  leftOut : List String := []
  complete : Bool := false
  deleting : Bool := false
  deleted : Option Nat := none

structure ConnM where
  disk : String
  write : Bool
  /-- Its number among the mounts of `DiskM.hold`. -/
  mount : Nat
  token : Token.Conn

structure St where
  faults : Faults
  scenario : String
  step : Nat
  disks : List (String × DiskM)
  conns : List (String × ConnM)
  imports : List (String × ImportM) := []
  /-- The disk of the scenario `fence`, whose file `a` is 97. -/
  fenced : Option Fence.Disk := none
  /-- The same disk as `Purge.lean` has it, one state for all disks of the id. -/
  purged : Purge.State := {}
  /-- What the server calls the identities of `purged`, latest first. -/
  identities : List String := []
  /-- The disk of the scenario `switch`. -/
  switched : Switch.State := {}
  problems : Array String
  checks : Nat

abbrev M := StateM St

def problem (msg : String) : M Unit :=
  modify fun s => { s with problems := s.problems.push s!"{s.scenario} step {s.step}: {msg}" }

def expect {α : Type} [BEq α] [ToString α] (what : String) (model observed : α) : M Unit := do
  modify fun s => { s with checks := s.checks + 1 }
  if model != observed then problem s!"{what}: model {model}, server {observed}"

def getDisk (id : String) : M (Option DiskM) := do
  return (← get).disks.lookup id

def setDisk (id : String) (d : DiskM) : M Unit :=
  modify fun s => { s with disks := (id, d) :: s.disks.filter (·.1 != id) }

/-- Binds `seq` to the time the server showed, or checks it against the binding. -/
def bindTime (id : String) (seq : Nat) (ns : Nat) : M Unit := do
  let some d ← getDisk id | return
  match d.times.lookup seq with
  | some t => expect s!"time of seq {seq}" t ns
  | none =>
    for (s', t') in d.times do
      modify fun st => { st with checks := st.checks + 1 }
      if (s' < seq && !(t' < ns)) || (s' > seq && !(t' > ns)) then
        problem s!"clock: seq {s'} has time {t'} but seq {seq} has time {ns}"
    setDisk id { d with times := (seq, ns) :: d.times }

def names (s : String) : List Char := s.toList
def bytes (s : String) : List Nat := s.toUTF8.toList.map (·.toNat)

def str (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""
def nat (j : Json) (k : String) : Nat := (j.getObjValAs? Nat k).toOption.getD 0
def optStr (j : Json) (k : String) : Option String := (j.getObjValAs? String k).toOption
def field (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null

/-- A version string, `<inode>-<ctime>`, as its two numbers. -/
def parseVersion (v : String) : Option (Nat × Nat) :=
  match v.splitOn "-" with
  | [ino, ns] => do return (← ino.toNat?, ← ns.toNat?)
  | _ => none

/-- The version the server sent, in the header or the JSON answer. -/
def versionOf (answer : Json) : Option (Nat × Nat) :=
  match optStr answer "version" with
  | some v => parseVersion v
  | none => (optStr (field answer "json") "version").bind parseVersion

/-- `INO_STEP` and `INO_POOL` (disk.rs). -/
def INO_STEP : Nat := 2 ^ 28
def INO_POOL : Nat := 2 ^ 16

/-- The record of table `t`, the next of the disk. -/
def DiskM.append (d : DiskM) (t : Table) : DiskM :=
  { d with table := t, seq := d.seq + 1, history := (d.seq + 1, t) :: d.history,
           numbers := Numbers.step (INO_STEP - 1) d.numbers (.commit (t.nextIno - d.table.nextIno)) }

/-- `check_inos` (disk.rs): a mount may pick a number of a range set aside for it; one in use is left to
the table. -/
def checkInos (d : DiskM) (mount : String) (ops : List Op) : Except Nat Unit :=
  let pooled (i : Ino) := d.pools.any fun (whose, first, last) => whose == mount && first ≤ i && i < last
  if ops.any (fun op => match op with
      | .create _ _ i _ _ _ => i > rootIno && (d.table.get i).isNone && !pooled i
      | _ => false) then .error Errno.EINVAL
  else .ok ()

/-- Commits `ops` as the next record of a disk, the way `Disk::apply` does for the API or for
`mount`: the plain exclude check first, then the ops. -/
def commitOps (id : String) (raw : List Op) (mount : Option String := none) :
    M (Except Nat (Nat × List Ino)) := do
  let st ← get
  let some d ← getDisk id | return .error Errno.ENOENT
  if let some mount := mount then
    if let .error e := checkInos d mount raw then return .error e
  let (numbered, created) := numberCreates raw d.table.nextIno
  let numbered := if !st.faults.accessedStamps then numbered else numbered.map fun
    | .accessed i a => .setattr i none none (some a)
    | op => op
  let checked : Except Nat Unit := match d.exclude with
    | none => .ok ()
    | some pre =>
      if st.faults.noExcludeCheck || pre.isEmpty then .ok ()
      else if st.faults.oldExcludeCheck then Plain.checkBefore d.table raw pre
      else Plain.checkNamespace d.table raw pre
  match checked with
  | .error e => return .error e
  | .ok () =>
    match d.table.applyOps numbered (d.seq + 1) with
    | .error e => return .error e
    | .ok t =>
      let asked := numbered.filterMap fun
        | .reserve first count => some (mount.getD "", first, first + count)
        | _ => none
      setDisk id { d.append t with pools := asked ++ d.pools }
      return .ok (d.seq + 1, created)

def parseOp (j : Json) : Option Op := do
  if let .ok c := j.getObjVal? "create" then
    let kind := match str c "kind" with | "Dir" => Kind.dir | "Symlink" => Kind.symlink | _ => Kind.file
    let target := (optStr c "target").map names
    return .create (nat c "parent") (names (str c "name")) (nat c "ino") kind (nat c "mode") target
  if let .ok c := j.getObjVal? "write" then
    return .write (nat c "ino") (nat c "offset") (bytes (str c "data"))
  if let .ok c := j.getObjVal? "rename" then
    return .rename (nat c "parent") (names (str c "name")) (nat c "new_parent") (names (str c "new_name"))
  if let .ok c := j.getObjVal? "unlink" then
    return .unlink (nat c "parent") (names (str c "name"))
  if let .ok c := j.getObjVal? "link" then
    return .link (nat c "parent") (names (str c "name")) (nat c "ino")
  if let .ok c := j.getObjVal? "setattr" then
    return .setattr (nat c "ino") (c.getObjValAs? Nat "mode").toOption (c.getObjValAs? Nat "size").toOption
      (c.getObjValAs? Nat "atime").toOption
  if let .ok c := j.getObjVal? "accessed" then
    return .accessed (nat c "ino") (nat c "atime")
  if j == Json.str "numbers" then return .reserve 0 INO_POOL
  none

/-- An API write through `commit_if`: the `if_version` check, then the ops, then the answer. -/
def apiWrite (id : String) (path : String) (ifVersion : Option String) (answer : Json)
    (build : Table → Except Nat (List Op)) (onOk : Nat → M Unit := fun _ => pure ()) : M Unit := do
  let st ← get
  let some d ← getDisk id | expect "status" 404 (nat answer "status"); return
  let status := nat answer "status"
  match components (names path) with
  | .error e => expect "status" (Admin.status e) status
  | .ok ns =>
    let wanted := ifVersion.map parseVersion
    let refused : Bool := match wanted with
      | none => false
      | some none => true
      | some (some (wIno, wNs)) =>
        if st.faults.noIfVersion then false
        else match version d.table ns with
          | none => true
          | some (ino, s) =>
            let sameTime := d.times.lookup s == some wNs
            if st.faults.ctimeOnlyVersion then !sameTime else !(ino == wIno && sameTime)
    if refused then expect "status" 412 status
    else match build d.table with
      | .error e => expect "status" (Admin.status e) status
      | .ok ops =>
        match ← commitOps id ops with
        | .error e => expect "status" (Admin.status e) status
        | .ok (seq, _) =>
          expect "status" 200 status
          expect "seq" seq (nat (field answer "json") "seq")
          if let some (_, v) := versionOf answer then bindTime id seq v
          onOk seq

/-- A read answer: content and version as the model has the file. -/
def apiRead (id : String) (path : String) (answer : Json) : M Unit := do
  let some d ← getDisk id | return
  let status := nat answer "status"
  match components (names path) with
  | .error e => expect "status" (Admin.status e) status
  | .ok ns =>
    match d.table.resolve ns with
    | .error e => expect "status" (Admin.status e) status
    | .ok ino =>
      match d.table.get ino with
      | none => expect "status" 404 status
      | some n =>
        match n.kind with
        | .dir => expect "status" (Admin.status Errno.EISDIR) status
        | .symlink => expect "status" (Admin.status Errno.EINVAL) status
        | .file =>
          expect "status" 200 status
          expect "content" (String.fromUTF8! (ByteArray.mk (n.data.map (·.toUInt8)).toArray)) (str answer "text")
          if let some (vIno, v) := versionOf answer then
            expect "version inode" ino vIno
            bindTime id n.ctime v

def kindName : Kind → String
  | .dir => "dir"
  | .file => "file"
  | .symlink => "symlink"

def apiList (id : String) (path : String) (answer : Json) : M Unit := do
  let some d ← getDisk id | return
  let status := nat answer "status"
  match components (names path) with
  | .error e => expect "status" (Admin.status e) status
  | .ok ns =>
    match d.table.resolve ns >>= d.table.dir with
    | .error e => expect "status" (Admin.status e) status
    | .ok es =>
      expect "status" 200 status
      let files := ((field (field answer "json") "files").getArr?.toOption.getD #[]).toList
      let model := es.filterMap (fun (name, ino) => (d.table.get ino).map (fun n => (String.ofList name, ino, n)))
      expect "entries" (model.map (·.1) |>.mergeSort (· ≤ ·)) (files.map (str · "name") |>.mergeSort (· ≤ ·))
      for f in files do
        match model.find? (·.1 == str f "name") with
        | none => pure ()
        | some (_, ino, n) =>
          let subdirs := n.entries.filter (fun e => (d.table.get e.2).any (·.kind == .dir)) |>.length
          let size := match n.kind with | .file => n.data.length | .dir => 0 | .symlink => n.target.length
          let nlink := match n.kind with | .dir => 2 + subdirs | _ => n.nlink
          expect s!"{str f "name"} ino" ino (nat f "ino")
          expect s!"{str f "name"} kind" (kindName n.kind) (str f "kind")
          expect s!"{str f "name"} size" size (nat f "size")
          expect s!"{str f "name"} mode" n.mode (nat f "mode")
          expect s!"{str f "name"} nlink" nlink (nat f "nlink")
          bindTime id n.ctime (nat f "ctime_ns")

/-- `check_label` (admin.rs): at most 255 bytes, no control character. -/
def labelOk (l : String) : Bool :=
  l.utf8ByteSize ≤ 255 && !l.any (fun c => c.toNat < 32 || (c.toNat ≥ 127 && c.toNat < 160))

/-- `check_exclude` (plain.rs): a key prefix ending in `/`, of names a path may hold. -/
def excludeOk (e : String) : Bool :=
  e.endsWith "/" && e.utf8ByteSize ≤ 1024 &&
    (splitSlash (e.dropRightWhile (· == '/')).toList).all (fun n => (checkName n).toOption.isSome)

/-- An exclude list as prefixes of names. -/
def prefixesOf (keys : List String) : List (List FileSystem.Name) :=
  keys.map (fun k => splitSlash (k.dropRightWhile (· == '/')).toList)

/-- Sorted without repeats, as the code's `BTreeSet` keeps an exclude list. -/
def normalize (keys : List String) : List String :=
  (keys.mergeSort (· ≤ ·)).eraseDups

def addConn (name : String) (c : ConnM) : M Unit :=
  modify fun s => { s with conns := (name, c) :: s.conns.filter (·.1 != name) }

def advance (c : ConnM) (now : Nat) : ConnM :=
  { c with token := Token.step c.token (.wait (now - c.token.now)) }

def strings (j : Json) (k : String) : List String :=
  ((field j k).getArr?.toOption.getD #[]).toList.map (·.getStr?.toOption.getD "")

def sorted (l : List String) : List String := l.mergeSort (· ≤ ·)

def keysOf (j : Json) (k : String) : List String :=
  sorted (((field j k).getArr?.toOption.getD #[]).toList.map (str · "key"))

/-- The folders above and at a key: `a/` and `a/b/` for `a/b/` and `a/b/c`. -/
def foldersOf (key : String) : List String :=
  let parts := (key.splitOn "/").dropLast
  (List.range parts.length).map fun i => "/".intercalate (parts.take (i + 1)) ++ "/"

def text (b : List Nat) : String := String.fromUTF8! (ByteArray.mk (b.map (·.toUInt8)).toArray)

/-- One file as the model reads it whole: from its copy once that is made, else from the bucket. -/
def readImported (b : Import.Broken) (f : Import.File) : Option (List Nat) :=
  Import.read b f ((List.range f.orig.length).map (·, f.sum.isSome))

/-- The steps of an importing disk (`Import.lean`, `Listing.lean`). -/
def runImport (op id : String) (step answer : Json) : M Unit := do
  let st ← get
  let broken := st.faults.imports
  let m := (st.imports.lookup id).getD {}
  let save (m : ImportM) : M Unit :=
    modify fun s => { s with imports := (id, m) :: s.imports.filter (·.1 != id) }
  let on (key : String) (input : Import.Input) (m : ImportM) : ImportM :=
    { m with files := m.files.map fun (k, f) => if k == key then (k, Import.step broken f input) else (k, f) }
  let status := nat answer "status"
  let json := field answer "json"
  let key := str step "key"
  let path := str step "path"
  -- A file that was removed counts as written over: no byte of its object is read any more.
  let overwrite (key : String) (offset : Nat) (body : List Nat) (m : ImportM) : ImportM :=
    (body.zipIdx offset).foldl (fun m (x, i) => on key (.write i x) m) m
  let shown := (Listing.served m.made).map fun _ => m.files.filter (!m.gone.contains ·.1)
  let reportOf (report : Json) : M Unit := do
    let kept := m.files.filter (!Import.leftOut ·.2)
    let bad := kept.filter fun (_, f) => !Import.verifyOk broken m.deleting [f]
    expect "verified" bad.isEmpty ((report.getObjValAs? Bool "verified").toOption.getD false)
    expect "files" kept.length (nat report "files")
    expect "bytes" (kept.map (·.2.orig.length)).sum (nat report "bytes")
    expect "matched" (kept.length - bad.length) (nat report "matched")
    expect "mismatched" (sorted (bad.map (·.1))) (keysOf report "mismatched")
    expect "left out" (sorted m.leftOut) (keysOf report "left_out")
  match op with
  | "bucket_set" =>
    let others := m.bucket.filter (·.1 != key)
    match optStr step "body" with
    | some b => save (on key (.put (bytes b)) { m with bucket := (key, bytes b) :: others })
    | none => save (on key .remove { m with bucket := others })
  | "bucket_objects" =>
    let seen := ((field answer "objects").getArr?.toOption.getD #[]).toList.map fun pair =>
      ((pair.getArrVal? 0).toOption.bind (·.getStr?.toOption) |>.getD "",
        (pair.getArrVal? 1).toOption.bind (·.getStr?.toOption) |>.getD "")
    let model := m.bucket.map fun (k, b) => (k, text b)
    expect "bucket" (model.mergeSort (·.1 ≤ ·.1)) (seen.mergeSort (·.1 ≤ ·.1))
  | "import_create" =>
    let exclude := if st.faults.excludeIgnored then [] else (strings step "exclude").map String.toList
    let bucket := (sorted (m.bucket.map (·.1))).map String.toList
    let how : Listing.Try := match str step "how" with
      | "fails" => .failsToList
      | "stops" => .stopsAfter bucket.length
      | _ => .goesThrough
    let (made, ok) := Listing.create exclude bucket m.made how st.faults.listsOnTop st.faults.rootIsFile
    let keys := made.taken.map String.ofList
    let files := keys.filter (fun k => k.isEmpty || !k.endsWith "/") |>.map fun k =>
      (k, Import.init ((m.bucket.lookup k).getD []))
    save { m with made := made, files := files, asked := true }
    if how != .stopsAfter bucket.length then
      expect "status" (if !ok then 502 else if m.asked then 200 else 201) status
  | "import_status" =>
    let i := field json "import"
    let state := if !m.made.listed then "listing" else if m.complete then "complete" else "copying"
    expect "state" state (str i "state")
    if m.made.listed then
      expect "files" m.files.length (nat i "files")
      expect "files done" (m.files.filter (·.2.sum.isSome)).length (nat i "files_done")
      expect "errors" (sorted (m.failed.filter (!m.leftOut.contains ·))) (keysOf i "errors")
      expect "left out" (sorted m.leftOut) (keysOf i "left_out")
      expect "deleted" m.deleted (i.getObjValAs? Nat "source_deleted").toOption
  | "import_tree" =>
    match shown with
    | none => expect "status" 503 status
    | some files =>
      expect "status" 200 status
      let folders := (m.made.taken.map String.ofList).flatMap foldersOf |>.eraseDups
      expect "paths" (sorted (folders ++ files.map (·.1))) (sorted (strings answer "paths"))
  | "import_read" =>
    match shown.map (·.lookup path) with
    | none => expect "status" 503 status
    | some none => expect "status" 404 status
    | some (some f) =>
      match readImported broken f with
      | none => expect "status" (Admin.status Errno.EIO) status
      | some b =>
        expect "status" 200 status
        expect s!"content of {path}" (text b) (str answer "text")
  | "import_write" =>
    expect "status" 200 status
    save (overwrite path (nat step "offset") (bytes (str step "body")) m)
  | "import_delete" =>
    expect "status" 200 status
    let size := ((m.files.lookup path).map (·.orig.length)).getD 0
    save { overwrite path 0 (List.replicate size 0) m with gone := path :: m.gone }
  | "import_damage" => save (on key (.damage (bytes (str step "body"))) m)
  | "import_copy" =>
    let files := m.files.map fun (k, f) =>
      (k, if f.sum.isSome || m.failed.contains k then f else Import.step broken f .copy)
    let failed := files.filter (·.2.sum.isNone)
    save { m with files := files, failed := failed.map (·.1),
                  leftOut := (failed.filter (Import.leftOut ·.2)).map (·.1),
                  complete := Import.complete broken (files.map (·.2)) }
  | "import_verify" =>
    if !m.complete then expect "status" 409 status
    else
      expect "status" 200 status
      reportOf json
  | "import_delete_source" =>
    if !m.complete then expect "status" 409 status
    else match Import.deleteSource broken m.deleting (m.files.map (·.2)) with
      | none =>
        expect "status" 409 status
        reportOf (field json "report")
      | some after =>
        let count := (m.files.filter (!Import.leftOut ·.2)).length
        expect "status" 200 status
        expect "deleted" count (nat json "deleted")
        let files := (m.files.map (·.1)).zip after
        let took := (files.filter (·.2.bucket.isNone)).map (·.1)
        save { m with files := files, bucket := m.bucket.filter (!took.contains ·.1),
                      deleting := true, deleted := some count }
  | other => problem s!"unknown step {other}"

/-- What a store answers a look for a key, and the listing that tells what a 403 means
(`Absent.lean`). The key is `x`. -/
def runAbsent (op : String) (step answer : Json) : M Unit := do
  let faults := (← get).faults
  let broken : Absent.Broken := { deniedIsAbsent := faults.deniedIsAbsent }
  let flag (k : String) : Bool := (step.getObjValAs? Bool k).toOption.getD false
  let x : Absent.Key := bytes "x"
  let folder := x ++ [Absent.slash]
  let there := if op == "empty_object" then (if flag "file" then some "" else none) else optStr step "there"
  let store : Absent.Store := fun key =>
    if key = x then there.map bytes else if key = folder && flag "folder" then some [] else none
  let ask (key : Absent.Key) (forbidden : Bool) : Absent.Answer := match store key with
    | some c => if forbidden then .denied else .object c
    | none => if flag "missing_denied" then .denied else .missing
  match op with
  | "at_a_key" =>
    let after := Absent.offset x faults.offsetTooFar
    let keys := [x, folder].filter fun key => (store key).isSome && decide (after < key)
    let listing := if flag "lookup_fails" then [none] else keys.map some
    let known := (optStr step "known").map bytes
    let heard := ask x (flag "forbidden")
    let (went, left) := if str step "act" == "put"
      then Absent.put broken false store x known (bytes "mine") heard listing
      else Absent.delete broken store x known heard listing
    expect "done" (went == .fits) ((answer.getObjValAs? Bool "done").toOption.getD false)
    expect "object" ((left x).map text) (optStr answer "object")
  | "empty_object" =>
    let holds := match ask folder false with | .object _ => true | _ => false
    match Absent.probe broken holds (ask x (flag "forbidden")) with
    | .error => expect "status" 502 (nat answer "status")
    | found =>
      expect "status" 201 (nat answer "status")
      expect "kind" (if found == .folder then "dir" else "file") (str answer "kind")
      -- A folder object beside a file is named as left out. A forbidden file beside one is not (F8).
      expect "left out" (if found == .file && flag "folder" then 1 else 0) (nat answer "left_out")
  | other => problem s!"unknown step {other}"

/-- Deletes, undeletes and purges (`Fence.lean`). The server's clock is not in the answers: the recording
stamps no token between a request and its answer, so the time of the request stands for it. -/
def runFence (op : String) (step answer : Json) : M Unit := do
  let st ← get
  let broken := st.faults.fence
  let now := nat step "now"
  let status := nat answer "status"
  let save (d : Option Fence.Disk) : M Unit := modify fun s =>
    let there := s.purged.disk.map ({ · with trashed := d.any (·.trashed) })
    { s with fenced := d, purged := { s.purged with disk := there } }
  let file := (bytes (str step "name")).headD 0
  let request (d : Fence.Disk) : Fence.Request :=
    { fence := ((step.getObjValAs? Nat "fence").toOption).getD d.fence,
      act := match str step "act" with
        | "delete" => .delete
        | "purge" => .purge
        | _ => .undelete ((step.getObjValAs? Nat "before").toOption.getD 0) }
  match op with
  | "fence_create" =>
    expect "status" 201 status
    let from_ := nat (field answer "json") "tokens_from"
    expect "tokens are taken from after the request on" true (decide (now < from_))
    save (some { cut := from_ })
    let identity := str (field answer "json") "identity"
    expect "an identity of its own" false (st.identities.contains identity)
    let made := { st.purged with now := from_ - 1 }
    modify fun s => { s with purged := Purge.step {} made .make, identities := identity :: s.identities }
  | "fence_restart" => pure ()
  | "fence_half" => save (st.fenced.map fun d => Fence.first now d (request d))
  | "fence_read" =>
    let there := st.fenced.any fun d => !d.trashed && d.files.contains file
    expect "status" (if there then 200 else 404) status
  | "fence_write" =>
    match st.fenced.filter (!·.trashed) with
    | some d =>
      expect "status" 200 status
      save (some { d with files := file :: d.files })
      modify fun s => { s with purged := Purge.step {} s.purged .write }
    | none => expect "status" 404 status
  | "fence_open" =>
    let state : Fence.State := { disk := st.fenced }
    let enters := Fence.opens broken state (nat step "iat_ms")
    expect "let in" enters ((answer.getObjValAs? Bool "in").toOption.getD false)
  | "fence_ask" =>
    let some d := st.fenced | expect "status" 404 status; return
    let r := request d
    let byHand := (step.getObjValAs? Nat "fence").toOption.isNone
    let nothingToDo := byHand && match r.act with
      | .delete => d.trashed
      | .undelete _ => !d.trashed
      | .purge => false
    let purged := st.purged
    -- The identities are numbered from 0 in the order they came.
    let number (name : String) : Nat :=
      ((st.identities.reverse.findIdx? (· == name)).getD st.identities.length)
    let seen : Option Purge.Seen := (step.getObjValAs? Nat "if_seq").toOption.map fun seq =>
      { identity := number (str step "if_identity"), seq := seq }
    let refused : Purge.Answer := match purged.disk, seen with
      | some e, some seen => if d.purging then .goes else Purge.asks st.faults.purge e seen
      | _, _ => .goes
    let since := match purged.disk, (step.getObjValAs? Nat "made_before").toOption with
      | some e, some look => !d.purging && !Purge.older st.faults.purge e look
      | _, _ => false
    if !broken.noFence && r.fence < d.fence then
      expect "status" 409 status
      expect "code" "fenced" (str (field answer "json") "code")
      expect "fence" d.fence (nat (field answer "json") "fence")
    else if since then
      expect "status" 409 status
      expect "code" "changed" (str (field answer "json") "code")
    else if r.act == .purge && refused == .trashed then
      expect "status" 409 status
      expect "code" "trashed" (str (field answer "json") "code")
    else if r.act == .purge && refused == .changed then
      expect "status" 409 status
      expect "code" "changed" (str (field answer "json") "code")
      expect "head_seq" ((purged.disk.map (·.seq)).getD 0) (nat (field answer "json") "head_seq")
    else if nothingToDo || !Fence.passes broken d r then expect "status" 404 status
    else
      expect "status" 204 status
      save (Fence.whole now d r)
      if r.act == .purge then
        modify fun s => { s with purged := { s.purged with disk := none } }
  | other => problem s!"unknown step {other}"

/-- A disk switched between `ack: local` and `ack: store` (`Switch.lean`), where only the rule uploads. -/
def runSwitch (op : String) (step answer : Json) : M Unit := do
  let st ← get
  let run := Switch.run {}
  let upload : List Switch.Input := [.put, .ask]
  let s := st.switched
  let head := nat answer "head"
  match op with
  | "switch_write" =>
    expect "a write is a commit" true (decide (s.head < head))
    let s := run s (List.replicate (head - s.head) .commit ++ [.reads head, .sync])
    let s := if s.byStore && !st.faults.storeIsLocal then run s upload else s
    let after := run s [.ack head s.byStore]
    if !st.faults.storeIsLocal then expect "answered" true (after.acked.contains head)
    modify fun st => { st with switched := after }
  | "switch_ack" =>
    expect "status" 200 (nat answer "status")
    let s := if str step "ack" == "store"
      then run s (.toStore :: (if st.faults.switchPutsNothing then [] else upload) ++ [.answer])
      else run s [.toLocal]
    if s.byStore && !st.faults.switchPutsNothing then expect "answered" true s.answered
    modify fun st => { st with switched := s }
  | "switch_lose" =>
    let s := run s [.lose]
    expect "head_seq" s.history head
    if s.byStore && s.answered then
      expect "everything answered is there" true (s.acked.all (· ≤ head))
    modify fun st => { st with switched :=
      { head := s.history, synced := s.history, stored := s.history, history := s.history,
        byStore := s.byStore, owed := s.history, answered := s.answered,
        acked := s.acked.filter (· ≤ s.history), safe := s.safe } }
  | other => problem s!"unknown step {other}"

def run1 (step answer : Json) : M Unit := do
  let st ← get
  let op := str step "op"
  let id := str step "disk"
  match op with
  | "create_disk" =>
    let plain := field step "plain"
    let label := optStr step "label"
    let status := nat answer "status"
    if label.any (fun l => !labelOk l) then expect "status" 400 status
    else match ← getDisk id with
      | some d =>
        let d := if st.faults.labelsIgnored then d else { d with label := label.orElse (fun _ => d.label) }
        setDisk id d
        expect "status" 200 status
        expect "label" d.label (optStr (field answer "json") "label")
      | none =>
        let keys : List String :=
          if plain.isNull then [] else ((field plain "exclude").getArr?.toOption.getD #[]).toList.map
            (fun e => e.getStr?.toOption.getD "")
        let d : DiskM := { table := Table.fresh 493 0, seq := 0, snaps := [],
                           exclude := if plain.isNull then none else some (prefixesOf keys),
                           excludeKeys := keys, cut := 0, times := [], acked := 0,
                           history := [(0, Table.fresh 493 0)], restarted := false,
                           numbers := Numbers.fresh (INO_STEP - 1),
                           label := if st.faults.labelsIgnored then none else label }
        setDisk id d
        expect "status" 201 status
        expect "head_seq" 0 (nat (field answer "json") "head_seq")
        expect "next_ino" 2 (nat (field answer "json") "next_ino")
        expect "label" d.label (optStr (field answer "json") "label")
  | "list_disks" =>
    let disks := (← get).disks
    let ids := (disks.map (·.1)).mergeSort (· ≤ ·)
    let seen := ((field (field answer "json") "disks").getArr?.toOption.getD #[]).toList.map
      (fun j => j.getStr?.toOption.getD "")
    expect "disks" ids seen
    let labels := (disks.filterMap (fun (k, d) => d.label.map (fun l => (k, l)))).mergeSort (fun a b => a.1 ≤ b.1)
    let shown := match field (field answer "json") "labels" with
      | .obj kvs => kvs.toList.map (fun (kv : String × Json) => (kv.1, kv.2.getStr?.toOption.getD ""))
      | _ => []
    expect "labels" labels (shown.mergeSort (fun a b => a.1 ≤ b.1))
  | "change_exclude" =>
    let add := ((field step "add").getArr?.toOption.getD #[]).toList.map (fun j => j.getStr?.toOption.getD "")
    let remove := ((field step "remove").getArr?.toOption.getD #[]).toList.map (fun j => j.getStr?.toOption.getD "")
    let status := nat answer "status"
    if !(add.all excludeOk) then expect "status" 400 status
    else match ← getDisk id with
      | none => expect "status" 404 status
      | some d =>
        match d.exclude with
        | none => expect "status" 409 status
        | some _ =>
          let next := normalize ((Plain.changeExclude (d.excludeKeys.map String.toList)
            (add.map String.toList) (remove.map String.toList)).map String.ofList)
          setDisk id { d with exclude := some (prefixesOf next), excludeKeys := next }
          expect "status" 200 status
          let shown := ((field (field answer "json") "exclude").getArr?.toOption.getD #[]).toList.map
            (fun j => j.getStr?.toOption.getD "")
          expect "exclude" next shown
  | "write_file" =>
    let body := bytes (str step "body")
    apiWrite id (str step "path") (optStr step "if_version") answer (fun t => do
      let ns ← components (names (str step "path"))
      Admin.uploadOps t ns none body) (fun _ => expect "size" body.length (nat (field answer "json") "size"))
  | "append_file" =>
    let body := bytes (str step "body")
    let create := (step.getObjValAs? Bool "create").toOption.getD false
    let size := do
      let some d ← getDisk id | return 0
      match components (names (str step "path")) >>= fun ns => Admin.appendOps d.table ns create body with
      | .ok (_, s) => return s
      | .error _ => return 0
    let expected ← size
    apiWrite id (str step "path") none answer (fun t => do
      let ns ← components (names (str step "path"))
      return (← Admin.appendOps t ns create body).1) (fun _ => expect "size" expected (nat (field answer "json") "size"))
  | "chmod" =>
    apiWrite id (str step "path") (optStr step "if_version") answer (fun t => do
      let ns ← components (names (str step "path"))
      Admin.chmodOps t ns (nat step "mode"))
  | "delete_file" =>
    apiWrite id (str step "path") none answer (fun t => do
      let ns ← components (names (str step "path"))
      Admin.deleteOps t ns)
  | "rename" =>
    match components (names (str step "to")) with
    | .error e => expect "status" (Admin.status e) (nat answer "status")
    | .ok dst =>
      let replaces := (← get).faults.replacesAnyway
      apiWrite id (str step "from") none answer (fun t => do
        let src ← components (names (str step "from"))
        let replace := (step.getObjValAs? Bool "replace").toOption.getD true
        if replace || replaces then Admin.renameOps t src dst else Admin.renameApartOps t src dst)
  | "read_file" => apiRead id (str step "path") answer
  | "list" => apiList id (str step "path") answer
  | "snapshot" =>
    let some d ← getDisk id | return
    let name := str step "name"
    if (d.snaps.lookup name).isSome then expect "status" 409 (nat answer "status")
    else
      setDisk id { d.append d.table with snaps := (name, d.table) :: d.snaps }
      expect "status" 201 (nat answer "status")
      expect "seq" (d.seq + 1) (nat (field answer "json") "seq")
  | "restore" =>
    let some d ← getDisk id | return
    let name := str step "name"
    let saveAs := optStr step "save_as"
    if saveAs.any (fun m => (d.snaps.lookup m).isSome) then expect "status" 409 (nat answer "status")
    else match d.snaps.lookup name with
      | none => expect "status" 404 (nat answer "status")
      | some snap =>
        let (d, seq) := match saveAs with
          | some m => ({ d with snaps := (m, d.table) :: d.snaps },
                       if st.faults.twoRecordRestore then d.seq + 1 else d.seq)
          | none => (d, d.seq)
        let restored := if st.faults.noRestoreStamp then { snap with nextIno := max snap.nextIno d.table.nextIno }
                        else Table.restoreFrom d.table snap (seq + 1)
        setDisk id ({ d with seq := seq }.append restored)
        expect "status" 200 (nat answer "status")
        expect "seq" (seq + 1) (nat (field answer "json") "seq")
  | "revoke" =>
    let some d ← getDisk id | return
    let cut := max d.cut (nat step "before")
    setDisk id { d with cut := cut }
    expect "status" 200 (nat answer "status")
    expect "before" cut (nat (field answer "json") "before")
    let now := nat step "now"
    modify fun s => { s with conns := s.conns.map (fun (n, c) =>
      if c.disk == id then (n, let c := advance c now; { c with token := Token.step c.token (.revoke cut) }) else (n, c)) }
  | "status" =>
    let some d ← getDisk id | return
    let head := nat (field answer "json") "head_seq"
    expect "label" d.label (optStr (field answer "json") "label")
    if d.restarted && st.faults.storeOnlyRecovery then
      expect "head_seq after restart" 0 head
    else if d.restarted then
      modify fun s => { s with checks := s.checks + 1 }
      if head < d.acked || head > d.seq then
        problem s!"recovered head {head} is outside [acked {d.acked}, committed {d.seq}]"
      match d.history.lookup head with
      | some t =>
        let start := if st.faults.numbersReused then Numbers.reusing else Numbers.step
        let numbers := start (INO_STEP - 1) d.numbers (.restart head)
        setDisk id { d with table := { t with nextIno := numbers.next }, seq := head, restarted := false,
                            numbers := numbers }
      | none => problem s!"no committed state at seq {head}"
    else expect "head_seq" d.seq head
  | "hello" =>
    let conn := str step "conn"
    let claims := field step "claims"
    let c : Token.Claims := { aud := if str claims "aud" == "Mount" then .mount else .files,
                              exp := nat claims "exp", iat := nat claims "iat_ms",
                              write := (claims.getObjValAs? Bool "write").toOption.getD false }
    let signed := (step.getObjValAs? Bool "signed").toOption.getD false
    let now := nat step "now"
    let some d ← getDisk id | expect "error" Errno.ENOENT (nat answer "error"); return
    let code := Token.admit signed c now d.cut st.faults.revocationLe
    if code != 0 then expect "error" code (nat answer "error")
    else
      let beside := d.released && !d.hold.mounts.isEmpty
      let shared := d.exclude.any (!·.isEmpty) || beside
      let lease := if !c.write then "ReadOnly" else if shared then "Shared" else "Whole"
      expect "lease" lease (str answer "lease")
      expect "next_ino" d.table.nextIno (nat answer "next_ino")
      expect "head_seq" d.seq (nat answer "head_seq")
      let opened := (Numbers.opened d.numbers (nat step "run")).getD (2 ^ 64 - 1)
      expect "opened" [d.numbers.run, opened] [nat answer "run", nat answer "began"]
      if c.write then
        let hold := if beside then d.hold else {}
        setDisk id { d with hold := Hold.step hold (.join st.step), released := beside }
      addConn conn { disk := id, write := c.write, mount := st.step, token := Token.open_ c now d.cut }
  | "commit" =>
    let conn := str step "conn"
    let some c := st.conns.lookup conn | problem s!"no connection {conn}"; return
    if !c.write then expect "error" Errno.EROFS (nat answer "error")
    else
      let ops := ((field step "ops").getArr?.toOption.getD #[]).toList.filterMap parseOp
      match ← commitOps c.disk ops (mount := some conn) with
      | .error e => expect "error" e (nat answer "error")
      | .ok (seq, created) =>
        expect "seq" seq (nat answer "seq")
        expect "created" created (((field answer "created").getArr?.toOption.getD #[]).toList.map
          (fun j => j.getNat?.toOption.getD 0))
        if ops.any (· matches .reserve ..) then
          let given := (← getDisk c.disk).bind fun d => d.pools.head?.map fun (_, first, last) => [first, last]
          expect "inos" (given.getD []) (((field answer "inos").getArr?.toOption.getD #[]).toList.map
            (fun j => j.getNat?.toOption.getD 0))
        if (step.getObjValAs? Bool "durable").toOption.getD false then
          let some d ← getDisk c.disk | return
          setDisk c.disk { d with acked := seq }
  | "replace" =>
    let conn := str step "conn"
    let some c := st.conns.lookup conn | problem s!"no connection {conn}"; return
    if !c.write then expect "error" Errno.EROFS (nat answer "error"); return
    let some d ← getDisk c.disk | return
    let some (ino, ns) := parseVersion (str step "version") | problem "no version"; return
    let (parent, newParent) := (nat step "parent", nat step "new_parent")
    let (name, newName) := (names (str step "name"), names (str step "new_name"))
    let seq := (d.times.find? (·.2 == ns)).map (·.1)
    let made := if st.faults.noReplaceCheck then .ok [.rename parent name newParent newName]
      else Replace.ops d.table parent name newParent newName ino (seq.getD 0)
    match made with
    | .error e =>
      expect "error" e (nat answer "error")
      setDisk c.disk { d with hold := Hold.step d.hold .over }
    | .ok ops =>
      if !st.faults.noHold && !Hold.settled d.hold c.mount then
        expect "error" Errno.EAGAIN (nat answer "error")
        setDisk c.disk { d with hold := Hold.step d.hold .ask, editor := c.mount, edited := ino }
        return
      match ← commitOps c.disk ops (mount := some conn) with
      | .error e => expect "error" e (nat answer "error")
      | .ok (seq, _) =>
        expect "seq" seq (nat answer "seq")
        let some d ← getDisk c.disk | return
        setDisk c.disk { d with acked := seq, hold := Hold.step d.hold .over }
  | "pull" =>
    let conn := str step "conn"
    let some c := st.conns.lookup conn | problem s!"no connection {conn}"; return
    let some d ← getDisk c.disk | return
    let hold := if (step.getObjValAs? Bool "flushed").toOption.getD false
      then Hold.step d.hold (.flush c.mount) else Hold.step d.hold (.resume c.mount)
    let release := (step.getObjValAs? Bool "release").toOption.getD false
    setDisk c.disk { d with hold := hold, released := d.released || release }
    let others := hold.holding && d.editor != c.mount
    expect "held" (if others then [d.edited] else [])
      (((field answer "held").getArr?.toOption.getD #[]).toList.map (fun j => j.getNat?.toOption.getD 0))
    let owes := others && hold.mounts.any fun m => m.id == c.mount && !m.settled
    expect "flush" owes ((answer.getObjValAs? Bool "flush").toOption.getD false)
  | "tree" =>
    let conn := str step "conn"
    let some c := st.conns.lookup conn | problem s!"no connection {conn}"; return
    let c := advance c (nat step "now")
    let after := Token.step c.token (.request .read)
    addConn conn { c with token := after }
    if after.closed then expect "error" Errno.EKEYEXPIRED (nat answer "error")
    else
      let some d ← getDisk c.disk | return
      expect "head_seq" d.seq (nat answer "head_seq")
  | "bye" =>
    let conn := str step "conn"
    if let some c := st.conns.lookup conn then
      if let some d ← getDisk c.disk then
        setDisk c.disk { d with hold := Hold.step d.hold (.leave c.mount) }
    modify fun s => { s with conns := s.conns.filter (·.1 != conn) }
  | "wait" => pure ()
  | "restart" =>
    modify fun s => { s with
      imports := s.imports.map fun (n, m) =>
        (n, if m.complete then m else { m with failed := [], leftOut := [] }) }
    modify fun s => { s with conns := [], disks := s.disks.map (fun (n, d) => (n, { d with restarted := true, hold := {} })) }
  | "bucket_keys" =>
    let some d ← getDisk id | return
    let exclude := ((d.exclude.getD []).map (fun pre => joinSlash pre ++ ['/']))
    let model := (Admin.wantedKeys d.table exclude).mergeSort (· ≤ ·)
    let seen := ((field answer "keys").getArr?.toOption.getD #[]).toList.map (fun j => j.getStr?.toOption.getD "")
    expect "bucket keys" model (seen.mergeSort (· ≤ ·))
  | other =>
    if other == "at_a_key" || other == "empty_object" then runAbsent other step answer
    else if other.startsWith "fence_" then runFence other step answer
    else if other.startsWith "switch_" then runSwitch other step answer
    else runImport other id step answer

def parseFaults : List String → Faults → Except String (Faults × List String)
  | "--fault" :: name :: rest, f =>
    let f := match name with
      | "revocation-le" => some { f with revocationLe := true }
      | "no-exclude-check" => some { f with noExcludeCheck := true }
      | "old-exclude-check" => some { f with oldExcludeCheck := true }
      | "ctime-only-version" => some { f with ctimeOnlyVersion := true }
      | "two-record-restore" => some { f with twoRecordRestore := true }
      | "labels-ignored" => some { f with labelsIgnored := true }
      | "numbers-reused" => some { f with numbersReused := true }
      | "accessed-stamps" => some { f with accessedStamps := true }
      | "no-restore-stamp" => some { f with noRestoreStamp := true }
      | "no-if-version" => some { f with noIfVersion := true }
      | "store-only-recovery" => some { f with storeOnlyRecovery := true }
      | "no-replace-check" => some { f with noReplaceCheck := true }
      | "replaces-anyway" => some { f with replacesAnyway := true }
      | "no-hold" => some { f with noHold := true }
      | "copy-any-version" => some { f with imports.copyAny := true }
      | "read-any-version" => some { f with imports.readAny := true }
      | "verify-without-hash" => some { f with imports.verifyNoSum := true }
      | "delete-left-out" => some { f with imports.deleteLeftOut := true }
      | "complete-early" => some { f with imports.completeEarly := true }
      | "lists-on-top" => some { f with listsOnTop := true }
      | "root-is-a-file" => some { f with rootIsFile := true }
      | "import-ignores-exclude" => some { f with excludeIgnored := true }
      | "denied-is-absent" => some { f with deniedIsAbsent := true }
      | "offset-too-far" => some { f with offsetTooFar := true }
      | "no-fence" => some { f with fence.noFence := true }
      | "whole-seconds" => some { f with fence.seconds := true }
      | "purge-forgotten" => some { f with fence.noMark := true }
      | "no-seq" => some { f with purge.noSeq := true }
      | "no-identity" => some { f with purge.noIdentity := true }
      | "no-birth" => some { f with purge.noBirth := true }
      | "purges-the-trash" => some { f with purge.trashToo := true }
      | "switch-puts-nothing" => some { f with switchPutsNothing := true }
      | "store-is-local" => some { f with storeIsLocal := true }
      | _ => none
    match f with
    | some f => parseFaults rest f
    | none => .error s!"unknown fault {name}"
  | files, f => .ok (f, files)

def main (args : List String) : IO UInt32 := do
  let (faults, files) ← IO.ofExcept (parseFaults args {})
  let mut total := 0
  let mut checks := 0
  let mut problems : Array String := #[]
  for file in files do
    let text ← IO.FS.readFile file
    let mut st : St := { faults := faults, scenario := file, step := 0, disks := [], conns := [],
                         problems := #[], checks := 0 }
    for line in text.splitOn "\n" do
      if line.trimAscii.isEmpty then continue
      let j ← IO.ofExcept (Json.parse line)
      st := { st with scenario := str j "scenario", step := nat j "step" }
      st := ((run1 (field j "do") (field j "answer")).run st).2
      total := total + 1
    checks := checks + st.checks
    problems := problems ++ st.problems
    IO.println s!"{st.scenario}: {st.checks} checks, {st.problems.size} disagreements"
  for p in problems do IO.println s!"  DISAGREE {p}"
  IO.println s!"replay: {files.length} traces, {total} steps, {checks} checks, {problems.size} disagreements"
  return if problems.isEmpty then 0 else 1
