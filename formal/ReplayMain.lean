import Lean.Data.Json
import Byeol.Admin
import Byeol.Snapshot
import Byeol.Token
import Byeol.Replace
import Byeol.Hold
import Byeol.Numbers

/-!
`lake exe byeol-replay [--fault <name>]... <trace.jsonl>...` runs the model over steps the real
server answered (`tests/formal_replay.rs`) and prints every place they disagree.

Times are bound, not predicted: the model numbers records by seq, and the first answer that
shows a seq's time binds it. Later answers must show the same time, and times must rise with
seq on each disk: that is the commit clock checked on the real binary.

Faults (`--fault`) run a broken variant of the model, several the code as it was before a
finding was fixed; `scripts/replay.sh` requires
each to disagree with the recording somewhere.
-/

open Lean Byeol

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
  /-- `Request::Replace` checks the version and waits for no other mount. -/
  noHold : Bool := false
  twoRecordRestore : Bool := false
  labelsIgnored : Bool := false
  accessedStamps : Bool := false
  /-- A restarted server goes on with the number after the ones its log knows. -/
  numbersReused : Bool := false

structure DiskM where
  table : Table
  seq : Nat
  snaps : List (String × Table)
  exclude : Option (List (List Byeol.Name))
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
def prefixesOf (keys : List String) : List (List Byeol.Name) :=
  keys.map (fun k => splitSlash (k.dropRightWhile (· == '/')).toList)

/-- Sorted without repeats, as the code's `BTreeSet` keeps an exclude list. -/
def normalize (keys : List String) : List String :=
  (keys.mergeSort (· ≤ ·)).eraseDups

def addConn (name : String) (c : ConnM) : M Unit :=
  modify fun s => { s with conns := (name, c) :: s.conns.filter (·.1 != name) }

def advance (c : ConnM) (now : Nat) : ConnM :=
  { c with token := Token.step c.token (.wait (now - c.token.now)) }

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
      apiWrite id (str step "from") none answer (fun t => do
        let src ← components (names (str step "from"))
        Admin.renameOps t src dst)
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
                              exp := nat claims "exp", iat := nat claims "iat",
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
    modify fun s => { s with conns := [], disks := s.disks.map (fun (n, d) => (n, { d with restarted := true, hold := {} })) }
  | "bucket_keys" =>
    let some d ← getDisk id | return
    let exclude := ((d.exclude.getD []).map (fun pre => joinSlash pre ++ ['/']))
    let model := (Admin.wantedKeys d.table exclude).mergeSort (· ≤ ·)
    let seen := ((field answer "keys").getArr?.toOption.getD #[]).toList.map (fun j => j.getStr?.toOption.getD "")
    expect "bucket keys" model (seen.mergeSort (· ≤ ·))
  | other => problem s!"unknown step {other}"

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
      | "no-hold" => some { f with noHold := true }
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
