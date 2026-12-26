import FileSystem.TableProofs

/-!
Snapshots (checkpoints), restore with `save_as`, and branches (`src/server/disk.rs`: `snapshot`,
`delete_snapshot`, `restore`, `apply`, `branch`, `note_lifecycle`; `admin.rs`).

A snapshot is a name for the table at a record. Tables are values, so later commits cannot
reach into a snapshot: the model says what the code gets from imbl's persistent maps. That the
segments a snapshot points into are kept by garbage collection is not modelled (README, GAPS).
-/

namespace FileSystem.Snap

structure Disk where
  head : Head
  snaps : Name → Option Table

inductive Input where
  | commit (ops : List Op)
  | snapshot (name : Name)
  | drop (name : Name)
  /-- `ioFails`: the restore record cannot be written. -/
  | restore (name : Name) (saveAs : Option Name) (ioFails : Bool)
  deriving Inhabited

def setSnap (s : Name → Option Table) (n : Name) (v : Option Table) : Name → Option Table :=
  fun m => if m = n then v else s m

/-- The disk after one input, and the errno it was refused with (0 when it went through). -/
def step (d : Disk) : Input → Disk × Nat
  | .commit ops =>
    match d.head.table.applyOps (numberCreates ops d.head.table.nextIno).1 (d.head.seq + 1) with
    | .ok t => ({ d with head := ⟨t, d.head.seq + 1⟩ }, 0)
    | .error e => (d, e)
  | .snapshot n =>
    match d.snaps n with
    | some _ => (d, Errno.EEXIST)
    | none => ({ head := ⟨d.head.table, d.head.seq + 1⟩, snaps := setSnap d.snaps n (some d.head.table) }, 0)
  | .drop n =>
    match d.snaps n with
    | none => (d, Errno.ENOENT)
    | some _ => ({ head := ⟨d.head.table, d.head.seq + 1⟩, snaps := setSnap d.snaps n none }, 0)
  | .restore n saveAs fail =>
    match d.snaps n with
    | none => (d, Errno.ENOENT)
    | some snap =>
      match saveAs with
      | some m =>
        match d.snaps m with
        | some _ => (d, Errno.EEXIST)
        | none =>
          if fail then (d, Errno.EIO)
          else ({ head := ⟨Table.restoreFrom d.head.table snap (d.head.seq + 1), d.head.seq + 1⟩,
                  snaps := setSnap d.snaps m (some d.head.table) }, 0)
      | none =>
        if fail then (d, Errno.EIO)
        else ({ d with head := ⟨Table.restoreFrom d.head.table snap (d.head.seq + 1), d.head.seq + 1⟩ }, 0)

def run (d : Disk) (inputs : List Input) : Disk := inputs.foldl (fun acc i => (step acc i).1) d

/-- An inode without its ctime: what a reader of the tree sees as its content. -/
def erase (n : Inode) : Inode := { n with ctime := 0 }

/-- A snapshot never changes until it is dropped: commits, other snapshots and restores leave it. -/
theorem snapshot_immutable (d : Disk) (n : Name) (t : Table) (h : d.snaps n = some t)
    (inputs : List Input) (noDrop : ∀ i ∈ inputs, ∀ m, (match i with | .drop m' => m' = m | _ => False) → m ≠ n) :
    (run d inputs).snaps n = some t := by
  induction inputs generalizing d with
  | nil => exact h
  | cons i rest ih =>
    simp only [run, List.foldl_cons] at ih ⊢
    apply ih
    · cases i with
      | commit ops => simp only [step]; split <;> exact h
      | snapshot m =>
        simp only [step]
        split
        · exact h
        · rename_i hm
          simp only [setSnap]
          split
          · rename_i e; subst e; rw [h] at hm; cases hm
          · exact h
      | drop m =>
        simp only [step]
        split
        · exact h
        · simp only [setSnap]
          split
          · rename_i e
            exact absurd e.symm (noDrop (.drop m) List.mem_cons_self m rfl)
          · exact h
      | restore m saveAs fail =>
        simp only [step]
        split
        · exact h
        · split
          · split
            · exact h
            · rename_i k _ hk
              have hne : n ≠ k := fun e => by subst e; rw [h] at hk; cases hk
              split <;> simp [setSnap, hne, h]
          · split <;> exact h
    · exact fun i hi => noDrop i (List.mem_cons_of_mem _ hi)

/-- A restore puts back exactly the snapshot's tree: every inode as the snapshot has it, up to
the ctime that marks what it changed, and inode numbers never go back. -/
theorem restore_exact (d : Disk) (n : Name) (snap : Table) (h : d.snaps n = some snap) :
    let r := (step d (.restore n none false)).1
    (∀ j, (r.head.table.get j).map erase = (snap.get j).map erase) ∧
      r.head.table.nextIno = max snap.nextIno d.head.table.nextIno ∧
      (step d (.restore n none false)).2 = 0 := by
  simp only [step, h, Bool.false_eq_true, ite_false]
  refine ⟨fun j => ?_, ?_, ?_⟩
  · simp only [Table.restoreFrom]
    cases hs : snap.get j with
    | none => simp [hs]
    | some x => simp only; split <;> simp [erase]
  all_goals simp [Table.restoreFrom]

/-- With `save_as`, the head as it was right before the restore is kept under that name, and
the head becomes the snapshot's tree, in one record. -/
theorem restore_save_as (d : Disk) (n m : Name) (snap : Table) (h : d.snaps n = some snap)
    (free : d.snaps m = none) :
    let r := (step d (.restore n (some m) false)).1
    r.snaps m = some d.head.table ∧
      (∀ j, (r.head.table.get j).map erase = (snap.get j).map erase) ∧
      r.head.seq = d.head.seq + 1 := by
  simp only [step, h, free, Bool.false_eq_true, ite_false]
  refine ⟨by simp [setSnap], fun j => ?_, ?_⟩
  · simp only [Table.restoreFrom]
    cases hs : snap.get j with
    | none => simp [hs]
    | some x => simp only; split <;> simp [erase]
  · simp

/-- A restore whose record cannot be written changes nothing: no tree and no `save_as`. -/
theorem restore_all_or_nothing (d : Disk) (n : Name) (saveAs : Option Name) :
    (step d (.restore n saveAs true)).1.head.seq = d.head.seq ∧
      ∀ m, (step d (.restore n saveAs true)).1.snaps m = d.snaps m := by
  simp only [step]
  split
  · exact ⟨rfl, fun _ => rfl⟩
  · split
    · split <;> exact ⟨rfl, fun _ => rfl⟩
    · exact ⟨rfl, fun _ => rfl⟩

/-- A `save_as` name that exists is refused (409) and nothing changes. -/
theorem restore_save_as_taken (d : Disk) (n m : Name) (fail : Bool) (snap t : Table)
    (h : d.snaps n = some snap) (taken : d.snaps m = some t) :
    step d (.restore n (some m) fail) = (d, Errno.EEXIST) := by
  simp [step, h, taken]

/-- Many disks: branches are new disks; every input names the disk it is for. -/
structure Fleet where
  disks : Nat → Option Disk

inductive FleetInput where
  | on (disk : Nat) (i : Input)
  /-- A branch `dst` of `src` at its head, or at snapshot `fromSnap`. -/
  | branch (src dst : Nat) (fromSnap : Option Name)
  deriving Inhabited

def fleetStep (f : Fleet) : FleetInput → Fleet
  | .on k i =>
    match f.disks k with
    | some d => { disks := fun j => if j = k then some (step d i).1 else f.disks j }
    | none => f
  | .branch src dst fromSnap =>
    match f.disks src, f.disks dst with
    | some d, none =>
      let table := match fromSnap with
        | some n => d.snaps n
        | none => some d.head.table
      match table with
      | some t => { disks := fun j => if j = dst then some { head := ⟨t, d.head.seq⟩, snaps := fun _ => none }
                                       else f.disks j }
      | none => f
    | _, _ => f

def fleetRun (f : Fleet) (inputs : List FleetInput) : Fleet := inputs.foldl fleetStep f

/-- A branch never affects its source: whatever happens on other disks, and branching from it,
leaves the source disk as it was. -/
theorem branch_isolated (f : Fleet) (src : Nat) (inputs : List FleetInput)
    (notSrc : ∀ i ∈ inputs, match i with | .on k _ => k ≠ src | .branch _ dst _ => dst ≠ src) :
    (fleetRun f inputs).disks src = f.disks src := by
  induction inputs generalizing f with
  | nil => rfl
  | cons i rest ih =>
    simp only [fleetRun, List.foldl_cons] at ih ⊢
    rw [ih _ (fun j hj => notSrc j (List.mem_cons_of_mem _ hj))]
    have hi := notSrc i List.mem_cons_self
    cases i with
    | on k inp =>
      simp only at hi
      simp only [fleetStep]
      split
      · simp [Ne.symm hi]
      · rfl
    | branch s dst fs =>
      simp only at hi
      simp only [fleetStep]
      split
      · split
        · simp [Ne.symm hi]
        · rfl
      · rfl

end FileSystem.Snap
