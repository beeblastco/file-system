/-!
Removed files that a mount may still have open (`src/server/orphans.rs`). A removed file stays
readable while some mount may hold it: the mount has not pulled past the removal, or its last
pull listed the file as held. A mount that dropped without a goodbye keeps that for the grace.

Not modelled: `Disk::flush` drops every orphan on shutdown and before a plain disk is deleted
(disk.rs:486), and a restore makes no orphans (orphans.rs:3); both are listed in README.
-/

namespace FileSystem.Orphans

def GRACE : Nat := 5000

structure Mount where
  client : Nat
  connections : Nat
  holding : List Nat
  left : Option Nat
  since : Nat
  deriving Repr, DecidableEq

structure State where
  files : List (Nat × Nat)
  mounts : List Mount
  deriving Repr, DecidableEq

def holds (ino removed : Nat) (m : Mount) : Bool := decide (m.since < removed) || m.holding.contains ino

def alive (now : Nat) (m : Mount) : Bool :=
  match m.left with
  | none => true
  | some l => decide (now < l + GRACE)

namespace State

/-- `prune`: mounts gone for the grace are forgotten, then every file no mount can read. -/
def prune (s : State) (now : Nat) : State :=
  let mounts := s.mounts.filter (alive now)
  { mounts := mounts, files := s.files.filter (fun f => mounts.any (holds f.1 f.2)) }

def joined (s : State) (c head : Nat) : State :=
  match s.mounts.find? (·.client == c) with
  | some _ => { s with mounts := s.mounts.map (fun (m : Mount) =>
      if m.client == c then { m with connections := m.connections + 1, left := none } else m) }
  | none => { s with mounts := { client := c, connections := 1, holding := [], left := none,
                                 since := head } :: s.mounts }

def left (s : State) (c : Nat) (clean : Bool) (now : Nat) : State :=
  let s1 := { s with mounts := s.mounts.filterMap (fun (m : Mount) =>
    if m.client == c then
      let m := { m with connections := m.connections - 1 }
      if m.connections == 0 then (if clean then none else some { m with left := some now })
      else some m
    else some m) }
  s1.prune now

def pulled (s : State) (c since : Nat) (holding : List Nat) (now : Nat) : State :=
  let s1 := { s with mounts := s.mounts.map (fun (m : Mount) =>
    if m.client == c then { m with since := since, holding := holding } else m) }
  s1.prune now

def removed (s : State) (ino seq now : Nat) : State :=
  ({ s with files := (ino, seq) :: s.files.filter (·.1 != ino) }).prune now

def view (s : State) (ino : Nat) : Option Nat := (s.files.find? (·.1 == ino)).map (·.2)

end State

inductive Input where
  | joined (c head : Nat)
  | left (c : Nat) (clean : Bool) (now : Nat)
  | pulled (c since : Nat) (holding : List Nat) (now : Nat)
  | removed (ino seq now : Nat)
  deriving Repr

def step (s : State) : Input → State
  | .joined c head => s.joined c head
  | .left c clean now => s.left c clean now
  | .pulled c since holding now => s.pulled c since holding now
  | .removed ino seq now => s.removed ino seq now

def client : Input → Option Nat
  | .joined c _ => some c
  | .left c _ _ => some c
  | .pulled c _ _ _ => some c
  | .removed _ _ _ => none

/-- A prune keeps a file exactly while a mount that is still around holds it. -/
theorem State.prune_keeps (s : State) (now ino r : Nat) :
    (ino, r) ∈ (s.prune now).files ↔
      (ino, r) ∈ s.files ∧ ∃ m ∈ s.mounts, alive now m = true ∧ holds ino r m = true := by
  simp only [State.prune, List.mem_filter, List.any_eq_true]
  constructor
  · rintro ⟨hf, m, ⟨hm, ha⟩, hh⟩
    exact ⟨hf, m, hm, ha, hh⟩
  · rintro ⟨hf, m, hm, ha, hh⟩
    exact ⟨hf, m, ⟨hm, ha⟩, hh⟩

/-- A file goes at the next prune once no mount still around holds it. -/
theorem freed_when_unheld (s : State) (now ino r : Nat)
    (none_hold : ∀ m ∈ s.mounts, alive now m = true → holds ino r m = false) :
    (ino, r) ∉ (s.prune now).files := by
  intro hin
  obtain ⟨_, m, hm, ha, hh⟩ := (State.prune_keeps s now ino r).1 hin
  rw [none_hold m hm ha] at hh
  cases hh

/-- A connected mount that holds a removed file keeps it readable through anything other
clients do: joins, goodbyes, pulls and more removals. -/
theorem held_survives (s : State) (m : Mount) (hm : m ∈ s.mounts) (conn : m.left = none)
    (ino r : Nat) (hf : (ino, r) ∈ s.files) (hold : holds ino r m = true)
    (i : Input) (other : client i ≠ some m.client)
    (fresh : match i with | .removed ino' _ _ => ino' ≠ ino | _ => True) :
    (ino, r) ∈ (step s i).files ∧ m ∈ (step s i).mounts := by
  have alive_m : ∀ now, alive now m = true := by intro now; simp [alive, conn]
  cases i with
  | joined c head =>
    simp only [client, ne_eq, Option.some.injEq] at other
    simp only [step, State.joined]
    split
    · refine ⟨hf, ?_⟩
      have : (if m.client == c then { m with connections := m.connections + 1, left := none } else m) = m := by
        simp [Ne.symm other, other]
      rw [← this]; exact List.mem_map_of_mem hm
    · exact ⟨hf, List.mem_cons_of_mem _ hm⟩
  | left c clean now =>
    simp only [client, ne_eq, Option.some.injEq] at other
    simp only [step, State.left]
    have keep : m ∈ s.mounts.filterMap (fun m =>
        if m.client == c then
          let m := { m with connections := m.connections - 1 }
          if m.connections == 0 then (if clean then none else some { m with left := some now })
          else some m
        else some m) := List.mem_filterMap.2 ⟨m, hm, by simp [Ne.symm other]⟩
    refine ⟨(State.prune_keeps _ now ino r).2 ⟨hf, m, keep, alive_m now, hold⟩, ?_⟩
    exact List.mem_filter.2 ⟨keep, alive_m now⟩
  | pulled c since holding now =>
    simp only [client, ne_eq, Option.some.injEq] at other
    simp only [step, State.pulled]
    have keep : m ∈ s.mounts.map (fun x =>
        if x.client == c then { x with since := since, holding := holding } else x) := by
      have : (if m.client == c then { m with since := since, holding := holding } else m) = m := by
        simp [Ne.symm other]
      rw [← this]; exact List.mem_map_of_mem hm
    refine ⟨(State.prune_keeps _ now ino r).2 ⟨hf, m, keep, alive_m now, hold⟩, ?_⟩
    exact List.mem_filter.2 ⟨keep, alive_m now⟩
  | removed ino' seq now =>
    simp only at fresh
    simp only [step, State.removed]
    refine ⟨(State.prune_keeps _ now ino r).2 ⟨?_, m, hm, alive_m now, hold⟩, List.mem_filter.2 ⟨hm, alive_m now⟩⟩
    simp only [List.mem_cons, List.mem_filter, Prod.mk.injEq]
    right
    exact ⟨hf, by simp [Ne.symm fresh]⟩

end FileSystem.Orphans
