/-!
The write-ahead log of one disk and what survives a crash (`src/server/disk.rs`: `append`,
`wait_durable`, `run_uploader`, `open`, `replay`).

The log is a list of records; a record's seq is its position. Three prefixes matter:
- `synced`: the local prefix on stable storage (the truth a power loss keeps).
- `uploaded`: the prefix in the object store (durable by the store's contract).
- `claim`: what the server believes is durable (`SyncState::synced_seq`).
`acked` is ghost state: the highest seq a caller was told is durable.

Crashes are inputs. A process crash keeps every written byte (the page cache survives); a
power loss keeps the synced prefix and any longer prefix of what was written, never a hole
(`segment::parse` stops at the first torn record). `syncAtOpen` says whether recovery fsyncs
the local log it replays: the code does (`Disk::open`, the F1 fix); `false` is the code before.
-/

namespace FileSystem.Wal

structure Config where
  /-- Recovery fsyncs the replayed local log before it believes it durable. -/
  syncAtOpen : Bool
  /-- Fault: `wait_durable` believes a sync it never made. -/
  ackEarly : Bool := false

structure Wal where
  log : List Nat
  synced : Nat
  claim : Nat
  uploaded : Nat
  acked : Nat
  failed : Bool
  deriving Repr, DecidableEq

inductive Input where
  /-- A commit appends a record; with `durable` its caller waits for `wait_durable`. -/
  | commit (r : Nat) (durable : Bool)
  /-- A resent commit id the disk applied before (`resent`, disk.rs:1391): it waits for the head. -/
  | resend (durable : Bool)
  /-- The uploader put the first `k` records in the store and marked them synced (disk.rs:1697). -/
  | upload (k : Nat)
  /-- An fsync of the log failed: the disk is fenced (disk.rs:1988). -/
  | syncFail
  /-- The process dies and starts again; written bytes stay in the page cache. -/
  | processCrash
  /-- The machine loses power: the local log keeps the synced prefix and maybe more. -/
  | powerLoss (keep : Nat)
  deriving Repr

def empty : Wal := { log := [], synced := 0, claim := 0, uploaded := 0, acked := 0, failed := false }

/-- `wait_durable(seq)`: answers at once when the server believes it synced that far, else
syncs every log file and believes the head durable. -/
def waitDurable (c : Config) (w : Wal) (seq : Nat) : Wal :=
  if w.failed then w
  else if seq ≤ w.claim then { w with acked := max w.acked seq }
  else if c.ackEarly then { w with claim := w.log.length, acked := max w.acked seq }
  else { w with synced := w.log.length, claim := w.log.length, acked := max w.acked seq }

/-- What recovery rebuilds after a power loss: the store's prefix, then the local records
after it (`open` deletes local logs the store already has, disk.rs:681). -/
def recoverAfterPowerLoss (w : Wal) (keep : Nat) : Wal :=
  let kept := min w.log.length (max w.synced keep)
  let n := max w.uploaded kept
  { log := w.log.take n, synced := n, claim := n, uploaded := min w.uploaded n,
    acked := w.acked, failed := false }

def step (c : Config) (w : Wal) : Input → Wal
  | .commit r durable =>
    if w.failed then w
    else
      let w1 := { w with log := w.log ++ [r] }
      if durable then waitDurable c w1 w1.log.length else w1
  | .resend durable => if durable then waitDurable c w w.log.length else w
  | .upload k =>
    let k := min k w.log.length
    { w with uploaded := max w.uploaded k, claim := max w.claim k }
  | .syncFail => { w with failed := true }
  | .processCrash =>
    { w with synced := if c.syncAtOpen then w.log.length else w.synced,
             claim := w.log.length, failed := false }
  | .powerLoss keep => recoverAfterPowerLoss w keep

def run (c : Config) (w : Wal) (inputs : List Input) : Wal :=
  inputs.foldl (step c) w

/-- What the server holds as durable really is: on stable storage or in the store. -/
def Inv (w : Wal) : Prop :=
  w.synced ≤ w.log.length ∧ w.uploaded ≤ w.log.length ∧ w.claim ≤ w.log.length ∧
    w.claim ≤ max w.synced w.uploaded ∧ w.acked ≤ w.claim

theorem inv_empty : Inv empty := by simp [Inv, empty]

theorem inv_waitDurable {w : Wal} (h : Inv w) (seq : Nat) (hs : seq ≤ w.log.length) :
    Inv (waitDurable { syncAtOpen := true } w seq) := by
  unfold waitDurable
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  split
  · exact ⟨h1, h2, h3, h4, h5⟩
  · split
    · simp only [Inv]; omega
    · simp only [Inv, Bool.false_eq_true, ite_false]; omega

theorem inv_step {w : Wal} (h : Inv w) (i : Input) : Inv (step { syncAtOpen := true } w i) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases i with
  | commit r durable =>
    simp only [step]
    split
    · exact ⟨h1, h2, h3, h4, h5⟩
    · have hw : Inv { w with log := w.log ++ [r] } := by
        simp only [Inv, List.length_append, List.length_singleton]; omega
      split
      · exact inv_waitDurable hw _ (Nat.le_refl _)
      · exact hw
  | resend durable =>
    simp only [step]
    split
    · exact inv_waitDurable ⟨h1, h2, h3, h4, h5⟩ _ (Nat.le_refl _)
    · exact ⟨h1, h2, h3, h4, h5⟩
  | upload k => simp only [step, Inv]; omega
  | syncFail => exact ⟨h1, h2, h3, h4, h5⟩
  | processCrash => simp only [step, Inv, ite_true]; omega
  | powerLoss keep =>
    simp only [step, recoverAfterPowerLoss, Inv, List.length_take]; omega

theorem inv_run {w : Wal} (h : Inv w) (inputs : List Input) :
    Inv (run { syncAtOpen := true } w inputs) := by
  induction inputs generalizing w with
  | nil => exact h
  | cons i rest ih => exact ih (inv_step h i)

/-- Durability: after any inputs, whatever a power loss keeps, every seq acknowledged as
durable is still there, and what is there is a prefix of what was committed. -/
theorem acked_survives (inputs : List Input) (keep : Nat) :
    (run { syncAtOpen := true } empty inputs).acked ≤
        (recoverAfterPowerLoss (run { syncAtOpen := true } empty inputs) keep).log.length ∧
      ∃ n, (recoverAfterPowerLoss (run { syncAtOpen := true } empty inputs) keep).log =
        (run { syncAtOpen := true } empty inputs).log.take n := by
  generalize hw : run { syncAtOpen := true } empty inputs = w
  have inv := inv_run inv_empty inputs
  rw [hw] at inv
  obtain ⟨h1, h2, h3, h4, h5⟩ := inv
  refine ⟨?_, _, rfl⟩
  simp only [recoverAfterPowerLoss, List.length_take]
  omega

/-- Commits alone, no crash, build any log. -/
theorem commits_build (rs : List Nat) :
    (run { syncAtOpen := true } empty (rs.map (fun r => Input.commit r false))).log = rs := by
  suffices ∀ (w : Wal), w.failed = false →
      (run { syncAtOpen := true } w (rs.map (fun r => Input.commit r false))).log = w.log ++ rs by
    simpa [empty] using this empty rfl
  induction rs with
  | nil => intro w _; simp [run]
  | cons r rest ih =>
    intro w hf
    simp only [List.map_cons, run, List.foldl_cons]
    have := ih { w with log := w.log ++ [r], failed := false } rfl
    simp only [run] at this
    simp only [step, hf, Bool.false_eq_true, ite_false]
    rw [this]
    simp

/-- Recovery yields a state reachable without the crash: the log it rebuilds is one that
commits alone produce. -/
theorem recovery_reachable (inputs : List Input) (keep : Nat) :
    ∃ plain : List Input,
      (∀ i ∈ plain, ∃ r, i = .commit r false) ∧
      (run { syncAtOpen := true } empty plain).log =
        (recoverAfterPowerLoss (run { syncAtOpen := true } empty inputs) keep).log :=
  ⟨_ , fun i hi => by
      simp only [List.mem_map] at hi
      obtain ⟨r, _, e⟩ := hi
      exact ⟨r, e.symm⟩,
   commits_build _⟩

/-- Non-vacuity: a durable commit is acknowledged and survives a power loss that keeps nothing
beyond the synced prefix. -/
theorem durable_commit_acked :
    let w := run { syncAtOpen := true } empty [.commit 7 true]
    w.acked = 1 ∧ (recoverAfterPowerLoss w 0).log = [7] :=
  ⟨rfl, rfl⟩

end FileSystem.Wal

namespace FileSystem.Clock

/-!
The commit clock (`Disk::append`, `Disk::open`). A record's time is `max(now, clock + 1)`.
After a restart the clock starts from the latest replayed record (`fromAll`, the F5 fix), or
before the fix from the latest ctime in the table, which only records that stamp an inode
raise. Snapshot and snapshot-delete records, plain bookkeeping and a restore that changes
nothing stamp none.
-/

/-- One record: its time and whether it gave some inode that time as ctime. -/
structure Rec where
  time : Nat
  stamps : Bool
  deriving Repr, DecidableEq

structure State where
  recs : List Rec
  clock : Nat
  deriving Repr, DecidableEq

inductive Input where
  | record (now : Nat) (stamps : Bool)
  | restart
  deriving Repr

/-- The latest time of a record that stamped an inode: the latest ctime after a restart. -/
def latestCtime (rs : List Rec) : Nat :=
  rs.foldl (fun acc r => if r.stamps then max acc r.time else acc) 0

def latestTime (rs : List Rec) : Nat :=
  rs.foldl (fun acc r => max acc r.time) 0

/-- `fromAll` is the fix: the clock restarts from the latest record of any kind. -/
def step (fromAll : Bool) (s : State) : Input → State
  | .record now stamps =>
    let t := max now (s.clock + 1)
    { recs := s.recs ++ [{ time := t, stamps := stamps }], clock := t }
  | .restart =>
    { s with clock := if fromAll then latestTime s.recs else latestCtime s.recs }

def run (fromAll : Bool) (inputs : List Input) : State :=
  inputs.foldl (step fromAll) { recs := [], clock := 0 }

theorem foldl_max_ge (rs : List Rec) (f : Rec → Nat) (a : Nat) :
    a ≤ rs.foldl (fun acc r => max acc (f r)) a ∧
      ∀ r ∈ rs, f r ≤ rs.foldl (fun acc r => max acc (f r)) a := by
  induction rs generalizing a with
  | nil => simp
  | cons r rest ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (max a (f r))
    exact ⟨Nat.le_trans (Nat.le_max_left _ _) h1, Nat.le_trans (Nat.le_max_right _ _) h1, h2⟩

theorem latestCtime_ge (rs : List Rec) : ∀ r ∈ rs, r.stamps = true → r.time ≤ latestCtime rs := by
  have key : ∀ (rs : List Rec) (a : Nat), a ≤ rs.foldl (fun acc r => if r.stamps then max acc r.time else acc) a ∧
      ∀ r ∈ rs, r.stamps = true → r.time ≤ rs.foldl (fun acc r => if r.stamps then max acc r.time else acc) a := by
    intro rs
    induction rs with
    | nil => simp
    | cons r rest ih =>
      intro a
      simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      by_cases hs : r.stamps = true
      · simp only [hs, ite_true]
        obtain ⟨h1, h2⟩ := ih (max a r.time)
        exact ⟨Nat.le_trans (Nat.le_max_left _ _) h1,
               fun _ => Nat.le_trans (Nat.le_max_right _ _) h1, h2⟩
      · simp only [hs, Bool.false_eq_true, ite_false]
        obtain ⟨h1, h2⟩ := ih a
        exact ⟨h1, fun e => e.elim, h2⟩
  exact (key rs 0).2

/-- The clock never falls below the time of a record that stamped an inode, across restarts. -/
def CtimeInv (s : State) : Prop := ∀ r ∈ s.recs, r.stamps = true → r.time ≤ s.clock

theorem ctimeInv_step (fromAll : Bool) {s : State} (h : CtimeInv s) (i : Input) :
    CtimeInv (step fromAll s i) := by
  cases i with
  | record now stamps =>
    intro r hr hs
    simp only [step, List.mem_append, List.mem_singleton] at hr ⊢
    rcases hr with hr | hr
    · exact Nat.le_trans (h r hr hs) (by omega)
    · subst hr; exact Nat.le_refl _
  | restart =>
    intro r hr hs
    simp only [step] at hr ⊢
    split
    · exact (foldl_max_ge s.recs Rec.time 0).2 r hr
    · exact latestCtime_ge s.recs r hr hs

theorem ctimeInv_run (fromAll : Bool) (inputs : List Input) : CtimeInv (run fromAll inputs) := by
  unfold run
  suffices ∀ s, CtimeInv s → CtimeInv (inputs.foldl (step fromAll) s) from
    this _ (fun r hr => by cases hr)
  induction inputs with
  | nil => intro s h; exact h
  | cons i rest ih => intro s h; exact ih _ (ctimeInv_step fromAll h i)

/-- A new record, even right after a restart, is later than every ctime the table holds, so a
changed inode always gets a version it never had (what `if_version` relies on). -/
theorem new_record_after_every_ctime (inputs : List Input) (now : Nat) (stamps : Bool) :
    ∀ r ∈ (run false inputs).recs, r.stamps = true →
      r.time < (step false (run false inputs) (.record now stamps)).clock := by
  intro r hr hs
  have := ctimeInv_run false inputs r hr hs
  simp only [step]
  omega

/-- With the clock restarted from every record, record times strictly increase across restarts. -/
def AllInv (s : State) : Prop := ∀ r ∈ s.recs, r.time ≤ s.clock

theorem allInv_run (inputs : List Input) : AllInv (run true inputs) := by
  unfold run
  suffices ∀ s, AllInv s → AllInv (inputs.foldl (step true) s) from
    this _ (fun r hr => by cases hr)
  induction inputs with
  | nil => intro s h; exact h
  | cons i rest ih =>
    intro s h
    apply ih
    cases i with
    | record now stamps =>
      intro r hr
      simp only [step, List.mem_append, List.mem_singleton] at hr ⊢
      rcases hr with hr | hr
      · exact Nat.le_trans (h r hr) (by omega)
      · subst hr; exact Nat.le_refl _
    | restart =>
      intro r hr
      exact (foldl_max_ge s.recs Rec.time 0).2 r hr

theorem fixed_clock_strictly_monotonic (inputs : List Input) (now : Nat) (stamps : Bool) :
    ∀ r ∈ (run true inputs).recs, r.time < (step true (run true inputs) (.record now stamps)).clock := by
  intro r hr
  have := allInv_run inputs r hr
  simp only [step]
  omega

end FileSystem.Clock
