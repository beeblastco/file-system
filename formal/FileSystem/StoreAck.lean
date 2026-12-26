/-!
Store-durable acknowledgement and fencing between servers (`src/server/disk.rs`: `Ack::Store`,
`wait_stored`, `upload`, `claim`, `checkpoint`, `sweep`, `recover_from_store`).

A disk's history in the store is a chain of segment objects, each named by the seq of its first
record, behind a checkpoint that covers a prefix of it. `log` is that history: what a server
that recovers from the store alone gets. Any number of servers run on one store. Opening a disk
claims it (`owner`) and starts from the history as it is then (`base` is its length). A server
ships its commits as one segment named `base`, put on the condition that no object has that
name (`PutMode::Create`), then reads the owner record; with `Ack::Store` its commits are
acknowledged only after both. Any live server may write a checkpoint at the point it reached,
and garbage collection deletes every segment the newest checkpoint covers, which frees its
name: a later put under that name lands outside the history (`strays`), which recovery skips.

`acked` is ghost state: every record a caller was told is durable, with its seq. Losing a
server's data dir (`lose`) drops all it has not put. The store keeps what was put (A2).

Not modelled: the content of a checkpoint (a prefix of `log`), a put that answers an error
after it landed, and the retry that then finds its own segment under the name. Nor that a segment
is replaced: `upload` puts its own over one of an earlier run that landed after this server had
claimed the disk, and `recover_from_store` cuts off what an earlier run has in one after the latest
began. `tests/server.rs` checks both (`m2_a_late_upload_*`, `a_late_segment_*`).
-/

namespace FileSystem.StoreAck

structure Config where
  /-- `Ack::Store`. False acknowledges a commit once the server's own log holds it. -/
  storeAck : Bool := true
  /-- Fault: the owner is read before the put instead of after it. -/
  checkFirst : Bool := false
  /-- Fault: a segment is put whatever has that name already. -/
  blind : Bool := false

structure Srv where
  alive : Bool
  /-- The length of the history this server builds on: the name of its next segment. -/
  base : Nat
  /-- Commits not put yet. -/
  pending : List Nat
  /-- Commits put, waiting for the owner read. -/
  flight : List Nat
  /-- `checkFirst` only: the owner read said this server, and the put is next. -/
  checked : Bool
  deriving DecidableEq, Repr

def Srv.dead : Srv := { alive := false, base := 0, pending := [], flight := [], checked := false }

/-- A server past what it put. -/
def Srv.done (s : Srv) : Srv := { s with base := s.base + s.flight.length, flight := [], checked := false }

structure State where
  log : List Nat
  /-- Segment objects of the history, as (name, records). -/
  segs : List (Nat × Nat)
  /-- Names of segment objects outside the history. -/
  strays : List Nat
  ckpt : Nat
  owner : Option Nat
  srv : Nat → Srv
  acked : List (Nat × Nat)

inductive Input where
  /-- Server `i` opens the disk: claims it and recovers the history from the store. -/
  | open (i : Nat)
  | commit (i r : Nat)
  | put (i : Nat)
  /-- Server `i` reads the owner record. -/
  | check (i : Nat)
  | checkpoint (i : Nat)
  | gc
  /-- Server `i` and its whole data dir are gone. -/
  | lose (i : Nat)
  deriving Repr

def init : State :=
  { log := [], segs := [], strays := [], ckpt := 0, owner := none, srv := fun _ => Srv.dead,
    acked := [] }

def setSrv (st : State) (i : Nat) (s : Srv) : State :=
  { st with srv := fun j => if j = i then s else st.srv j }

/-- `recs` with their seqs, the first at `start`. -/
def indexed : Nat → List Nat → List (Nat × Nat)
  | _, [] => []
  | start, r :: rs => (start, r) :: indexed (start + 1) rs

/-- A segment named `n` with `recs`: none when the conditional put finds the name taken. -/
def putAt (c : Config) (st : State) (n : Nat) (recs : List Nat) : Option State :=
  if c.blind then some { st with log := st.log.take n ++ recs, segs := (n, recs.length) :: st.segs }
  else if st.segs.any (·.1 == n) || st.strays.contains n then none
  else if n = st.log.length then
    some { st with log := st.log ++ recs, segs := (n, recs.length) :: st.segs }
  else some { st with strays := n :: st.strays }

def fence (st : State) (i : Nat) : State := setSrv st i Srv.dead

/-- Server `i` is done with what it put: its base moves past it, and with `Ack::Store` it is
acknowledged. -/
def finish (c : Config) (st : State) (i : Nat) : State :=
  let s := st.srv i
  let st' := setSrv st i s.done
  if c.storeAck then { st' with acked := st.acked ++ indexed s.base s.flight } else st'

def step (c : Config) (st : State) : Input → State
  | .open i =>
    { setSrv st i { alive := true, base := st.log.length, pending := [], flight := [],
                    checked := false } with owner := some i }
  | .commit i r =>
    let s := st.srv i
    if !s.alive then st
    else
      let st' := setSrv st i { s with pending := s.pending ++ [r] }
      if c.storeAck then st'
      else { st' with acked := st.acked ++ [(s.base + s.flight.length + s.pending.length, r)] }
  | .put i =>
    let s := st.srv i
    if !s.alive || s.pending.isEmpty || !s.flight.isEmpty || (c.checkFirst && !s.checked) then st
    else
      match putAt c st s.base s.pending with
      | none => fence st i
      | some st' =>
        let st'' := setSrv st' i { s with pending := [], flight := s.pending }
        if c.checkFirst then finish c st'' i else st''
  | .check i =>
    let s := st.srv i
    if !s.alive then st
    else if c.checkFirst then
      if s.flight.isEmpty && !s.checked then
        (if st.owner = some i then setSrv st i { s with checked := true } else fence st i)
      else st
    else if s.flight.isEmpty then st
    else if st.owner = some i then finish c st i
    else fence st i
  | .checkpoint i =>
    if (st.srv i).alive then { st with ckpt := max st.ckpt (st.srv i).base } else st
  | .gc => { st with segs := st.segs.filter (fun p => decide (st.ckpt < p.1 + p.2)) }
  | .lose i => fence st i

def run (c : Config) (st : State) (inputs : List Input) : State :=
  inputs.foldl (step c) st

/-- Every acknowledged record is the history's record at its seq. -/
def AckedInLog (st : State) : Prop := ∀ p ∈ st.acked, st.log[p.1]? = some p.2

/-- What the code keeps true with `Ack::Store`, the put conditional and the owner read after
it. -/
structure Inv (st : State) : Prop where
  acked : AckedInLog st
  bases : ∀ i, (st.srv i).alive = true → (st.srv i).base ≤ st.log.length
  ckptLe : st.ckpt ≤ st.log.length
  noChecked : ∀ i, (st.srv i).checked = false
  deadEmpty : ∀ i, (st.srv i).alive = false → (st.srv i).flight = []
  ownerCkpt : ∀ o, st.owner = some o → (st.srv o).alive = true → st.ckpt ≤ (st.srv o).base
  ownerAhead : ∀ o, st.owner = some o → (st.srv o).alive = true →
    ∀ i, (st.srv i).alive = true → (st.srv i).base ≤ (st.srv o).base
  /-- With nothing in flight, the owner's base is the end of the history or names a segment of
  it. -/
  ownerName : ∀ o, st.owner = some o → (st.srv o).alive = true → (st.srv o).flight = [] →
    (st.srv o).base = st.log.length ∨ ∃ len, ((st.srv o).base, len) ∈ st.segs ∧ 0 < len
  /-- What the owner has in flight is the end of the history. -/
  ownerFlight : ∀ o, st.owner = some o → (st.srv o).alive = true → (st.srv o).flight ≠ [] →
    st.log = st.log.take (st.srv o).base ++ (st.srv o).flight ∧
      (st.srv o).base + (st.srv o).flight.length = st.log.length ∧
      ((st.srv o).base, (st.srv o).flight.length) ∈ st.segs

/-- The configuration of the code. -/
def code : Config := {}

@[simp] theorem code_storeAck : code.storeAck = true := rfl
@[simp] theorem code_checkFirst : code.checkFirst = false := rfl
@[simp] theorem code_blind : code.blind = false := rfl

theorem indexed_mem : ∀ (start : Nat) (recs : List Nat) (p : Nat × Nat), p ∈ indexed start recs →
    ∃ k, p.1 = start + k ∧ recs[k]? = some p.2
  | _, [], p, h => by simp [indexed] at h
  | start, r :: rs, p, h => by
    simp only [indexed, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨0, by rw [h]; rfl, by rw [h]; rfl⟩
    · obtain ⟨k, hk, hr⟩ := indexed_mem (start + 1) rs p h
      exact ⟨k + 1, by omega, by simpa using hr⟩

/-- Records acknowledged at the end of a history built of `take base ++ recs` are its records. -/
theorem indexed_in_log (log recs : List Nat) (base : Nat) (hb : base ≤ log.length)
    (hl : log = log.take base ++ recs) : ∀ p ∈ indexed base recs, log[p.1]? = some p.2 := by
  intro p hp
  obtain ⟨k, hk, hr⟩ := indexed_mem base recs p hp
  rw [hk, hl, List.getElem?_append_right (by simp; omega)]
  have : base + k - (List.take base log).length = k := by simp; omega
  rw [this, hr]

theorem take_append_get (log : List Nat) (n : Nat) (recs : List Nat) (k : Nat) (hk : k < n)
    (hn : n ≤ log.length) : (log.take n ++ recs)[k]? = log[k]? := by
  rw [List.getElem?_append_left (by simp; omega)]
  simp [hk]

theorem inv_init : Inv init := by
  constructor <;> simp [init, AckedInLog, Srv.dead]

theorem srv_setSrv (st : State) (i j : Nat) (s : Srv) :
    (setSrv st i s).srv j = if j = i then s else st.srv j := rfl

@[simp] theorem setSrv_log (st : State) (i : Nat) (s : Srv) : (setSrv st i s).log = st.log := rfl
@[simp] theorem setSrv_segs (st : State) (i : Nat) (s : Srv) : (setSrv st i s).segs = st.segs := rfl
@[simp] theorem setSrv_ckpt (st : State) (i : Nat) (s : Srv) : (setSrv st i s).ckpt = st.ckpt := rfl
@[simp] theorem setSrv_owner (st : State) (i : Nat) (s : Srv) :
    (setSrv st i s).owner = st.owner := rfl
@[simp] theorem setSrv_acked (st : State) (i : Nat) (s : Srv) :
    (setSrv st i s).acked = st.acked := rfl

/-- Changing one server's record keeps the invariant when the new record meets it. -/
theorem inv_setSrv {st : State} (h : Inv st) (i : Nat) (s : Srv)
    (hb : s.alive = true → s.base ≤ st.log.length)
    (hc : s.checked = false)
    (hd : s.alive = false → s.flight = [])
    (hoc : st.owner = some i → s.alive = true → st.ckpt ≤ s.base)
    (hoa : st.owner = some i → s.alive = true →
      ∀ j, j ≠ i → (st.srv j).alive = true → (st.srv j).base ≤ s.base)
    (hob : ∀ o, st.owner = some o → o ≠ i → (st.srv o).alive = true → s.alive = true →
      s.base ≤ (st.srv o).base)
    (hon : st.owner = some i → s.alive = true → s.flight = [] →
      s.base = st.log.length ∨ ∃ len, (s.base, len) ∈ st.segs ∧ 0 < len)
    (hof : st.owner = some i → s.alive = true → s.flight ≠ [] →
      st.log = st.log.take s.base ++ s.flight ∧ s.base + s.flight.length = st.log.length ∧
        (s.base, s.flight.length) ∈ st.segs) :
    Inv (setSrv st i s) := by
  obtain ⟨hA, hB, hC, hN, hD, hOC, hOA, hON, hOF⟩ := h
  refine ⟨hA, ?_, hC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [srv_setSrv] at hj ⊢
    by_cases hji : j = i
    · simp only [hji, ite_true] at hj ⊢; exact hb hj
    · simp only [hji, ite_false] at hj ⊢; exact hB j hj
  · intro j
    rw [srv_setSrv]
    by_cases hji : j = i
    · simp only [hji, ite_true]; exact hc
    · simp only [hji, ite_false]; exact hN j
  · intro j hj
    rw [srv_setSrv] at hj ⊢
    by_cases hji : j = i
    · simp only [hji, ite_true] at hj ⊢; exact hd hj
    · simp only [hji, ite_false] at hj ⊢; exact hD j hj
  · intro o ho ha
    rw [srv_setSrv] at ha ⊢
    by_cases hoi : o = i
    · subst hoi; simp only [ite_true] at ha ⊢; exact hoc ho ha
    · simp only [hoi, ite_false] at ha ⊢; exact hOC o ho ha
  · intro o ho ha j hj
    rw [srv_setSrv] at ha hj ⊢
    rw [srv_setSrv]
    by_cases hoi : o = i
    · subst hoi
      simp only [ite_true] at ha ⊢
      by_cases hji : j = o
      · simp only [hji, ite_true]; exact Nat.le_refl _
      · simp only [hji, ite_false] at hj ⊢; exact hoa ho ha j hji hj
    · simp only [hoi, ite_false] at ha ⊢
      by_cases hji : j = i
      · simp only [hji, ite_true] at hj ⊢; exact hob o ho hoi ha hj
      · simp only [hji, ite_false] at hj ⊢; exact hOA o ho ha j hj
  · intro o ho ha hf
    rw [srv_setSrv] at ha hf ⊢
    by_cases hoi : o = i
    · subst hoi; simp only [ite_true] at ha hf ⊢; exact hon ho ha hf
    · simp only [hoi, ite_false] at ha hf ⊢; exact hON o ho ha hf
  · intro o ho ha hf
    rw [srv_setSrv] at ha hf ⊢
    by_cases hoi : o = i
    · subst hoi; simp only [ite_true] at ha hf ⊢; exact hof ho ha hf
    · simp only [hoi, ite_false] at ha hf ⊢; exact hOF o ho ha hf

theorem inv_fence {st : State} (h : Inv st) (i : Nat) : Inv (fence st i) :=
  inv_setSrv h i Srv.dead (by simp [Srv.dead]) rfl (fun _ => rfl) (by simp [Srv.dead])
    (by simp [Srv.dead]) (by simp [Srv.dead]) (by simp [Srv.dead]) (by simp [Srv.dead])

theorem acked_grow {log : List Nat} {acked : List (Nat × Nat)}
    (h : ∀ p ∈ acked, log[p.1]? = some p.2) (more : List Nat) :
    ∀ p ∈ acked, (log ++ more)[p.1]? = some p.2 := by
  intro p hp
  have := h p hp
  rw [List.getElem?_append_left]
  · exact this
  · exact (List.getElem?_eq_some_iff.mp this).1

theorem inv_open {st : State} (h : Inv st) (i : Nat) : Inv (step code st (.open i)) := by
  obtain ⟨hA, hB, hC, hN, hD, hOC, hOA, hON, hOF⟩ := h
  simp only [step]
  refine ⟨hA, ?_, hC, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [srv_setSrv, setSrv_log, setSrv_ckpt, setSrv_segs]
  · intro j hj
    by_cases hji : j = i
    · simp [hji]
    · simp only [hji, ite_false] at hj ⊢; exact hB j hj
  · intro j
    by_cases hji : j = i
    · simp [hji]
    · simp only [hji, ite_false]; exact hN j
  · intro j hj
    by_cases hji : j = i
    · simp [hji] at hj
    · simp only [hji, ite_false] at hj ⊢; exact hD j hj
  · intro o ho _
    cases ho; simpa using hC
  · intro o ho _ j hj
    cases ho
    simp only [ite_true]
    by_cases hji : j = i
    · simp [hji]
    · simp only [hji, ite_false] at hj ⊢; exact hB j hj
  · intro o ho _ _
    cases ho; simp
  · intro o ho _ hf
    cases ho; simp at hf

theorem inv_commit {st : State} (h : Inv st) (i r : Nat) : Inv (step code st (.commit i r)) := by
  simp only [step, code]
  split
  · exact h
  · simp only [ite_true]
    have hi := h
    obtain ⟨hA, hB, hC, hN, hD, hOC, hOA, hON, hOF⟩ := hi
    exact inv_setSrv h i _ (hB i) (hN i) (hD i) (hOC i) (fun ho ha j _ hj => hOA i ho ha j hj)
      (fun o ho _ hoa ha => hOA o ho hoa i ha) (hON i) (hOF i)

theorem inv_strays {st : State} (h : Inv st) (n : Nat) : Inv { st with strays := n :: st.strays } :=
  ⟨h.acked, h.bases, h.ckptLe, h.noChecked, h.deadEmpty, h.ownerCkpt, h.ownerAhead, h.ownerName,
    h.ownerFlight⟩

theorem inv_acked {st : State} (h : Inv st) (more : List (Nat × Nat))
    (hm : ∀ p ∈ more, st.log[p.1]? = some p.2) : Inv { st with acked := st.acked ++ more } := by
  refine ⟨?_, h.bases, h.ckptLe, h.noChecked, h.deadEmpty, h.ownerCkpt, h.ownerAhead, h.ownerName,
    h.ownerFlight⟩
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact h.acked p hp
  · exact hm p hp

/-- The history grows by a segment of `recs` named at its end, put by live server `i` whose base
is that end. -/
theorem inv_append {st : State} (h : Inv st) (i : Nat) (recs : List Nat) (hr : recs ≠ [])
    (hi : (st.srv i).alive = true) (hbase : (st.srv i).base = st.log.length) :
    Inv { st with log := st.log ++ recs, segs := (st.log.length, recs.length) :: st.segs } := by
  obtain ⟨hA, hB, hC, hN, hD, hOC, hOA, hON, hOF⟩ := h
  have hlen : 0 < recs.length := List.length_pos_iff.mpr hr
  refine ⟨acked_grow hA recs, ?_, ?_, hN, hD, hOC, hOA, ?_, ?_⟩
  · intro j hj; have := hB j hj; simp; omega
  · simp; omega
  · intro o ho ha hf
    rcases hON o ho ha hf with he | ⟨len, hm, hl⟩
    · exact Or.inr ⟨recs.length, by simp [he], hlen⟩
    · exact Or.inr ⟨len, List.mem_cons_of_mem _ hm, hl⟩
  · intro o ho ha hf
    have h1 := (hOF o ho ha hf).2.1
    have h2 := hOA o ho ha i hi
    have h3 : 0 < (st.srv o).flight.length := List.length_pos_iff.mpr hf
    omega

theorem inv_put {st : State} (h : Inv st) (i : Nat) : Inv (step code st (.put i)) := by
  simp only [step, code_checkFirst, Bool.false_and, Bool.or_false, Bool.false_eq_true, ite_false]
  split
  · exact h
  · rename_i hguard
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff, not_or,
      Bool.not_eq_false, List.isEmpty_eq_false_iff] at hguard
    obtain ⟨⟨ha, hp⟩, hf⟩ := hguard
    simp only [ne_eq, Decidable.not_not] at hf
    simp only [putAt, code_blind, Bool.false_eq_true, ite_false]
    by_cases htaken : ((st.segs.any fun x => x.fst == (st.srv i).base) ||
        st.strays.contains (st.srv i).base) = true
    · simp only [htaken, ↓reduceIte]; exact inv_fence h i
    · simp only [htaken, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.contains_iff_mem,
        not_or, not_exists, not_and] at htaken
      by_cases hend : (st.srv i).base = st.log.length
      · simp only [hend, ↓reduceIte]
        have hs := inv_append h i (st.srv i).pending hp ha hend
        apply inv_setSrv hs
        · intro _; simp
        · exact h.noChecked i
        · simp [ha]
        · intro ho _; have := h.ownerCkpt i ho ha; simp only; omega
        · intro ho _ j _ hj; have := h.ownerAhead i ho ha j hj; simp only; omega
        · intro o ho _ hoa _; have := h.ownerAhead o ho hoa i ha; simp only; omega
        · intro _ _ hf'; exact absurd hf' hp
        · intro _ _ _
          refine ⟨?_, ?_, ?_⟩
          · simp
          · simp
          · simp
      · simp only [hend, ↓reduceIte]
        apply inv_setSrv (inv_strays h _)
        · intro _; exact h.bases i ha
        · exact h.noChecked i
        · simp [ha]
        · exact h.ownerCkpt i
        · intro ho _ j _ hj; exact h.ownerAhead i ho ha j hj
        · intro o ho _ hoa _; exact h.ownerAhead o ho hoa i ha
        · intro _ _ hf'; exact absurd hf' hp
        · intro ho _ _
          rcases h.ownerName i ho ha hf with he | ⟨len, hm, _⟩
          · exact absurd he hend
          · exact absurd rfl (htaken.1 _ hm)

theorem inv_check {st : State} (h : Inv st) (i : Nat) : Inv (step code st (.check i)) := by
  simp only [step, code_checkFirst, Bool.false_eq_true, ite_false]
  split
  · exact h
  · rename_i ha
    simp only [Bool.not_eq_true', Bool.not_eq_false] at ha
    split
    · exact h
    · rename_i hf
      simp only [List.isEmpty_iff] at hf
      split
      · rename_i ho
        have hof := h.ownerFlight i ho ha hf
        simp only [finish, code_storeAck, ite_true]
        have hs : Inv (setSrv st i (st.srv i).done) := by
          apply inv_setSrv h
          · intro _; simp only [Srv.done]; omega
          · rfl
          · simp [Srv.done, ha]
          · intro _ _; have := h.ownerCkpt i ho ha; simp only [Srv.done]; omega
          · intro _ _ j _ hj; have := h.ownerAhead i ho ha j hj; simp only [Srv.done]; omega
          · intro o ho' hoi; rw [ho] at ho'; cases ho'; exact absurd rfl hoi
          · intro _ _ _; exact Or.inl (by simp only [Srv.done]; omega)
          · intro _ _ hf'; exact absurd rfl hf'
        exact inv_acked hs _ (indexed_in_log st.log _ _ (h.bases i ha) hof.1)
      · exact inv_fence h i

theorem inv_checkpoint {st : State} (h : Inv st) (i : Nat) :
    Inv (step code st (.checkpoint i)) := by
  simp only [step]
  split
  · rename_i ha
    obtain ⟨hA, hB, hC, hN, hD, hOC, hOA, hON, hOF⟩ := h
    refine ⟨hA, hB, ?_, hN, hD, ?_, hOA, hON, hOF⟩
    · have := hB i ha; simp only; omega
    · intro o ho hoa
      have := hOC o ho hoa
      have := hOA o ho hoa i ha
      simp only; omega
  · exact h

theorem inv_gc {st : State} (h : Inv st) : Inv (step code st .gc) := by
  simp only [step]
  obtain ⟨hA, hB, hC, hN, hD, hOC, hOA, hON, hOF⟩ := h
  refine ⟨hA, hB, hC, hN, hD, hOC, hOA, ?_, ?_⟩
  · intro o ho ha hf
    rcases hON o ho ha hf with he | ⟨len, hm, hl⟩
    · exact Or.inl he
    · refine Or.inr ⟨len, ?_, hl⟩
      have := hOC o ho ha
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨hm, by omega⟩
  · intro o ho ha hf
    obtain ⟨h1, h2, h3⟩ := hOF o ho ha hf
    have := hOC o ho ha
    have : 0 < (st.srv o).flight.length := List.length_pos_iff.mpr hf
    refine ⟨h1, h2, ?_⟩
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨h3, by omega⟩

theorem inv_step {st : State} (h : Inv st) : ∀ input, Inv (step code st input)
  | .open i => inv_open h i
  | .commit i r => inv_commit h i r
  | .put i => inv_put h i
  | .check i => inv_check h i
  | .checkpoint i => inv_checkpoint h i
  | .gc => inv_gc h
  | .lose i => inv_fence h i

theorem inv_run (inputs : List Input) : ∀ st, Inv st → Inv (run code st inputs) := by
  induction inputs with
  | nil => intro st h; exact h
  | cons input rest ih => intro st h; exact ih _ (inv_step h input)

/-- With `Ack::Store`, whatever servers open the disk, commit, put, read the owner, checkpoint,
collect garbage or lose their data dir, every acknowledged record is in the history a server
recovers from the store alone, at its seq. -/
theorem acked_in_store (inputs : List Input) : AckedInLog (run code init inputs) :=
  (inv_run inputs init inv_init).acked

/-- So two servers never both acknowledge a commit at one seq. -/
theorem one_ack_per_seq (inputs : List Input) (k a b : Nat)
    (ha : (k, a) ∈ (run code init inputs).acked) (hb : (k, b) ∈ (run code init inputs).acked) :
    a = b := by
  have h1 := acked_in_store inputs _ ha
  have h2 := acked_in_store inputs _ hb
  simp only at h1 h2
  rw [h1] at h2
  exact Option.some.inj h2

/-- A server that opens the disk after any run, with nothing of its own, starts past every
acknowledged record, each as acknowledged. -/
theorem fresh_server_has_every_ack (inputs : List Input) (j : Nat) :
    ∀ p ∈ (run code init inputs).acked,
      p.1 < ((step code (run code init inputs) (.open j)).srv j).base ∧
        (step code (run code init inputs) (.open j)).log[p.1]? = some p.2 := by
  intro p hp
  have h := acked_in_store inputs p hp
  refine ⟨?_, ?_⟩
  · simp only [step, srv_setSrv, ite_true]
    exact (List.getElem?_eq_some_iff.mp h).1
  · simpa [step] using h

/-- Non-vacuity: a server puts and reads the owner, and its commit is acknowledged. -/
theorem store_ack_acknowledges :
    (run code init [.open 0, .commit 0 7, .put 0, .check 0]).acked = [(0, 7)] := by
  decide

end FileSystem.StoreAck
