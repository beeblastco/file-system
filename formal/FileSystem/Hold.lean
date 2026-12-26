import FileSystem.Table

/-!
A conditional edit beside mounts that hold back what they wrote (`LeaseTable::hold`, `settled`
and `unhold` in `lease.rs`, `Shared::hold` and `finish_write` in `client/shared.rs`). A shared
mount answers a write at once and sends it later. So that the check of `Replace` or
`if_version` sees every write answered before it, the server first asks every other mount to
send what it holds and to answer no write to the file, and commits only once each has said so.

The model is one file, its version, and the lines written to it. `unsent` are the lines a mount
answered and has not sent. `flush` is a mount's answer to the server: it holds back its writes,
then sends. `over` is the end of the hold at the server, by commit, refusal or time; `resume` is
its end at a mount.

Assumed, not modelled: a mount resumes only after the server's hold ended. A told mount is told
so; else it waits `HOLD` from when it learnt of the hold, which is later than the server started
counting, on clocks that run at one speed. Not covered: writes that a kernel's writeback cache or
a shared mapping answered during the hold; the mount does not see those.
-/

namespace FileSystem.Hold

/-- A writable mount. `settled`: it answered the hold in force. -/
structure Mount where
  id : Nat
  unsent : List Nat := []
  paused : Bool := false
  settled : Bool := false
  deriving Repr, DecidableEq

structure State where
  file : List Nat := []
  version : Nat := 0
  mounts : List Mount := []
  holding : Bool := false
  /-- Every line whose write was answered. -/
  answered : List Nat := []
  /-- What mounts held that went away without sending it. Such a mount is told when it comes
  back (`edited_without`). -/
  away : List Nat := []
  deriving Repr, DecidableEq

inductive Input where
  | join (id : Nat)
  | leave (id : Nat)
  | write (id line : Nat)
  | send (id : Nat)
  | ask
  | flush (id : Nat)
  | over
  | resume (id : Nat)
  deriving Repr, DecidableEq

def State.unsentOf (s : State) (id : Nat) : List Nat :=
  (s.mounts.filter (·.id == id)).flatMap (·.unsent)

def State.on (s : State) (id : Nat) (f : Mount → Mount) : State :=
  { s with mounts := s.mounts.map fun m => if m.id == id then f m else m }

/-- The commits a mount sends: new lines give the file a new version. -/
def State.take (s : State) (lines : List Nat) : State :=
  if lines.isEmpty then s else { s with file := s.file ++ lines, version := s.version + 1 }

/-- `holdsBack` false is a mount that sends when asked and goes on answering writes. -/
def step (s : State) (i : Input) (holdsBack : Bool := true) : State :=
  match i with
  | .join id => { s with mounts := s.mounts ++ [{ id := id }] }
  | .leave id =>
    { s with away := s.away ++ s.unsentOf id, mounts := s.mounts.filter (·.id != id) }
  | .write id line =>
    if s.mounts.any (fun m => m.id == id && !m.paused) then
      { s with
        answered := s.answered ++ [line]
        mounts := s.mounts.map fun m =>
          if m.id == id && !m.paused then { m with unsent := m.unsent ++ [line] } else m }
    else s
  | .send id => (s.take (s.unsentOf id)).on id fun m => { m with unsent := [] }
  | .ask =>
    if s.holding then s
    else { s with holding := true, mounts := s.mounts.map fun m => { m with settled := false } }
  | .flush id =>
    if s.holding then
      (s.take (s.unsentOf id)).on id fun m =>
        { m with unsent := [], paused := holdsBack, settled := true }
    else s
  | .over =>
    { s with holding := false, mounts := s.mounts.map fun m => { m with settled := false } }
  | .resume id => if s.holding then s else s.on id fun m => { m with paused := false }

def run (s : State) (is : List Input) (holdsBack : Bool := true) : State :=
  is.foldl (fun s i => step s i holdsBack) s

/-- `LeaseTable::settled`: every mount but the editor's answered the hold in force. -/
def settled (s : State) (editor : Nat) : Bool :=
  s.mounts.all fun m => m.id == editor || (s.holding && m.settled)

/-- The check in the commit of an edit made on version `v`. -/
def goes (s : State) (editor v : Nat) : Bool := s.version == v && settled s editor

/-- A line is where nobody loses it: in the file, on a mount that will send it, or on one that
went away. -/
def Placed (s : State) (l : Nat) : Prop :=
  l ∈ s.file ∨ l ∈ s.away ∨ ∃ m ∈ s.mounts, l ∈ m.unsent

structure Inv (s : State) : Prop where
  placed : ∀ l ∈ s.answered, Placed s l
  quiet : ∀ m ∈ s.mounts, m.settled = true → m.unsent = [] ∧ m.paused = true
  idle : s.holding = false → ∀ m ∈ s.mounts, m.settled = false

theorem take_file (s : State) (ls : List Nat) : (s.take ls).file = s.file ++ ls := by
  unfold State.take; split <;> simp_all

theorem take_rest (s : State) (ls : List Nat) :
    (s.take ls).mounts = s.mounts ∧ (s.take ls).away = s.away ∧
      (s.take ls).answered = s.answered ∧ (s.take ls).holding = s.holding := by
  unfold State.take; split <;> simp

theorem mem_unsentOf {s : State} {m : Mount} {l : Nat} (hm : m ∈ s.mounts) (hl : l ∈ m.unsent) :
    l ∈ s.unsentOf m.id := by
  simp only [State.unsentOf, List.mem_flatMap, List.mem_filter, beq_iff_eq]
  exact ⟨m, ⟨hm, rfl⟩, hl⟩

/-- Sending the lines of `id` and emptying it loses none, whatever else `f` does to the mount. -/
theorem placed_sent {s : State} {l id : Nat} (f : Mount → Mount) (h : Placed s l) :
    Placed ((s.take (s.unsentOf id)).on id f) l := by
  have r := take_rest s (s.unsentOf id)
  rcases h with h | h | ⟨m, hm, hl⟩
  · left; simp [State.on, take_file, h]
  · right; left; simp [State.on, r.2.1, h]
  · by_cases e : m.id = id
    · left; subst e; simp [State.on, take_file, mem_unsentOf hm hl]
    · right; right
      refine ⟨m, ?_, hl⟩
      simp only [State.on, r.1, List.mem_map]
      exact ⟨m, hm, by simp [e]⟩

/-- A change of the mounts that keeps what each holds keeps every line placed. -/
theorem placed_map {s : State} {l : Nat} (f : Mount → Mount) (holding : Bool)
    (hf : ∀ m, (f m).unsent = m.unsent) (h : Placed s l) :
    Placed { s with mounts := s.mounts.map f, holding := holding } l := by
  rcases h with h | h | ⟨m, hm, hl⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨f m, List.mem_map_of_mem hm, by rw [hf]; exact hl⟩)

theorem inv_step {s : State} (h : Inv s) (i : Input) : Inv (step s i) := by
  cases i with
  | join id =>
    refine ⟨fun l hl => ?_, ?_, ?_⟩
    · rcases h.placed l hl with p | p | ⟨m, hm, p⟩
      · exact .inl p
      · exact .inr (.inl p)
      · exact .inr (.inr ⟨m, by simp [step, hm], p⟩)
    · intro m hm hs
      simp only [step, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact h.quiet m hm hs
      · simp at hs
    · intro hh m hm
      simp only [step, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact h.idle hh m hm
      · rfl
  | leave id =>
    refine ⟨fun l hl => ?_, ?_, ?_⟩
    · rcases h.placed l hl with p | p | ⟨m, hm, p⟩
      · exact .inl p
      · exact .inr (.inl (by simp [step, p]))
      · by_cases e : m.id = id
        · subst e; exact .inr (.inl (by simp [step, mem_unsentOf hm p]))
        · exact .inr (.inr ⟨m, by simp [step, hm, e], p⟩)
    · intro m hm hs
      simp only [step, List.mem_filter] at hm
      exact h.quiet m hm.1 hs
    · intro hh m hm
      simp only [step, List.mem_filter] at hm
      exact h.idle hh m hm.1
  | write id line =>
    simp only [step]
    split
    · rename_i any
      refine ⟨fun l hl => ?_, ?_, ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hl
        rcases hl with hl | rfl
        · rcases h.placed l hl with p | p | ⟨m, hm, p⟩
          · exact .inl p
          · exact .inr (.inl p)
          · refine .inr (.inr ⟨_, List.mem_map_of_mem hm, ?_⟩)
            split <;> simp [p]
        · obtain ⟨m, hm, hc⟩ := List.any_eq_true.mp any
          refine .inr (.inr ⟨_, List.mem_map_of_mem hm, ?_⟩)
          simp [hc]
      · intro m hm hs
        simp only [List.mem_map] at hm
        obtain ⟨m', hm', rfl⟩ := hm
        by_cases hc : (m'.id == id && !m'.paused) = true
        · simp only [hc, ite_true] at hs
          have q := h.quiet m' hm' hs
          simp [q.2] at hc
        · simp only [hc] at hs ⊢
          exact h.quiet m' hm' hs
      · intro hh m hm
        simp only [List.mem_map] at hm
        obtain ⟨m', hm', rfl⟩ := hm
        have q := h.idle hh m' hm'
        split <;> simp [q]
    · exact h
  | send id =>
    have r := take_rest s (s.unsentOf id)
    refine ⟨fun l hl => ?_, ?_, ?_⟩
    · exact placed_sent _ (h.placed l (by simpa [step, State.on, r.2.2.1] using hl))
    · intro m hm hs
      simp only [step, State.on, r.1, List.mem_map] at hm
      obtain ⟨m', hm', rfl⟩ := hm
      by_cases e : (m'.id == id) = true
      · simp only [e, ite_true] at hs ⊢; exact ⟨trivial, (h.quiet m' hm' hs).2⟩
      · simp only [e] at hs ⊢; exact h.quiet m' hm' hs
    · intro hh m hm
      simp only [step, State.on, r.2.2.2] at hh
      simp only [step, State.on, r.1, List.mem_map] at hm
      obtain ⟨m', hm', rfl⟩ := hm
      have q := h.idle hh m' hm'
      split <;> simp [q]
  | ask =>
    simp only [step]
    split
    · exact h
    · refine ⟨fun l hl => placed_map _ true (fun _ => rfl) (h.placed l hl), ?_, ?_⟩
      · intro m hm hs
        simp only [List.mem_map] at hm
        obtain ⟨m', _, rfl⟩ := hm
        simp at hs
      · intro hh; simp at hh
  | flush id =>
    simp only [step]
    split
    · rename_i hold
      have r := take_rest s (s.unsentOf id)
      refine ⟨fun l hl => ?_, ?_, ?_⟩
      · exact placed_sent _ (h.placed l (by simpa [State.on, r.2.2.1] using hl))
      · intro m hm hs
        simp only [State.on, r.1, List.mem_map] at hm
        obtain ⟨m', hm', rfl⟩ := hm
        by_cases e : (m'.id == id) = true
        · simp [e]
        · simp only [e] at hs ⊢; exact h.quiet m' hm' hs
      · intro hh; simp only [State.on, r.2.2.2] at hh; simp [hold] at hh
    · exact h
  | over =>
    refine ⟨fun l hl => placed_map _ false (fun _ => rfl) (h.placed l hl), ?_, ?_⟩
    · intro m hm hs
      simp only [step, List.mem_map] at hm
      obtain ⟨m', _, rfl⟩ := hm
      simp at hs
    · intro _ m hm
      simp only [step, List.mem_map] at hm
      obtain ⟨m', _, rfl⟩ := hm
      rfl
  | resume id =>
    simp only [step]
    split
    · exact h
    · rename_i hold
      have hold : s.holding = false := by simpa using hold
      refine ⟨fun l hl => ?_, ?_, ?_⟩
      · exact placed_map (s := s) _ s.holding (fun m => by split <;> rfl) (h.placed l hl)
      · intro m hm hs
        simp only [State.on, List.mem_map] at hm
        obtain ⟨m', hm', rfl⟩ := hm
        have q := h.idle hold m' hm'
        by_cases e : (m'.id == id) = true <;> simp [e, q] at hs
      · intro _ m hm
        simp only [State.on, List.mem_map] at hm
        obtain ⟨m', hm', rfl⟩ := hm
        have q := h.idle hold m' hm'
        split <;> simp [q]

theorem inv_run {s : State} (h : Inv s) (is : List Input) : Inv (run s is) := by
  induction is generalizing s with
  | nil => exact h
  | cons i rest ih => exact ih (inv_step h i)

theorem inv_empty : Inv {} := ⟨by simp, by simp, by simp⟩

/-- Versions only grow, and one version is one content. -/
theorem same_version_same_file (s : State) (is : List Input) :
    s.version ≤ (run s is).version ∧ ((run s is).version = s.version → (run s is).file = s.file) := by
  induction is generalizing s with
  | nil => exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | cons i rest ih =>
    have took : ∀ ls : List Nat, s.version ≤ (s.take ls).version ∧
        ((s.take ls).version = s.version → (s.take ls).file = s.file) := by
      intro ls; unfold State.take; split
      · exact ⟨Nat.le_refl _, fun _ => rfl⟩
      · exact ⟨Nat.le_succ _, fun e => absurd e (Nat.succ_ne_self _)⟩
    have one : s.version ≤ (step s i).version ∧
        ((step s i).version = s.version → (step s i).file = s.file) := by
      cases i <;> simp only [step] <;> (try split) <;>
        first
        | exact ⟨Nat.le_refl _, fun _ => rfl⟩
        | exact ⟨Nat.le_refl _, fun _ => trivial⟩
        | exact took _
    have more := ih (step s i)
    refine ⟨Nat.le_trans one.1 more.1, fun e => ?_⟩
    have mid : (step s i).version = s.version :=
      Nat.le_antisymm (Nat.le_trans more.1 (Nat.le_of_eq e)) one.1
    exact (more.2 (e.trans mid.symm)).trans (one.2 mid)

/-- An edit that goes ahead is made on a file that has every line whose write was answered,
whatever the mounts wrote, sent, joined and left between the read and the commit: but for lines
on a mount that went away, which is told, and on the editor's own mount, which sends first. -/
theorem edit_sees_every_answered_line (before after : List Input) (editor : Nat) :
    let read := run {} before
    let now := run read after
    goes now editor read.version = true →
      ∀ l ∈ now.answered, l ∈ read.file ∨ l ∈ now.away ∨
        ∃ m ∈ now.mounts, m.id = editor ∧ l ∈ m.unsent := by
  intro read now h l hl
  simp only [goes, settled, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at h
  have inv : Inv now := inv_run (inv_run inv_empty before) after
  rcases inv.placed l hl with p | p | ⟨m, hm, p⟩
  · exact .inl ((same_version_same_file read after).2 h.1 ▸ p)
  · exact .inr (.inl p)
  · rcases h.2 m hm with e | ⟨_, q⟩
    · exact .inr (.inr ⟨m, hm, e, p⟩)
    · simp [(inv.quiet m hm q).1] at p

/-- And an edit is not held up for ever by mounts that answer: once each has, it goes ahead when
nobody wrote. -/
theorem answered_hold_settles (s : State) (editor : Nat)
    (h : ∀ m ∈ s.mounts, m.settled = true) (hold : s.holding = true) :
    goes s editor s.version = true := by
  simp only [goes, settled, beq_self_eq_true, Bool.true_and, List.all_eq_true]
  intro m hm
  simp [h m hm, hold]

end FileSystem.Hold
