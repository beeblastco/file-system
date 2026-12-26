/-!
The fence of a disk (`Server::stand` in `src/server/mod.rs`, `delete_disk`, `undelete_disk` and `purge`
in `src/server/admin.rs`, `revoked` in `src/server/conn.rs`), with the workspace row of Broods that
drives it. Time is in milliseconds.

The row raises its fence with every delete, restore and purge and sends the new number along. A request
once sent may reach the server at any later time, any number of times or never, so `sent` only grows. The
server may stop after the first of the two things a request does; the caller then knows of no answer and
sends the request again. A restore is over when the row heard the server's answer to its own request.

The row and the disk are for one workspace. Its id is never used again: a create that arrives after a
purge is not modelled (README, "What is not covered").
-/

namespace FileSystem.Fence

inductive Status where
  | live
  | trash
  | restoring
  | purging
  deriving DecidableEq, Repr

inductive Act where
  | delete
  | purge
  /-- Brings the disk back and ends the tokens issued at or before `before`. -/
  | undelete (before : Nat)
  deriving DecidableEq, Repr

structure Request where
  fence : Nat
  act : Act
  deriving DecidableEq, Repr

structure Disk where
  /-- What confirmed uploads put there. -/
  files : List Nat := []
  trashed : Bool := false
  /-- A purge began, some of the files are gone: from here on it only ends. -/
  purging : Bool := false
  /-- The highest fence the server accepted. -/
  fence : Nat := 0
  /-- Tokens issued before it are refused. -/
  cut : Nat := 0
  deriving DecidableEq, Repr

structure State where
  now : Nat := 0
  row : Status := .live
  /-- The row's fence. -/
  raised : Nat := 0
  /-- When the row was last deleted. -/
  deletedAt : Option Nat := none
  sent : List Request := []
  /-- The fences of the undeletes that the server answered ok. -/
  answered : List Nat := []
  /-- None once it is purged. -/
  disk : Option Disk := some {}
  /-- The issue times of the workspace's tokens. -/
  tokens : List Nat := []
  /-- Uploads that were confirmed. -/
  confirmed : List Nat := []
  /-- Requests that passed a check that is not yet acted on, for the variant `checkThenAct`. -/
  passed : List Request := []
  deriving DecidableEq, Repr

/-- The rule left out, for the controls. -/
structure Broken where
  /-- The server takes a request whatever its fence. -/
  noFence : Bool := false
  /-- The server checks the fence and changes the disk in two steps. -/
  checkThenAct : Bool := false
  /-- The row is live again before the server answered. -/
  liveEarly : Bool := false
  /-- Issue times and cuts are compared in whole seconds. -/
  seconds : Bool := false
  /-- The server does not remember that a purge began. -/
  noMark : Bool := false
  deriving Repr

inductive Input where
  | tick (ms : Nat)
  | delete
  | restore
  /-- The restore gave up: the row is in the trash again, its request may still be on its way. -/
  | giveUp
  | publish
  | purge
  /-- A request that was sent reaches the server, which does all of it and answers. -/
  | deliver (r : Request)
  /-- The same, but the server stops after the first thing it does. -/
  | deliverHalf (r : Request)
  /-- For `checkThenAct`. -/
  | check (r : Request)
  | act (r : Request)
  /-- The server purges what is in the trash for too long. -/
  | expire
  /-- The same, but it stops after it removed some of the files. -/
  | expireHalf
  | mint
  /-- An upload with the token issued at `issued`. -/
  | upload (file issued : Nat)
  deriving Repr

/-- Whether a token issued at `issued` is refused. -/
def refuses (b : Broken) (d : Disk) (issued : Nat) : Bool :=
  if b.seconds then issued / 1000 < d.cut / 1000 else issued < d.cut

/-- Whether a mount or an upload with a token issued at `issued` gets in. -/
def opens (b : Broken) (s : State) (issued : Nat) : Bool :=
  match s.disk with
  | some d => !d.trashed && !refuses b d issued
  | none => false

def passes (b : Broken) (d : Disk) (r : Request) : Bool :=
  (b.noFence || decide (d.fence ≤ r.fence)) && (b.noMark || !d.purging || decide (r.act = .purge))

/-- The first thing a request does. A delete ends the tokens issued so far, unless the disk is in the
trash already, an undelete those issued up to `before`. A purge says that it began, then removes. -/
def first (now : Nat) (d : Disk) (r : Request) : Disk :=
  match r.act with
  | .delete => if d.trashed then d else { d with cut := max d.cut (now + 1) }
  | .purge => { d with trashed := true, purging := true, fence := r.fence, files := [] }
  | .undelete before => { d with cut := max d.cut (before + 1) }

/-- All of it: the trash and the fence are one record, written in one step. -/
def whole (now : Nat) (d : Disk) (r : Request) : Option Disk :=
  match r.act with
  | .delete => some { first now d r with trashed := true, fence := r.fence }
  | .purge => none
  | .undelete _ => some { first now d r with trashed := false, fence := r.fence }

def isUndelete (r : Request) : Bool :=
  match r.act with
  | .undelete _ => true
  | _ => false

def raise (s : State) (row : Status) (act : Act) : State :=
  { s with row := row, raised := s.raised + 1,
           sent := { fence := s.raised + 1, act := act } :: s.sent }

def finish (s : State) (d : Disk) (r : Request) : State :=
  { s with disk := whole s.now d r,
           answered := if isUndelete r then r.fence :: s.answered else s.answered }

def step (b : Broken) (s : State) : Input → State
  | .tick ms => { s with now := s.now + ms }
  | .delete =>
    if s.row = .live then { raise s .trash .delete with deletedAt := some s.now } else s
  | .restore =>
    if s.row = .trash then
      match s.deletedAt with
      | some at_ =>
        let row := if b.liveEarly then Status.live else .restoring
        raise s row (.undelete at_)
      | none => s
    else s
  | .giveUp => if s.row = .restoring then { s with row := .trash } else s
  | .publish => if s.row = .restoring ∧ s.raised ∈ s.answered then { s with row := .live } else s
  | .purge => if s.row = .purging then s else raise s .purging .purge
  | .deliver r =>
    match s.disk with
    | some d => if r ∈ s.sent ∧ passes b d r then finish s d r else s
    | none => s
  | .deliverHalf r =>
    match s.disk with
    | some d => if r ∈ s.sent ∧ passes b d r then { s with disk := some (first s.now d r) } else s
    | none => s
  | .check r =>
    match s.disk with
    | some d =>
      if b.checkThenAct ∧ r ∈ s.sent ∧ passes b d r then { s with passed := r :: s.passed } else s
    | none => s
  | .act r =>
    match s.disk with
    | some d => if b.checkThenAct ∧ r ∈ s.passed then finish s d r else s
    | none => s
  | .expire =>
    match s.disk with
    | some d => if d.trashed then { s with disk := none } else s
    | none => s
  | .expireHalf =>
    match s.disk with
    | some d =>
      if d.trashed then { s with disk := some { d with purging := true, files := [] } } else s
    | none => s
  | .mint => if s.row = .live then { s with tokens := s.now :: s.tokens } else s
  | .upload file issued =>
    if issued ∈ s.tokens ∧ opens b s issued then
      match s.disk with
      | some d => { s with disk := some { d with files := file :: d.files },
                           confirmed := file :: s.confirmed }
      | none => s
    else s

def run (b : Broken) (s : State) (inputs : List Input) : State := inputs.foldl (step b) s

/-- The rules as they are. -/
abbrev Real : Broken := {}

/-- The server did the row's latest restore, and nothing older can touch it. -/
def Back (s : State) (d : Disk) : Prop :=
  d.trashed = false ∧ d.purging = false ∧ d.fence = s.raised ∧ ∀ at_, s.deletedAt = some at_ → at_ < d.cut

/-- What every state keeps. -/
structure Inv (s : State) : Prop where
  below : ∀ r ∈ s.sent, r.fence ≤ s.raised
  /-- After a restore was asked for, only that restore has the row's fence. -/
  older : s.row = .live ∨ s.row = .restoring →
    ∀ r ∈ s.sent, isUndelete r = false → r.fence < s.raised
  /-- Its restore says when the row was deleted. -/
  says : s.row = .live ∨ s.row = .restoring →
    ∀ r ∈ s.sent, ∀ before, r.act = .undelete before → r.fence = s.raised →
      s.deletedAt = some before
  fence : ∀ d, s.disk = some d → d.fence ≤ s.raised
  files : ∀ d, s.disk = some d → d.purging = false → ∀ f ∈ s.confirmed, f ∈ d.files
  live : s.row = .live → ∃ d, s.disk = some d ∧ Back s d
  heard : s.row = .restoring → s.raised ∈ s.answered → ∃ d, s.disk = some d ∧ Back s d
  answers : ∀ f ∈ s.answered, f ≤ s.raised
  none_ : s.passed = []

theorem whole_files {now : Nat} {d d' : Disk} {r : Request} (h : whole now d r = some d') :
    d'.files = d.files ∧ d'.fence = r.fence ∧ d'.purging = d.purging := by
  unfold whole first at h
  split at h <;> simp at h <;> subst h <;> (try split) <;> simp

theorem first_files {now : Nat} {d : Disk} {r : Request} (h : (first now d r).purging = false) :
    (first now d r).files = d.files ∧ d.purging = false := by
  revert h
  unfold first
  split <;> (try split) <;> simp

/-- On a disk the row's latest restore gave back, only that restore gets past the fence. -/
theorem only_the_restore {s : State} {d : Disk} {r : Request} (inv : Inv s)
    (row : s.row = .live ∨ s.row = .restoring) (back : Back s d) (sent : r ∈ s.sent)
    (pass : passes Real d r = true) :
    ∃ before, r.act = .undelete before ∧ s.deletedAt = some before ∧ r.fence = s.raised := by
  have high : d.fence ≤ r.fence := by
    simp only [passes, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at pass; exact pass.1
  have same : r.fence = s.raised := by
    have := inv.below r sent
    have := back.2.2.1
    omega
  cases hact : r.act with
  | delete => have := inv.older row r sent (by simp [isUndelete, hact]); omega
  | purge => have := inv.older row r sent (by simp [isUndelete, hact]); omega
  | undelete before => exact ⟨before, rfl, inv.says row r sent before hact same, same⟩

theorem back_after {s : State} {d : Disk} {r : Request} {before : Nat}
    (act : r.act = .undelete before) (at_ : s.deletedAt = some before) (same : r.fence = s.raised)
    (pass : passes Real d r = true) :
    ∃ d', whole s.now d r = some d' ∧ Back s d' := by
  refine ⟨_, by simp only [whole, first, act]; rfl, rfl, ?_, same, ?_⟩
  · simp [passes, act] at pass; exact pass.2
  · intro t ht
    rw [at_] at ht
    cases ht
    simp only
    omega

theorem step_inv (s : State) (i : Input) (inv : Inv s) : Inv (step Real s i) := by
  cases i with
  | tick ms => exact ⟨inv.below, inv.older, inv.says, inv.fence, inv.files, inv.live, inv.heard,
      inv.answers, inv.none_⟩
  | mint =>
    simp only [step]
    split
    · exact ⟨inv.below, inv.older, inv.says, inv.fence, inv.files, inv.live, inv.heard,
        inv.answers, inv.none_⟩
    · exact inv
  | delete =>
    simp only [step]
    split
    · refine ⟨?_, by simp [raise], by simp [raise], ?_, inv.files, by simp [raise], by simp [raise],
        ?_, inv.none_⟩
      · intro r hr
        simp only [raise, List.mem_cons] at hr ⊢
        rcases hr with rfl | hr
        · exact Nat.le_refl _
        · have := inv.below r hr; omega
      · intro d hd; have := inv.fence d hd; simp only [raise]; omega
      · intro f hf; have := inv.answers f hf; simp only [raise]; omega
    · exact inv
  | purge =>
    simp only [step]
    split
    · exact inv
    · refine ⟨?_, by simp [raise], by simp [raise], ?_, inv.files, by simp [raise], by simp [raise],
        ?_, inv.none_⟩
      · intro r hr
        simp only [raise, List.mem_cons] at hr ⊢
        rcases hr with rfl | hr
        · exact Nat.le_refl _
        · have := inv.below r hr; omega
      · intro d hd; have := inv.fence d hd; simp only [raise]; omega
      · intro f hf; have := inv.answers f hf; simp only [raise]; omega
  | restore =>
    simp only [step]
    split
    · split
      · rename_i at_ hat
        refine ⟨?_, ?_, ?_, ?_, inv.files, by simp [raise], ?_, ?_, inv.none_⟩
        · intro r hr
          simp only [raise, List.mem_cons] at hr ⊢
          rcases hr with rfl | hr
          · exact Nat.le_refl _
          · have := inv.below r hr; omega
        · intro _ r hr undo
          simp only [raise, List.mem_cons] at hr ⊢
          rcases hr with rfl | hr
          · simp [isUndelete] at undo
          · have := inv.below r hr; omega
        · intro _ r hr before act same
          simp only [raise, List.mem_cons] at hr same ⊢
          rcases hr with rfl | hr
          · simp only [Act.undelete.injEq] at act; rw [← act]; exact hat
          · have := inv.below r hr; omega
        · intro d hd; have := inv.fence d hd; simp only [raise]; omega
        · intro _ heard
          have := inv.answers _ heard
          simp only [raise] at this
          omega
        · intro f hf; have := inv.answers f hf; simp only [raise]; omega
      · exact inv
    · exact inv
  | giveUp =>
    simp only [step]
    split
    · exact ⟨inv.below, by simp, by simp, inv.fence, inv.files, by simp, by simp, inv.answers,
        inv.none_⟩
    · exact inv
  | publish =>
    simp only [step]
    split
    · rename_i h
      exact ⟨inv.below, fun _ => inv.older (.inr h.1), fun _ => inv.says (.inr h.1), inv.fence,
        inv.files, fun _ => inv.heard h.1 h.2, by simp, inv.answers, inv.none_⟩
    · exact inv
  | check r =>
    simp only [step]
    split <;> (try split) <;> first | exact inv | (rename_i h; simp at h)
  | act r =>
    simp only [step]
    split <;> (try split) <;> first | exact inv | (rename_i h; simp at h)
  | expire =>
    simp only [step]
    split
    · rename_i d hd
      split
      · rename_i old
        refine ⟨inv.below, inv.older, inv.says, by simp, by simp, ?_, ?_, inv.answers, inv.none_⟩
        · intro row
          obtain ⟨d', hd', back⟩ := inv.live row
          rw [hd] at hd'; cases hd'; simp [back.1] at old
        · intro row heard
          obtain ⟨d', hd', back⟩ := inv.heard row heard
          rw [hd] at hd'; cases hd'; simp [back.1] at old
      · exact inv
    · exact inv
  | expireHalf =>
    simp only [step]
    split
    · rename_i d hd
      split
      · rename_i old
        refine ⟨inv.below, inv.older, inv.says, ?_, ?_, ?_, ?_, inv.answers, inv.none_⟩
        · intro d' hd'; cases hd'; exact inv.fence d hd
        · intro d' hd' begun; cases hd'; simp at begun
        · intro row
          obtain ⟨d', hd', back⟩ := inv.live row
          rw [hd] at hd'; cases hd'; simp [back.1] at old
        · intro row heard
          obtain ⟨d', hd', back⟩ := inv.heard row heard
          rw [hd] at hd'; cases hd'; simp [back.1] at old
      · exact inv
    · exact inv
  | upload file issued =>
    simp only [step]
    split
    · split
      · rename_i d hd
        have again : ∀ d', s.disk = some d' → Back s d' →
            ∃ d'', some { d with files := file :: d.files } = some d'' ∧ Back s d'' := by
          intro d' hd' back
          rw [hd] at hd'; cases hd'
          exact ⟨_, rfl, back⟩
        refine ⟨inv.below, inv.older, inv.says, ?_, ?_, ?_, ?_, inv.answers, inv.none_⟩
        · intro d' hd'; cases hd'; exact inv.fence d hd
        · intro d' hd' whole f hf
          cases hd'
          simp only [List.mem_cons] at hf ⊢
          rcases hf with rfl | hf
          · exact .inl rfl
          · exact .inr (inv.files d hd whole f hf)
        · intro row; obtain ⟨d', hd', back⟩ := inv.live row; exact again d' hd' back
        · intro row heard; obtain ⟨d', hd', back⟩ := inv.heard row heard; exact again d' hd' back
      · exact inv
    · exact inv
  | deliverHalf r =>
    simp only [step]
    split
    · rename_i d hd
      split
      · rename_i h
        obtain ⟨sent, pass⟩ := h
        have again : ∀ d', s.row = .live ∨ s.row = .restoring → s.disk = some d' → Back s d' →
            ∃ d'', some (first s.now d r) = some d'' ∧ Back s d'' := by
          intro d' row hd' back
          rw [hd] at hd'; cases hd'
          obtain ⟨before, act, at_, _⟩ := only_the_restore inv row back sent pass
          refine ⟨_, rfl, by simp only [first, act]; exact back.1, by
            simp only [first, act]; exact back.2.1, by simp only [first, act]; exact back.2.2.1, ?_⟩
          intro t ht
          have := back.2.2.2 t ht
          simp only [first, act]
          omega
        refine ⟨inv.below, inv.older, inv.says, ?_, ?_, ?_, ?_, inv.answers, inv.none_⟩
        · intro d' hd'
          cases hd'
          have := inv.below r sent
          have := inv.fence d hd
          unfold first
          split <;> (try split) <;> simp only <;> omega
        · intro d' hd' begun f hf
          cases hd'
          obtain ⟨same, before⟩ := first_files begun
          rw [same]; exact inv.files d hd before f hf
        · intro row; obtain ⟨d', hd', back⟩ := inv.live row; exact again d' (.inl row) hd' back
        · intro row heard
          obtain ⟨d', hd', back⟩ := inv.heard row heard
          exact again d' (.inr row) hd' back
      · exact inv
    · exact inv
  | deliver r =>
    simp only [step]
    split
    · rename_i d hd
      split
      · rename_i h
        obtain ⟨sent, pass⟩ := h
        have low := inv.below r sent
        have again : ∀ d', s.row = .live ∨ s.row = .restoring → s.disk = some d' → Back s d' →
            ∃ d'', whole s.now d r = some d'' ∧ Back s d'' := by
          intro d' row hd' back
          rw [hd] at hd'; cases hd'
          obtain ⟨before, act, at_, same⟩ := only_the_restore inv row back sent pass
          exact back_after act at_ same pass
        refine ⟨inv.below, inv.older, inv.says, ?_, ?_, ?_, ?_, ?_, inv.none_⟩
        · intro d' hd'; have := (whole_files hd').2.1; simp only [finish]; omega
        · intro d' hd' begun f hf
          obtain ⟨same, _, mark⟩ := whole_files hd'
          rw [same]; exact inv.files d hd (mark ▸ begun) f hf
        · intro row; obtain ⟨d', hd', back⟩ := inv.live row; exact again d' (.inl row) hd' back
        · intro row heard
          by_cases old : s.raised ∈ s.answered
          · obtain ⟨d', hd', back⟩ := inv.heard row old
            exact again d' (.inr row) hd' back
          · simp only [finish] at heard
            split at heard
            · rename_i undo
              simp only [List.mem_cons, old, or_false] at heard
              cases hact : r.act with
              | delete => simp [isUndelete, hact] at undo
              | purge => simp [isUndelete, hact] at undo
              | undelete before =>
                exact back_after hact (inv.says (.inr row) r sent before hact heard.symm) heard.symm pass
            · exact absurd heard old
        · intro f hf
          simp only [finish] at hf ⊢
          split at hf
          · simp only [List.mem_cons] at hf
            rcases hf with rfl | hf
            · exact low
            · exact inv.answers f hf
          · exact inv.answers f hf
      · exact inv
    · exact inv

theorem run_inv (inputs : List Input) (s : State) (inv : Inv s) : Inv (run Real s inputs) := by
  induction inputs generalizing s with
  | nil => exact inv
  | cons i rest ih => exact ih _ (step_inv s i inv)

theorem start_inv : Inv {} := by
  refine ⟨by simp, by simp, by simp, ?_, ?_, ?_, by simp, by simp, rfl⟩
  · intro d hd; cases hd; exact Nat.le_refl _
  · intro d _ _ f hf; cases hf
  · intro _; exact ⟨_, rfl, rfl, rfl, rfl, by simp⟩

/-- Whatever was sent before, arrives late, twice or never, and wherever the server stopped: while the
workspace is live its disk is there, out of the trash, with every upload that was ever confirmed. So
only a delete that started after an upload takes it away. -/
theorem live_keeps_confirmed (inputs : List Input) :
    let s := run Real {} inputs
    s.row = .live → ∃ d, s.disk = some d ∧ d.trashed = false ∧ ∀ f ∈ s.confirmed, f ∈ d.files := by
  intro s row
  have inv := run_inv inputs {} start_inv
  obtain ⟨d, hd, back⟩ := inv.live row
  exact ⟨d, hd, back.1, inv.files d hd back.2.1⟩

/-- A token issued up to the latest delete of the workspace opens nothing while it is live. -/
theorem revoked_never_opens (inputs : List Input) (at_ issued : Nat) :
    let s := run Real {} inputs
    s.row = .live → s.deletedAt = some at_ → issued ≤ at_ → opens Real s issued = false := by
  intro s row deleted early
  obtain ⟨d, hd, back⟩ := (run_inv inputs {} start_inv).live row
  have late := back.2.2.2 at_ deleted
  have : issued < d.cut := by omega
  show opens Real (run Real {} inputs) issued = false
  simp [opens, hd, refuses, this]

/-- A workspace whose purge began never is live again. -/
theorem purging_is_final (inputs : List Input) (s : State) (h : s.row = .purging) :
    (run Real s inputs).row = .purging := by
  induction inputs generalizing s with
  | nil => exact h
  | cons i rest ih =>
    apply ih
    cases i <;> simp only [step, h] <;> (repeat' split) <;> simp_all [finish]

/-- A disk that was purged stays gone, with its files: nothing that arrives later opens it. -/
theorem gone_stays_gone (inputs : List Input) (s : State) (h : s.disk = none) (issued : Nat) :
    (run Real s inputs).disk = none ∧ opens Real (run Real s inputs) issued = false := by
  suffices (run Real s inputs).disk = none from ⟨this, by simp [opens, this]⟩
  induction inputs generalizing s with
  | nil => exact h
  | cons i rest ih =>
    apply ih
    cases i <;> simp only [step, h] <;> (repeat' split) <;> simp_all [raise]

/-- A request with a lower fence than the disk has changes nothing. -/
theorem lower_changes_nothing (s : State) (d : Disk) (r : Request) (hd : s.disk = some d)
    (low : r.fence < d.fence) : step Real s (.deliver r) = s ∧ step Real s (.deliverHalf r) = s := by
  have : ¬ passes Real d r = true := by simp [passes]; omega
  simp [step, hd, this]

/-- The disk a request leaves takes the same request again, now or later, and stays as it is. -/
theorem twice_is_once (d d' : Disk) (r : Request) (now later : Nat) (h : whole now d r = some d') :
    whole later d' r = some d' := by
  unfold whole first at h ⊢
  split at h
  · simp at h; subst h; simp
  · simp at h
  · simp at h; subst h; simp <;> omega

end FileSystem.Fence
