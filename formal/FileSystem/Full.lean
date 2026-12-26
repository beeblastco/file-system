/-!
What a mount does with changes the disk has no room for (`Shared::sort_out` and `note_refusals` in
`src/client/shared.rs`, `take` in `src/server/each.rs`). The mount sends what it answered in order,
each change with the inodes its names led to when the program made it. The server takes each alone:
only where its names still lead there, only what fits, and no more of a file that misses bytes, nor
that file in the place of another, until it was emptied. A change that takes a name away from a file
says which file has to hold afterwards what that one held, its heir (`proto::Was`): itself under
another name, or the one made where it stood before. It is taken only when the heir is there and
whole. What is not taken is named.

A commit is one change here. A larger one goes the same way, change by change.

Not modelled: how much each name change frees (`free` is every delete and cut), that a cut to nothing
and what is written right behind it go in together or not at all, directories, and changes of other
mounts, which look like a name that leads elsewhere.
-/

namespace FileSystem.Full

/-- Names lead to inodes, 0 for none. -/
inductive Op where
  /-- Bytes that make file `file` larger. -/
  | data (file bytes : Nat)
  /-- A delete or a cut. -/
  | free (bytes : Nat)
  /-- Cuts `file` to nothing: what is written to it then is whole. -/
  | empty (file : Nat)
  /-- Makes `file` at a free name. -/
  | create (name file : Nat)
  | link (name file : Nat)
  /-- `heir` is the file that has to hold what `was` held, 0 for none. -/
  | unlink (name was heir : Nat)
  /-- Moves `file` from `name` to `to`, which led to `over`, whose heir is `heir`. -/
  | rename (name file to over heir : Nat)
  | exchange (name file to other : Nat)
  deriving Repr, DecidableEq

structure State where
  used : Nat
  queue : List Op
  /-- Where each name leads, and which files the server has. -/
  names : List (Nat × Nat) := []
  files : List Nat := []
  saved : List Op := []
  /-- The files told as not saved. -/
  named : List Nat := []
  /-- The files that miss bytes. -/
  short : List Nat := []
  /-- A whole file was replaced by one that misses data. -/
  harmed : Bool := false
  deriving Repr, DecidableEq

/-- Whom a refused op is told for. A cut is never refused. -/
def Op.file : Op → Option Nat
  | .data file _ | .empty file | .create _ file | .link _ file | .unlink _ file _
  | .rename _ file _ _ _ | .exchange _ file _ _ => some file
  | .free _ => none

/-- The inodes an op was made on: the ones whose names it changes. -/
def Op.on : Op → List Nat
  | .unlink _ was _ => [was]
  | .rename _ file _ over _ => [file, over]
  | .exchange _ file _ other => [file, other]
  | _ => []

def leads (names : List (Nat × Nat)) (name : Nat) : Nat := (names.lookup name).getD 0

def drop (names : List (Nat × Nat)) (name : Nat) : List (Nat × Nat) :=
  names.filter (fun entry => entry.1 != name)

def point (names : List (Nat × Nat)) (name file : Nat) : List (Nat × Nat) :=
  (name, file) :: drop names name

/-- True when the heir of `was` holds what it has to once the names are `names`. -/
def holds (names : List (Nat × Nat)) (short : List Nat) (was heir : Nat) : Bool :=
  heir == 0 ||
    (names.any (fun entry => leads names entry.1 == heir) && (heir == was || !short.contains heir))

/-- True when `op` still means what it meant, and fits. -/
def takes (limit : Nat) (s : State) : Op → Bool
  | .data file bytes =>
    s.files.contains file && !s.short.contains file && (s.used + bytes ≤ limit || bytes == 0)
  | .free _ => true
  | .empty file => s.files.contains file
  | .create name _ => leads s.names name == 0
  | .link name file => leads s.names name == 0 && s.files.contains file
  | .unlink name was heir =>
    leads s.names name == was && holds (drop s.names name) s.short was heir
  | .rename name file to over heir =>
    leads s.names name == file && leads s.names to == over &&
      !(s.short.contains file && over != 0 && over != file) &&
      holds (point (drop s.names name) to file) s.short over heir
  | .exchange name file to other =>
    leads s.names name == file && leads s.names to == other &&
      !(s.short.contains file || s.short.contains other)

/-- What the server does with an op it takes. -/
def apply (s : State) : Op → State
  | .data _ bytes => { s with used := s.used + bytes }
  | .free bytes => { s with used := s.used - bytes }
  | .empty file => { s with short := s.short.filter (· != file) }
  | .create name file => { s with names := point s.names name file, files := file :: s.files }
  | .link name file => { s with names := point s.names name file }
  | .unlink name _ _ => { s with names := drop s.names name }
  | .rename name file to over _ =>
    { s with
      names := point (drop s.names name) to file
      harmed := s.harmed || (s.short.contains file && over != 0 && over != file) }
  | .exchange name file to other =>
    { s with
      names := point (point s.names name other) to file
      harmed := s.harmed || s.short.contains file || s.short.contains other }

/-- What is left of an op that is not taken: its file is named, and misses its bytes. -/
def refuse (s : State) (op : Op) : State :=
  { s with
    named := op.file.toList ++ s.named
    short := match op with
      | .data file _ => file :: s.short
      | _ => s.short }

def step (limit : Nat) (s : State) : State :=
  match s.queue with
  | [] => s
  | op :: rest =>
    if takes limit s op then { apply s op with queue := rest, saved := op :: s.saved }
    else { refuse s op with queue := rest }

def run (limit : Nat) : Nat → State → State
  | 0, s => s
  | n + 1, s => run limit n (step limit s)

theorem apply_told (s : State) (op : Op) : (apply s op).named = s.named := by
  cases op <;> rfl

theorem step_shorter (limit : Nat) (s : State) :
    (step limit s).queue.length ≤ s.queue.length - 1 := by
  unfold step
  split
  · simp_all
  · split <;> simp_all

/-- Nothing holds the queue up: every item is sent or dropped. -/
theorem run_ends (limit : Nat) (n : Nat) (s : State) (h : s.queue.length ≤ n) :
    (run limit n s).queue = [] := by
  induction n generalizing s with
  | zero => exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
  | succ n ih =>
    apply ih
    have := step_shorter limit s
    omega

/-- Where an op of the queue may be: still there, on the server, or told as lost. -/
def Known (s : State) (op : Op) : Prop :=
  op ∈ s.queue ∨ op ∈ s.saved ∨ ∃ file, op.file = some file ∧ file ∈ s.named

theorem step_known (limit : Nat) (s : State) (op : Op) (h : Known s op) :
    Known (step limit s) op := by
  unfold step
  split
  · exact h
  · rename_i head rest q
    split
    · rcases h with h | h | ⟨file, of, h⟩
      · rw [q] at h
        rcases List.mem_cons.mp h with h | h
        · exact .inr (.inl (by simp [h]))
        · exact .inl h
      · exact .inr (.inl (List.mem_cons_of_mem _ h))
      · exact .inr (.inr ⟨file, of, by simpa [apply_told] using h⟩)
    · rename_i no
      rcases h with h | h | ⟨file, of, h⟩
      · rw [q] at h
        rcases List.mem_cons.mp h with h | h
        · subst h
          cases hf : op.file with
          | none =>
            cases op <;> simp [Op.file] at hf
            simp [takes] at no
          | some file => exact .inr (.inr ⟨file, hf, by simp [refuse, hf]⟩)
        · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨file, of, by simp [refuse, h]⟩)

theorem run_known (limit n : Nat) (s : State) (op : Op) (h : Known s op) :
    Known (run limit n s) op := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih => exact ih _ (step_known limit s op h)

/-- No file that misses bytes takes the place of a whole one. -/
theorem step_unharmed (limit : Nat) (s : State) (h : s.harmed = false) :
    (step limit s).harmed = false := by
  unfold step
  split
  · exact h
  · rename_i op rest q
    split
    · rename_i yes
      cases op <;> simp_all [apply, takes]
      intro misses over
      rcases yes.1.2 with (whole | none) | same
      · exact absurd misses whole
      · exact absurd none over
      · exact same
    · exact h

theorem run_unharmed (limit n : Nat) (s : State) (h : s.harmed = false) :
    (run limit n s).harmed = false := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih => exact ih _ (step_unharmed limit s h)

theorem run_within (limit n : Nat) (s : State) :
    (run limit n s).used ≤ max limit s.used := by
  induction n generalizing s with
  | zero => exact Nat.le_max_right _ _
  | succ n ih =>
    refine Nat.le_trans (ih _) ?_
    have : (step limit s).used ≤ max limit s.used := by
      unfold step
      split
      · exact Nat.le_max_right _ _
      · rename_i op rest q
        split
        · rename_i yes
          cases op <;> simp [apply, takes] at yes ⊢ <;> omega
        · exact Nat.le_max_right _ _
    omega

theorem leads_drop (names : List (Nat × Nat)) (name other : Nat) (h : other ≠ name) :
    leads (drop names name) other = leads names other := by
  induction names with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨at', file⟩ := entry
    simp only [leads, drop, List.filter, List.lookup] at ih ⊢
    by_cases mine : at' = name
    · subst mine
      have ne : (other == at') = false := by simp [h]
      simpa [ne] using ih
    · have keep : (at' != name) = true := by simp [mine]
      simp only [keep, List.lookup]
      split
      · rfl
      · exact ih

theorem leads_point (names : List (Nat × Nat)) (name other file : Nat) (h : other ≠ name) :
    leads (point names name file) other = leads names other := by
  have ne : (other == name) = false := by simp [h]
  have := leads_drop names name other h
  simpa [leads, point, List.lookup, ne] using this

/-- A name that leads to `file` still does after a change that was not made on `file`. -/
theorem step_spares (limit name file : Nat) (s : State) (here : leads s.names name = file)
    (some' : file ≠ 0) (other : ∀ op ∈ s.queue, file ∉ op.on) :
    leads (step limit s).names name = file := by
  unfold step
  split
  · exact here
  · rename_i op rest q
    have mine : file ∉ op.on := other op (by simp [q])
    split
    · rename_i yes
      cases op with
      | data => exact here
      | free => exact here
      | empty => exact here
      | create at' made | link at' made =>
        have ne : name ≠ at' := by
          rintro rfl
          simp [takes, here, some'] at yes
        simpa [apply, leads_point _ _ _ _ ne] using here
      | unlink at' was heir =>
        have ne : name ≠ at' := by
          rintro rfl
          simp [takes, here] at yes
          simp [Op.on, yes.1] at mine
        simpa [apply, leads_drop _ _ _ ne] using here
      | rename at' moved to over heir =>
        simp [takes] at yes
        simp [Op.on] at mine
        have first : name ≠ at' := by
          rintro rfl
          exact mine.1 (here.symm.trans yes.1.1.1)
        have second : name ≠ to := by
          rintro rfl
          exact mine.2 (here.symm.trans yes.1.1.2)
        simpa [apply, leads_point _ _ _ _ second, leads_drop _ _ _ first] using here
      | exchange at' moved to swapped =>
        simp [takes] at yes
        simp [Op.on] at mine
        have first : name ≠ at' := by
          rintro rfl
          exact mine.1 (here.symm.trans yes.1.1)
        have second : name ≠ to := by
          rintro rfl
          exact mine.2 (here.symm.trans yes.1.2)
        simpa [apply, leads_point _ _ _ _ second, leads_point _ _ _ _ first] using here
    · exact here

theorem step_queue (limit : Nat) (s : State) (op : Op) (h : op ∈ (step limit s).queue) :
    op ∈ s.queue := by
  unfold step at h
  split at h
  · exact h
  · rename_i head rest q
    split at h <;> exact q ▸ List.mem_cons_of_mem _ h

theorem run_spares (limit n name file : Nat) (s : State) (here : leads s.names name = file)
    (some' : file ≠ 0) (other : ∀ op ∈ s.queue, file ∉ op.on) :
    leads (run limit n s).names name = file := by
  induction n generalizing s with
  | zero => exact here
  | succ n ih =>
    exact ih _ (step_spares limit name file s here some' other)
      (fun op mem => other op (step_queue limit s op mem))

/-- A name leads to `file`. -/
def Kept (s : State) (file : Nat) : Prop := ∃ name, leads s.names name = file

theorem holds_kept (names : List (Nat × Nat)) (short : List Nat) (was heir : Nat)
    (some' : heir ≠ 0) (h : holds names short was heir = true) :
    ∃ name, leads names name = heir := by
  simp only [holds, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h
  rcases h with none | ⟨⟨entry, _, here⟩, _⟩
  · exact absurd none some'
  · exact ⟨entry.1, here⟩

/-- True when `op`, should it take a name away from `file`, was made while that had another one. -/
def Op.leaves (file : Nat) : Op → Prop
  | .unlink _ was heir => was = file → heir = file
  | .rename _ _ _ over heir => over = file → heir = file
  | _ => True

/-- A file that every change left with a name in the mount keeps one on the server, whatever was
refused in between. -/
theorem step_keeps (limit file : Nat) (s : State) (some' : file ≠ 0) (kept : Kept s file)
    (left : ∀ op ∈ s.queue, op.leaves file) : Kept (step limit s) file := by
  unfold step
  split
  · exact kept
  · rename_i op rest q
    have mine : op.leaves file := left op (by simp [q])
    obtain ⟨name, here⟩ := kept
    split
    · rename_i yes
      cases op with
      | data => exact ⟨name, here⟩
      | free => exact ⟨name, here⟩
      | empty => exact ⟨name, here⟩
      | create at' made | link at' made =>
        have ne : name ≠ at' := by
          rintro rfl
          simp [takes, here, some'] at yes
        exact ⟨name, by simpa [apply, leads_point _ _ _ _ ne] using here⟩
      | unlink at' was heir =>
        simp [takes] at yes
        by_cases same : name = at'
        · subst same
          have of : heir = file := mine (yes.1.symm.trans here)
          subst of
          exact holds_kept _ _ _ _ some' yes.2
        · exact ⟨name, by simpa [apply, leads_drop _ _ _ same] using here⟩
      | rename at' moved to over heir =>
        simp only [takes, Bool.and_eq_true, beq_iff_eq] at yes
        by_cases first : name = at'
        · subst first
          exact ⟨to, by simp [apply, leads, point]; exact yes.1.1.1.symm.trans here⟩
        · by_cases second : name = to
          · subst second
            have of : heir = file := mine (yes.1.1.2.symm.trans here)
            subst of
            exact holds_kept _ _ _ _ some' yes.2
          · exact ⟨name, by
              simpa [apply, leads_point _ _ _ _ second, leads_drop _ _ _ first] using here⟩
      | exchange at' moved to swapped =>
        simp only [takes, Bool.and_eq_true, beq_iff_eq] at yes
        by_cases first : name = at'
        · subst first
          exact ⟨to, by simp [apply, leads, point]; exact yes.1.1.symm.trans here⟩
        · by_cases second : name = to
          · subst second
            have of : swapped = file := yes.1.2.symm.trans here
            refine ⟨at', ?_⟩
            have ne : at' ≠ name := fun h => first h.symm
            simp only [apply, leads_point _ _ _ _ ne]
            simp [leads, point, of]
          · exact ⟨name, by
              simpa [apply, leads_point _ _ _ _ second, leads_point _ _ _ _ first] using here⟩
    · exact ⟨name, here⟩

theorem run_keeps (limit n file : Nat) (s : State) (some' : file ≠ 0) (kept : Kept s file)
    (left : ∀ op ∈ s.queue, op.leaves file) : Kept (run limit n s) file := by
  induction n generalizing s with
  | zero => exact kept
  | succ n ih =>
    exact ih _ (step_keeps limit file s some' kept left)
      (fun op mem => left op (step_queue limit s op mem))

/-- What goes for a heir that is another file goes only while that one is there and whole. -/
theorem taken_for_a_whole_one (limit name was heir : Nat) (s : State) (some' : heir ≠ 0)
    (other : heir ≠ was) (yes : takes limit s (.unlink name was heir) = true) :
    Kept (apply s (.unlink name was heir)) heir ∧ heir ∉ s.short := by
  simp only [takes, Bool.and_eq_true] at yes
  refine ⟨holds_kept _ _ _ _ some' yes.2, ?_⟩
  have h := yes.2
  simp [holds, some', other] at h
  exact h.2

end FileSystem.Full
