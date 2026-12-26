import FileSystem.Table

/-!
Plain disks (`src/server/plain.rs`): the tree mirrored 1:1 to a customer's bucket, `exclude`
prefixes that belong to another disk, and listings that bring outside edits in.

Five parts:
1. `checkNamespace`: `Plain::check_namespace`, which refuses a commit that makes a name at or
   below an excluded prefix, on the numbered ops, refusing what the trial table refuses.
   `checkBefore` is the check before F3 was fixed: on unnumbered ops, stopping at the first op
   the trial refused. The code finds prefixes with a trie (`exclude.rs`); the model scans the
   list, which `exclude::tests::trie_hides_what_the_scan_hides` and the replay tie together.
2. `Mirror`: a round plans with the exclude list it read, then acts; `set_exclude` waits for a
   round in flight (`gated`, the F4 fix). `changeExclude` is `POST /v1/disks/{id}/exclude`.
3. `takesBucket` and `beside`: what a listing does with a changed object at the key of a file
   (`arrival_ops`, `upload_outrun`).
4. `Put`: an upload on the condition that the key still holds what the server last saw (`put`).
5. `Slot`: one key of the bucket while a large file goes up in parts (`upload`): the object
   appears only when every part is in, and a failure or a crash mid-upload leaves the object
   the key had.
-/

namespace FileSystem.Plain

/-- An excluded prefix as names, e.g. `agent/` is `[agent]`. -/
abbrev Prefix := List Name

/-- Where an op puts a name, and whether it is an empty directory (allowed at a prefix itself). -/
def target : Op → Option (Ino × Name × Bool)
  | .create p n _ k _ _ => some (p, n, k == .dir)
  | .link p n _ => some (p, n, false)
  | .rename _ _ np nn => some (np, nn, false)
  | _ => none

def namesChange (ops : List Op) : Bool := ops.any (fun op => (target op).isSome)

/-- The op would put a name at or below `pre` in `t`. -/
def intoPrefix (t : Table) (pre : Prefix) (op : Op) : Bool :=
  match target op, pre.getLast?, pre.dropLast with
  | some (parent, name, emptyDir), some last, above =>
    let inside := match t.resolve pre with
      | .ok dir => t.isInside parent dir Table.depthFuel
      | .error _ => false
    let at_ := (match t.resolve above with | .ok p => p == parent | .error _ => false) && name == last
    inside || (at_ && !emptyDir)
  | _, _, _ => false

/-- What is at the prefix moved there and is a directory with entries, or no directory at all, as
a rename of a directory above it can bring (`Placed::follow`). -/
def filled (t : Table) (pre : Prefix) (before : Option Ino) : Bool :=
  match t.resolve pre with
  | .ok d => some d != before && (match t.dir d with | .ok es => !es.isEmpty | .error _ => true)
  | .error _ => false

/-- The ops one at a time on a trial table. With `stopOk` (the code before F3) an op the trial
table refuses ends the check with "fine"; the code refuses instead. -/
def checkLoop (stopOk : Bool) (prefixes : List Prefix) (before : List (Option Ino)) :
    Table → List Op → Except Nat Unit
  | _, [] => .ok ()
  | t, op :: rest =>
    if prefixes.any (fun pre => intoPrefix t pre op) then .error Errno.EACCES
    else match t.applyOp op 0 with
      | .error e => if stopOk then .ok () else .error e
      | .ok t' =>
        if (prefixes.zip before).any (fun (pre, b) => filled t' pre b) then .error Errno.EACCES
        else checkLoop stopOk prefixes before t' rest

def before (t : Table) (prefixes : List Prefix) : List (Option Ino) :=
  prefixes.map (fun pre => (t.resolve pre).toOption)

/-- The check before F3 was fixed: on the ops as the client sent them. -/
def checkBefore (t : Table) (ops : List Op) (prefixes : List Prefix) : Except Nat Unit :=
  if prefixes.isEmpty || !namesChange ops then .ok ()
  else checkLoop true prefixes (before t prefixes) t ops

/-- `check_namespace` as the code runs it: creates numbered first, and what the trial table
refuses is refused. -/
def checkNamespace (t : Table) (ops : List Op) (prefixes : List Prefix) : Except Nat Unit :=
  let ops := (numberCreates ops t.nextIno).1
  if prefixes.isEmpty || !namesChange ops then .ok ()
  else checkLoop false prefixes (before t prefixes) t ops

/-- The check looks at every op of the commit, each on the table the ops before it left. -/
theorem checkLoop_examines_all {prefixes : List Prefix} {bs : List (Option Ino)} :
    ∀ {t : Table} {ops : List Op}, checkLoop false prefixes bs t ops = .ok () →
      ∀ k (hk : k < ops.length), ∃ tk, t.applyOps (ops.take k) 0 = .ok tk ∧
        prefixes.all (fun pre => !intoPrefix tk pre ops[k]) = true := by
  intro t ops
  induction ops generalizing t with
  | nil => intro _ k hk; cases hk
  | cons op rest ih =>
    intro h k hk
    unfold checkLoop at h
    split at h
    · cases h
    · rename_i hpre
      split at h
      · cases h
      · rename_i t' ht'
        split at h
        · cases h
        · cases k with
          | zero =>
            refine ⟨t, rfl, ?_⟩
            simp only [List.getElem_cons_zero]
            simpa [List.all_eq_true, List.any_eq_true] using hpre
          | succ k =>
            obtain ⟨tk, htk, hall⟩ := ih h k (by simp at hk; omega)
            refine ⟨tk, ?_, by simpa using hall⟩
            simp only [List.take_succ_cons, Table.applyOps, List.foldlM_cons]
            unfold Table.applyOps at htk
            simp only [bind, Except.bind, ht']
            exact htk

/-! ### The mirror and `set_exclude` -/

abbrev Key := List Char

def hidden (exclude : List Key) (key : Key) : Bool :=
  exclude.any (fun p => p.isPrefixOf key || p.dropLast == key)

/-- `gated` is the code: `set_exclude` waits for the round in flight (false: before F4). -/
structure Mirror where
  exclude : List Key
  round : List Key
  /-- Every bucket write or delete, with the exclude list in force when it was made. -/
  done : List (Key × List Key)
  deriving Repr, DecidableEq

inductive MInput where
  /-- A round plans to write or delete these keys, leaving out what its exclude list hides. -/
  | plan (keys : List Key)
  /-- The round makes its next bucket call. -/
  | act
  | setExclude (ex : List Key)
  deriving Repr

def mstep (gated : Bool) (m : Mirror) : MInput → Mirror
  | .plan keys =>
    if m.round.isEmpty then { m with round := keys.filter (fun k => !hidden m.exclude k) } else m
  | .act =>
    match m.round with
    | k :: rest => { m with round := rest, done := m.done ++ [(k, m.exclude)] }
    | [] => m
  | .setExclude ex => if gated && !m.round.isEmpty then m else { m with exclude := ex }

def mrun (gated : Bool) (inputs : List MInput) : Mirror :=
  inputs.foldl (mstep gated) { exclude := [], round := [], done := [] }

def MInv (m : Mirror) : Prop :=
  (∀ k ∈ m.round, hidden m.exclude k = false) ∧ ∀ p ∈ m.done, hidden p.2 p.1 = false

theorem minv_step {m : Mirror} (h : MInv m) (i : MInput) : MInv (mstep true m i) := by
  obtain ⟨h1, h2⟩ := h
  cases i with
  | plan keys =>
    simp only [mstep]
    split
    · refine ⟨fun k hk => ?_, h2⟩
      simpa using (List.mem_filter.1 hk).2
    · exact ⟨h1, h2⟩
  | act =>
    simp only [mstep]
    split
    · rename_i k rest hr
      refine ⟨fun x hx => h1 x (by rw [hr]; exact List.mem_cons_of_mem _ hx), ?_⟩
      intro p hp
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | hp
      · exact h2 p hp
      · subst hp; exact h1 k (by rw [hr]; exact List.mem_cons_self)
    · exact ⟨h1, h2⟩
  | setExclude ex =>
    simp only [mstep, Bool.true_and]
    split
    · exact ⟨h1, h2⟩
    · rename_i hr
      simp only [Bool.not_eq_true', Bool.not_eq_false, List.isEmpty_iff] at hr
      refine ⟨fun k hk => (by rw [hr] at hk; cases hk), h2⟩

/-- With `set_exclude` waiting for the round in flight, the bucket is never written or deleted
at a key the exclude list in force hides. -/
theorem mirror_respects_exclude (inputs : List MInput) :
    ∀ p ∈ (mrun true inputs).done, hidden p.2 p.1 = false := by
  suffices ∀ m, MInv m → MInv (inputs.foldl (mstep true) m) from
    (this _ ⟨fun k hk => (by cases hk), fun p hp => (by cases hp)⟩).2
  induction inputs with
  | nil => intro m h; exact h
  | cons i rest ih => intro m h; exact ih _ (minv_step h i)

/-! ### What a listing does with a changed object -/

/-- A file at a key as a listing sees it. Times are server nanoseconds for `ctime`, and the
bucket's `last_modified` for `modified`. `intent` is the tag of an upload this server started
to that key and has not settled (`Table::uploads`). `stranded`: the file still reads bytes from
the object that the listed one replaced, so it is not whole any more. -/
structure Seen where
  dirty : Bool
  ctime : Nat
  localTag : Nat
  modified : Nat
  intent : Option Nat
  stranded : Bool := false
  deriving Repr, DecidableEq

/-- The file keeps the name: it changed after the object and is whole (`keep_local`). -/
def keepsLocal (s : Seen) : Bool := s.dirty && decide (s.ctime > s.modified) && !s.stranded

/-- True when the listing gives the file's name to the bucket's object. -/
def takesBucket (s : Seen) : Bool :=
  match s.intent with
  | some t => if s.localTag == t then !keepsLocal s else false
  | none => !keepsLocal s

/-- True when both changed, so the one that does not get the name is kept beside it. An object
found where an upload of this server is not settled counts as that upload; the code also compares
the sizes. -/
def beside (s : Seen) : Bool := s.dirty && s.intent.isNone

/-- Whether the content of the file, and that of the object, is still somewhere on the disk. -/
def kept (s : Seen) : Bool × Bool :=
  if takesBucket s then (beside s, true) else (true, beside s)

theorem conflict_keeps_both (s : Seen) (dirty : s.dirty = true) (foreign : s.intent = none) :
    kept s = (true, true) := by
  unfold kept beside
  split <;> simp [dirty, foreign]

/-- An object someone else wrote after the last local write (by the bucket's clock) takes the
name; a local write that is newer than the object, or not yet in the bucket, keeps it. -/
theorem takes_only_newer (s : Seen) (h : takesBucket s = true) (dirty : s.dirty = true)
    (whole : s.stranded = false) : s.ctime ≤ s.modified := by
  unfold takesBucket keepsLocal at h
  split at h
  · split at h
    · simp [dirty, whole] at h; exact h
    · cases h
  · simp [dirty, whole] at h; exact h

/-- When this server's own unsettled upload is what the listing finds, and the file changed
since that upload started, the change wins, whatever the clocks say. -/
theorem own_upload_never_wins (s : Seen) (t : Nat) (h : s.intent = some t) (changed : s.localTag ≠ t) :
    takesBucket s = false := by
  unfold takesBucket
  simp [h, changed]

/-! ### Uploads beside another tool that writes the same key (`put`) -/

/-- One key. `object` is what the bucket holds and `seen` what the server last saw there, by a
listing or its own upload; versions are numbers, `none` is no object. `lost` are versions of
others that the server replaced without having seen them. -/
structure Put where
  object : Option Nat := none
  seen : Option Nat := none
  next : Nat := 0
  lost : List Nat := []
  deriving Repr, DecidableEq

inductive PInput where
  /-- Another tool puts an object at the key. -/
  | other
  /-- Another tool deletes it. -/
  | otherDelete
  | list
  | put
  deriving Repr

/-- `checked` is a put the store takes only while the key holds what the server saw. -/
def pstep (checked : Bool) (k : Put) : PInput → Put
  | .other => { k with object := some k.next, next := k.next + 1 }
  | .otherDelete => { k with object := none }
  | .list => { k with seen := k.object }
  | .put =>
    if checked && k.object != k.seen then k
    else { object := some k.next, seen := some k.next, next := k.next + 1,
           lost := if k.object == k.seen then k.lost else k.lost ++ k.object.toList }

def prun (checked : Bool) (inputs : List PInput) : Put := inputs.foldl (pstep checked) {}

theorem put_loses_nothing (inputs : List PInput) : (prun true inputs).lost = [] := by
  unfold prun
  suffices ∀ k : Put, k.lost = [] → (inputs.foldl (pstep true) k).lost = [] from this _ rfl
  induction inputs with
  | nil => intro k h; exact h
  | cons i rest ih =>
    intro k h
    apply ih
    cases i <;> simp only [pstep] <;> try exact h
    split
    · exact h
    · rename_i same
      have : k.object = k.seen := by simpa using same
      simp [this, h]

/-! ### `POST /v1/disks/{id}/exclude` -/

/-- The list after a change: `add` goes in, then `remove` comes out. The code keeps it sorted
without repeats (a `BTreeSet`); membership is what the model states. -/
def changeExclude (cur add remove : List Key) : List Key :=
  (cur ++ add).filter (fun k => !remove.contains k)

theorem changeExclude_mem {cur add remove : List Key} {k : Key} :
    k ∈ changeExclude cur add remove ↔ (k ∈ cur ∨ k ∈ add) ∧ k ∉ remove := by
  simp only [changeExclude, List.mem_filter, List.mem_append, Bool.not_eq_true']
  have : remove.contains k = false ↔ k ∉ remove := by
    cases h : remove.contains k <;> simp_all [List.contains_iff_mem]
  rw [this]

/-- Two changes that do not undo each other give the same list in either order: two callers
adding at once both land, because the code runs changes one at a time. -/
theorem changes_commute {cur a1 r1 a2 r2 : List Key} (d1 : ∀ k ∈ a1, k ∉ r2) (d2 : ∀ k ∈ a2, k ∉ r1)
    (k : Key) :
    k ∈ changeExclude (changeExclude cur a1 r1) a2 r2 ↔ k ∈ changeExclude (changeExclude cur a2 r2) a1 r1 := by
  simp only [changeExclude_mem]
  constructor
  · rintro ⟨h1, n2⟩
    rcases h1 with ⟨h0, n1⟩ | a2m
    · rcases h0 with c | a1m
      · exact ⟨Or.inl ⟨Or.inl c, n2⟩, n1⟩
      · exact ⟨Or.inr a1m, n1⟩
    · exact ⟨Or.inl ⟨Or.inr a2m, n2⟩, d2 k a2m⟩
  · rintro ⟨h1, n1⟩
    rcases h1 with ⟨h0, n2⟩ | a1m
    · rcases h0 with c | a2m
      · exact ⟨Or.inl ⟨Or.inl c, n1⟩, n2⟩
      · exact ⟨Or.inr a2m, n2⟩
    · exact ⟨Or.inl ⟨Or.inr a1m, n1⟩, d1 k a1m⟩

/-! ### Multipart uploads (`upload`) -/

/-- One key of the bucket. `object` is what a GET answers; `inflight` is an upload this server
started: the content it puts and the bytes sent in parts so far. -/
structure Slot where
  object : List Nat
  inflight : Option (List Nat × List Nat)
  deriving Repr, DecidableEq

inductive UInput where
  /-- A round starts an upload of the file as it is (`put_multipart`). -/
  | begin (content : List Nat)
  /-- The next `n` bytes go up as a part (`WriteMultipart::put`). -/
  | part (n : Nat)
  /-- `writer.finish()`: the store completes the upload, and the parts become the object. -/
  | finish
  /-- A read or a part failed: the upload is aborted. -/
  | fail
  /-- The process dies. The store keeps the parts but never completes an upload by itself. -/
  | crash
  deriving Repr

/-- How the upload is broken, for the controls: `early` completes before every part is in,
`inPlace` writes each part into the object as it goes, as a store without multipart would. -/
structure UBroken where
  early : Bool := false
  inPlace : Bool := false

def ustep (b : UBroken) (k : Slot) : UInput → Slot
  | .begin c => if k.inflight.isNone then { k with inflight := some (c, []) } else k
  | .part n =>
    match k.inflight with
    | some (c, sent) =>
      let sent' := sent ++ (c.drop sent.length).take n
      { object := if b.inPlace then sent' else k.object, inflight := some (c, sent') }
    | none => k
  | .finish =>
    match k.inflight with
    | some (c, sent) =>
      if b.early || sent.length == c.length then { object := sent, inflight := none } else k
    | none => k
  | .fail => { k with inflight := none }
  | .crash => { k with inflight := none }

def urun (b : UBroken) (k : Slot) (inputs : List UInput) : Slot := inputs.foldl (ustep b) k

/-- What the key may show after `inputs`: what it had, or the whole content of an upload. -/
def UInv (allowed : List (List Nat)) (k : Slot) : Prop :=
  k.object ∈ allowed ∧ ∀ c sent, k.inflight = some (c, sent) → c ∈ allowed ∧ sent <+: c

theorem sent_prefix {sent c : List Nat} (h : sent <+: c) (n : Nat) :
    sent ++ (c.drop sent.length).take n <+: c := by
  have hc : c = sent ++ c.drop sent.length := by
    conv => lhs; rw [← List.take_append_drop sent.length c]
    rw [← List.prefix_iff_eq_take.1 h]
  rw [hc]
  simp only [List.length_append, List.drop_left]
  exact (List.prefix_append_right_inj sent).2 (List.take_prefix n _)

theorem uinv_step {allowed : List (List Nat)} {k : Slot} (h : UInv allowed k) (i : UInput)
    (hi : ∀ c, i = .begin c → c ∈ allowed) : UInv allowed (ustep {} k i) := by
  obtain ⟨ho, hf⟩ := h
  cases i with
  | begin c =>
    simp only [ustep]
    split
    · refine ⟨ho, fun c' sent' he => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨hi c rfl, List.nil_prefix⟩
    · exact ⟨ho, hf⟩
  | part n =>
    simp only [ustep]
    split
    · rename_i c sent he
      refine ⟨ho, fun c' sent' he' => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at he'
      obtain ⟨rfl, rfl⟩ := he'
      obtain ⟨hc, hp⟩ := hf c sent he
      exact ⟨hc, sent_prefix hp n⟩
    · exact ⟨ho, hf⟩
  | finish =>
    simp only [ustep]
    split
    · rename_i c sent he
      obtain ⟨hc, hp⟩ := hf c sent he
      split
      · rename_i hl
        simp only [Bool.false_or, beq_iff_eq] at hl
        refine ⟨?_, fun _ _ he' => by cases he'⟩
        rw [hp.eq_of_length hl]
        exact hc
      · exact ⟨ho, hf⟩
    · exact ⟨ho, hf⟩
  | fail => exact ⟨ho, fun _ _ he => by cases he⟩
  | crash => exact ⟨ho, fun _ _ he => by cases he⟩

/-- Whatever happens, the key shows either what it had before or the whole content of an
upload: never a part of one. -/
theorem upload_shows_only_whole (k : Slot) (idle : k.inflight = none) (inputs : List UInput) :
    (urun {} k inputs).object = k.object ∨
      ∃ c, UInput.begin c ∈ inputs ∧ (urun {} k inputs).object = c := by
  let allowed := k.object :: inputs.filterMap (fun i => match i with | .begin c => some c | _ => none)
  suffices ∀ (rest : List UInput) (s : Slot), (∀ i ∈ rest, i ∈ inputs) → UInv allowed s →
      UInv allowed (rest.foldl (ustep {}) s) by
    have h := (this inputs k (fun _ h => h) ⟨List.mem_cons_self, fun _ _ he => by simp [idle] at he⟩).1
    rcases List.mem_cons.1 h with h | h
    · exact Or.inl h
    · obtain ⟨i, hi, hc⟩ := List.mem_filterMap.1 h
      cases i <;> simp at hc
      subst hc
      exact Or.inr ⟨_, hi, rfl⟩
  intro rest
  induction rest with
  | nil => intro s _ h; exact h
  | cons i rest ih =>
    intro s hin h
    refine ih _ (fun j hj => hin j (List.mem_cons_of_mem _ hj)) (uinv_step h i ?_)
    intro c hc
    subst hc
    exact List.mem_cons_of_mem _ (List.mem_filterMap.2 ⟨_, hin _ List.mem_cons_self, rfl⟩)

/-- An upload that a failure or a crash ends before `finish` leaves the key as it was, however
many parts went up. -/
theorem crash_mid_upload_keeps_object (k : Slot) (idle : k.inflight = none) (c : List Nat)
    (parts : List Nat) (stop : UInput) (hstop : stop = .crash ∨ stop = .fail) :
    (urun {} k (.begin c :: parts.map .part ++ [stop])).object = k.object := by
  have hp : ∀ (ps : List Nat) (s : Slot), s.object = k.object →
      ((ps.map UInput.part).foldl (ustep {}) s).object = k.object := by
    intro ps
    induction ps with
    | nil => intro s h; exact h
    | cons n ps ih =>
      intro s h
      apply ih
      simp only [ustep]
      split <;> simp [h]
  simp only [urun, List.foldl_cons, List.foldl_append, List.foldl_nil]
  rcases hstop with rfl | rfl <;>
    exact hp parts _ (by simp [ustep, idle])

end FileSystem.Plain
