/-!
What a plain disk or an import takes for "not there" in a customer's bucket, and what it writes and
deletes on that answer (`Bucket::or_absent`, `probe`, `unmoved`, `put`, `delete` in `plain.rs`; the
copier and `check` in `import.rs` ask through the same `or_absent`).

S3 answers 403 for a key that is not there to keys that may not list by its name, and 403 as well for
an object that is there and forbidden. The code tells them apart with a listing that goes on from just
before the key.

Abstractions: an object is its content, as an etag names one content (A9). A listing shows the folder
object `x/` under the name `x`, as object_store does. Nobody else changes the key between the look and
the write that follows it, but for `arrive`: there the bucket has become anything else by the time the
write comes in.

Assumptions, each a hypothesis: `Honest`, a store that brings an object has it and one that says 404
does not, while a 403 or a failure says nothing; `Lists`, a listing asked to go on after `o` brings
every key above `o` in ascending order, and where it stops early it says so.

Claims:
1. `absent_is_absent`: a key is called absent only when it is.
2. `put_harms_nobody`, `delete_harms_nobody`: whatever the store answered, the only object a put or a
   delete replaces is the one at its key that the disk knows.
3. `forbidden_is_an_error`: an object that is there and forbidden makes both end in an error and
   changes nothing.
4. `missing_is_found_out`: a key that is not there is called absent, but for a name the bucket has a
   folder object of.
5. `folder_is_there`: an empty object is taken for a folder only when the bucket has the folder object.
   A forbidden empty file of the same name then goes unnamed
   (`Controls.AB_a_forbidden_file_hides_behind_its_folder_object`).
6. `a_checked_write_harms_nobody`: a write whose condition the store checks itself replaces only the
   object that the disk knows, whatever another tool did since the look. One that it does not check
   replaces what is there (`Controls.AB_an_unchecked_write_loses_a_change_since_the_look`).
-/

namespace FileSystem.Absent

/-- A key by its bytes. -/
abbrev Key := List Nat
abbrev Content := List Nat
abbrev Store := Key → Option Content

def slash : Nat := 47

inductive Answer where
  | object (c : Content)
  | missing
  | denied
  | failed
  deriving Repr, DecidableEq

/-- Broken variants for the controls: every 403 taken for "not there". -/
structure Broken where
  deniedIsAbsent : Bool := false

/-- The name a listing shows a key under. -/
def shown (key : Key) : Key := if key.getLast? = some slash then key.dropLast else key

/-- Where the listing goes on from: just before `path`. `far` is one key too far. -/
def offset (path : Key) (far : Bool := false) : Key := if far then path else shown path.dropLast

/-- True when the listing went by the place of `path` and did not bring it. None is a listing that
failed there. -/
def passes (path : Key) : List (Option Key) → Bool
  | [] => true
  | none :: _ => false
  | some key :: rest =>
    if shown key < path then passes path rest else if shown key = path then false else true

/-- `or_absent`. -/
def orAbsent (b : Broken) (path : Key) (listing : List (Option Key)) : Answer → Answer
  | .denied => if b.deniedIsAbsent || passes path listing then .missing else .denied
  | answer => answer

inductive Look where
  | fits
  | moved
  | error
  deriving Repr, DecidableEq

/-- `unmoved`: whether the bucket holds at a key what the disk knows of it. -/
def look (known : Option Content) : Answer → Look
  | .object c => if known = some c then .fits else .moved
  | .missing => if known = none then .fits else .moved
  | .denied | .failed => .error

def set (s : Store) (path : Key) (c : Option Content) : Store := fun key => if key = path then c else s key

/-- `put`: how it went, and the bucket after it. `checks` is a store that takes the condition with the
write and looks for itself; another one is asked first. -/
def put (b : Broken) (checks : Bool) (s : Store) (path : Key) (known : Option Content) (body : Content)
    (answer : Answer) (listing : List (Option Key)) : Look × Store :=
  let heard := orAbsent b path listing answer
  if checks then
    if s path = known then (.fits, set s path (some body))
    else match heard with
      | .object c => (if c = body then .fits else .moved, s)
      | .missing => (.moved, s)
      | .denied | .failed => (.error, s)
  else match look known heard with
    | .fits => (.fits, set s path (some body))
    | other => (other, s)

/-- `delete`: a key that is not there counts as deleted. -/
def delete (b : Broken) (s : Store) (path : Key) (known : Option Content) (answer : Answer)
    (listing : List (Option Key)) : Look × Store :=
  match orAbsent b path listing answer with
  | .missing => (.fits, set s path none)
  | heard => match look known heard with
    | .fits => (.fits, set s path none)
    | other => (other, s)

/-- A put, a copy (`c` is some content) or a delete (none) that went out after a look as `now` comes in.
`checks` is whether the store holds it to its condition, that the key has what the disk knows of it
(`StoreChecks`). -/
def arrive (checks : Bool) (now : Store) (path : Key) (known c : Option Content) : Look × Store :=
  if checks && now path != known then (.moved, now) else (.fits, set now path c)

inductive Found where
  | file
  | folder
  | error
  deriving Repr, DecidableEq

/-- `probe`: what an empty object a listing shows as `x` is. `holds` is whether the bucket brought the
folder object `x/`. -/
def probe (b : Broken) (holds : Bool) : Answer → Found
  | .object _ => .file
  | .missing => .folder
  | .denied => if b.deniedIsAbsent || holds then .folder else .error
  | .failed => .error

/-- What an answer says of the bucket is so. -/
def Honest (s : Store) (path : Key) : Answer → Prop
  | .object c => s path = some c
  | .missing => s path = none
  | .denied | .failed => True

/-- The listing of `s` that goes on after `o`: every key above it, in order, maybe cut by a failure. -/
def Lists (s : Store) (o : Key) (listing : List (Option Key)) : Prop :=
  ∃ keys : List Key, keys.Pairwise (· < ·) ∧ (∀ key, key ∈ keys ↔ (s key).isSome ∧ o < key) ∧
    (listing = keys.map some ∨ ∃ n, listing = (keys.take n).map some ++ [none])

theorem shorter_is_before : ∀ (a b : Key), b ≠ [] → a < a ++ b
  | [], b, h => by
    cases b with
    | nil => exact absurd rfl h
    | cons x xs => exact List.nil_lt_cons x xs
  | x :: xs, b, h => by
    rw [List.cons_append, List.cons_lt_cons_iff]
    exact .inr ⟨rfl, shorter_is_before xs b h⟩

theorem dropLast_before (key : Key) (h : key ≠ []) : key.dropLast < key := by
  have parts := List.dropLast_concat_getLast h
  have less := shorter_is_before key.dropLast [key.getLast h] (by simp)
  rwa [parts] at less

theorem shown_before (key path : Key) (h : key < path) : shown key < path := by
  unfold shown
  split
  · by_cases e : key = []
    · subst e; simpa using h
    · exact List.lt_trans (dropLast_before key e) h
  · exact h

/-- The code's offset lies before the key it looks for. -/
theorem offset_before (path : Key) (h : path ≠ []) : offset path < path := by
  unfold offset
  exact shown_before _ _ (dropLast_before path h)

theorem passes_not (path : Key) (file : shown path = path) :
    ∀ keys : List Key, keys.Pairwise (· < ·) → path ∈ keys →
      passes path (keys.map some) = false ∧
        ∀ n, passes path ((keys.take n).map some ++ [none]) = false
  | [], _, h => by cases h
  | key :: rest, sorted, h => by
    obtain ⟨above, sorted⟩ := List.pairwise_cons.1 sorted
    rcases List.mem_cons.1 h with e | later
    · subst e
      have no : ¬ path < path := List.lt_irrefl path
      refine ⟨by simp [passes, file, no], fun n => ?_⟩
      cases n with
      | zero => simp [passes]
      | succ n => simp [passes, file, no]
    · have less := shown_before key path (above path later)
      obtain ⟨whole, cut⟩ := passes_not path file rest sorted later
      refine ⟨by simpa [passes, less] using whole, fun n => ?_⟩
      cases n with
      | zero => simp [passes]
      | succ n => simpa [passes, less] using cut n

/-- A listing never goes by a key that is there. -/
theorem listing_brings_what_is_there (s : Store) (o path : Key) (listing : List (Option Key))
    (file : shown path = path) (early : o < path) (lists : Lists s o listing)
    (there : (s path).isSome) : passes path listing = false := by
  obtain ⟨keys, sorted, all, whole | ⟨n, cut⟩⟩ := lists
  · rw [whole]; exact (passes_not path file keys sorted ((all path).2 ⟨there, early⟩)).1
  · rw [cut]; exact (passes_not path file keys sorted ((all path).2 ⟨there, early⟩)).2 n

/-- Claim 1. -/
theorem absent_is_absent (s : Store) (o path : Key) (listing : List (Option Key)) (answer : Answer)
    (file : shown path = path) (early : o < path) (lists : Lists s o listing)
    (honest : Honest s path answer) (h : orAbsent {} path listing answer = .missing) :
    s path = none := by
  cases answer with
  | missing => exact honest
  | object c => simp [orAbsent] at h
  | failed => simp [orAbsent] at h
  | denied =>
    cases there : s path with
    | none => rfl
    | some c =>
      have no := listing_brings_what_is_there s o path listing file early lists (by simp [there])
      simp [orAbsent, no] at h

theorem heard_object (s : Store) (path : Key) (listing : List (Option Key)) (answer : Answer) (c : Content)
    (honest : Honest s path answer) (h : orAbsent {} path listing answer = .object c) :
    s path = some c := by
  cases answer with
  | object d => simp only [orAbsent, Answer.object.injEq] at h; subst h; exact honest
  | missing => simp [orAbsent] at h
  | failed => simp [orAbsent] at h
  | denied => simp only [orAbsent] at h; split at h <;> cases h

/-- What the disk goes ahead on is so: the bucket holds at the key what the disk knows of it. -/
theorem look_fits (s : Store) (o path : Key) (listing : List (Option Key)) (answer : Answer)
    (known : Option Content) (file : shown path = path) (early : o < path) (lists : Lists s o listing)
    (honest : Honest s path answer) (h : look known (orAbsent {} path listing answer) = .fits) :
    s path = known := by
  cases heard : orAbsent {} path listing answer with
  | object c =>
    have there := heard_object s path listing answer c honest heard
    simp only [heard, look] at h
    split at h
    · rename_i e; rw [there, e]
    · cases h
  | missing =>
    have gone := absent_is_absent s o path listing answer file early lists honest heard
    simp only [heard, look] at h
    split at h
    · rename_i e; rw [gone, e]
    · cases h
  | denied => simp [heard, look] at h
  | failed => simp [heard, look] at h

/-- Every object of `s` is in `after` too, but for the one at `path` when it is `known`. -/
def Kept (s after : Store) (path : Key) (known : Option Content) : Prop :=
  ∀ key c, s key = some c → after key = some c ∨ (key = path ∧ known = some c)

theorem kept_set (s : Store) (path : Key) (known c : Option Content) (h : s path = known) :
    Kept s (set s path c) path known := by
  intro key d there
  by_cases e : key = path
  · subst e; exact .inr ⟨rfl, by rw [← h, there]⟩
  · exact .inl (by simp [set, e, there])

theorem kept_same (s : Store) (path : Key) (known : Option Content) : Kept s s path known :=
  fun _ _ there => .inl there

/-- Claim 2, a put. -/
theorem put_harms_nobody (checks : Bool) (s : Store) (o path : Key) (known : Option Content)
    (body : Content) (answer : Answer) (listing : List (Option Key)) (file : shown path = path)
    (early : o < path) (lists : Lists s o listing) (honest : Honest s path answer) :
    Kept s (put {} checks s path known body answer listing).2 path known := by
  unfold put
  cases checks with
  | true =>
    simp only [ite_true]
    split
    · rename_i h; exact kept_set s path known _ h
    · split <;> exact kept_same s path known
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    split
    · rename_i h
      exact kept_set s path known _ (look_fits s o path listing answer known file early lists honest h)
    · exact kept_same s path known

/-- Claim 2, a delete. -/
theorem delete_harms_nobody (s : Store) (o path : Key) (known : Option Content) (answer : Answer)
    (listing : List (Option Key)) (file : shown path = path) (early : o < path)
    (lists : Lists s o listing) (honest : Honest s path answer) :
    Kept s (delete {} s path known answer listing).2 path known := by
  unfold delete
  split
  · rename_i h
    have gone := absent_is_absent s o path listing answer file early lists honest h
    intro key c there
    by_cases e : key = path
    · subst e; rw [gone] at there; cases there
    · exact .inl (by simp [set, e, there])
  · split
    · rename_i h
      exact kept_set s path known _ (look_fits s o path listing answer known file early lists honest h)
    · exact kept_same s path known

/-- Claim 6. -/
theorem a_checked_write_harms_nobody (now : Store) (path : Key) (known c : Option Content) :
    Kept now (arrive true now path known c).2 path known ∧
      (now path ≠ known → arrive true now path known c = (.moved, now)) := by
  unfold arrive
  by_cases h : now path = known
  · simp only [h, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ite_false]
    exact ⟨kept_set now path known c h, fun no => absurd rfl no⟩
  · have moved : (now path != known) = true := by simpa using h
    simp only [moved, Bool.and_true, ite_true]
    exact ⟨kept_same now path known, fun _ => trivial⟩

/-- Claim 3. A store that takes the condition with the write may still take one over the object the
disk knows. -/
theorem forbidden_is_an_error (checks : Bool) (s : Store) (o path : Key) (known : Option Content)
    (body c : Content) (listing : List (Option Key)) (file : shown path = path) (early : o < path)
    (lists : Lists s o listing) (there : s path = some c) (other : checks = true → known ≠ some c) :
    put {} checks s path known body .denied listing = (.error, s) ∧
      delete {} s path known .denied listing = (.error, s) := by
  have no := listing_brings_what_is_there s o path listing file early lists (by simp [there])
  refine ⟨?_, by simp [delete, orAbsent, no, look]⟩
  cases checks with
  | false => simp [put, orAbsent, no, look]
  | true =>
    have differs : ¬ s path = known := fun e => other rfl (by rw [← e, there])
    simp [put, orAbsent, no, differs]

theorem goes_by (path : Key) : ∀ keys : List Key, (∀ key ∈ keys, shown key ≠ path) →
    passes path (keys.map some) = true
  | [], _ => rfl
  | key :: rest, h => by
    have differs := h key List.mem_cons_self
    have later := goes_by path rest fun k hk => h k (List.mem_cons_of_mem _ hk)
    simp only [List.map_cons, passes, differs, ite_false]
    split
    · exact later
    · rfl

/-- Claim 4. -/
theorem missing_is_found_out (s : Store) (path : Key) (keys : List Key)
    (all : ∀ key ∈ keys, (s key).isSome) (gone : s path = none) (noFolder : s (path ++ [slash]) = none) :
    orAbsent {} path (keys.map some) .denied = .missing := by
  have other : ∀ key ∈ keys, shown key ≠ path := by
    intro key hk e
    have there := all key hk
    unfold shown at e
    split at e
    · rename_i ends
      obtain ⟨name, parts⟩ := List.getLast?_eq_some_iff.1 ends
      rw [parts, List.dropLast_concat] at e
      rw [parts, e, noFolder] at there
      cases there
    · rw [e, gone] at there; cases there
  simp [orAbsent, goes_by path keys other]

/-- Claim 5. `listed`: the listing showed `path`, so the bucket has a file or a folder object of it. -/
theorem folder_is_there (s : Store) (path : Key) (answer : Answer) (holds : Bool)
    (listed : (s path).isSome ∨ (s (path ++ [slash])).isSome) (honest : Honest s path answer)
    (held : holds = true → (s (path ++ [slash])).isSome) (h : probe {} holds answer = .folder) :
    (s (path ++ [slash])).isSome := by
  cases answer with
  | object c => simp [probe] at h
  | failed => simp [probe] at h
  | missing =>
    rcases listed with there | there
    · rw [show s path = none from honest] at there; cases there
    · exact there
  | denied =>
    cases holds with
    | true => exact held rfl
    | false => simp [probe] at h

end FileSystem.Absent
