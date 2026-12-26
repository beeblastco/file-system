/-!
Import of an existing bucket into a managed disk (`src/server/import.rs`). One file of the
listing: the object as listed (`orig`), what the bucket holds now, the copy in the store and the
checksum recorded with it, and what the disk wrote over the imported bytes.

Abstractions: an etag names one content of a key (A9), so "the object still has the etag listed"
is `bucket = some orig`; a checksum is the content itself (SHA-256 has no collisions, as A3 for
HMAC). The store returns what was put (A2) except under `damage`, which only the verify claims
allow. A read fetches each byte on its own, from the copy or the bucket, as the code fetches each
block; files never grow or shrink here.

Claims:
1. `read_is_original_or_written`: every byte a read answers is the disk's write at that place,
   or else the listed object's byte: never a byte of another version of the object.
2. `verify_means_copied`, `delete_only_when_verified`: the delete of the bucket objects goes
   ahead only when every file has a copy that hashes to a checksum taken from the listed object,
   so every copy is the listed object. A file without a copy that the disk wrote over whole is
   left out of that, and `left_out_is_never_deleted`.
3. `after_delete_reads_everything`: once the objects are deleted every byte still reads.
4. `complete_needs_no_bucket`: once an import is complete every byte reads without the bucket, whatever
   becomes of the bucket and the disk after that.
-/

namespace FileSystem.Import

/-- One file of an import. `over` holds the bytes the disk wrote, by place. -/
structure File where
  orig : List Nat
  bucket : Option (List Nat)
  copy : Option (List Nat)
  sum : Option (List Nat)
  over : List (Option Nat)
  deriving Repr, DecidableEq

def init (orig : List Nat) : File :=
  { orig := orig, bucket := some orig, copy := none, sum := none, over := orig.map (fun _ => none) }

inductive Input where
  /-- The disk writes byte `b` at place `i`. -/
  | write (i b : Nat)
  /-- Another tool puts new content at the key. -/
  | put (d : List Nat)
  /-- Another tool deletes the key. -/
  | remove
  /-- The copier copies the object (`copy`): a GET on the condition of the etag listed. -/
  | copy
  /-- The store's copy is damaged. -/
  | damage (c : List Nat)
  deriving Repr, DecidableEq

/-- Broken variants for the controls: the copier or a read without the etag condition, a verify that
does not compare the copy with its checksum, a delete that takes what was left out too, and an import
that is complete with its first round. -/
structure Broken where
  copyAny : Bool := false
  readAny : Bool := false
  verifyNoSum : Bool := false
  deleteLeftOut : Bool := false
  completeEarly : Bool := false

def step (b : Broken) (f : File) : Input → File
  | .write i x => { f with over := f.over.set i (some x) }
  | .put d => { f with bucket := some d }
  | .remove => { f with bucket := none }
  | .copy =>
    match f.bucket with
    | some d => if b.copyAny || d == f.orig then { f with copy := some d, sum := some d } else f
    | none => f
  | .damage c => { f with copy := some c }

def run (b : Broken) (f : File) (inputs : List Input) : File := inputs.foldl (step b) f

/-- What byte `i` of the file is: the disk's write there, else the listed object's. -/
def visible (f : File) (i : Nat) : Option Nat :=
  match f.over[i]? with
  | some (some x) => some x
  | _ => f.orig[i]?

/-- A read of byte `i`, from the copy when `fromCopy`, else from the bucket on the condition of
the etag listed, falling back on the copy when that fails (`import::read`). -/
def readByte (b : Broken) (f : File) (i : Nat) (fromCopy : Bool) : Option Nat :=
  match f.over[i]? with
  | some (some x) => some x
  | _ =>
    let copied := f.copy.bind (·[i]?)
    if fromCopy then copied
    else match f.bucket with
      | some d => if b.readAny || d == f.orig then d[i]? else copied
      | none => copied

/-- A read of several bytes, each fetched on its own: it answers only when every byte does. -/
def read (b : Broken) (f : File) : List (Nat × Bool) → Option (List Nat)
  | [] => some []
  | (i, c) :: rest =>
    match readByte b f i c, read b f rest with
    | some x, some xs => some (x :: xs)
    | _, _ => none

/-- Every file has a checksum and a copy that matches it, and its key still holds the object as
listed, or, once a delete started (`deleting`), nothing. -/
def verifyOk (b : Broken) (deleting : Bool) (fs : List File) : Bool :=
  fs.all fun f =>
    match f.sum, f.copy with
    | some h, some c => (b.verifyNoSum || c == h) && (f.bucket == some f.orig || (deleting && f.bucket == none))
    | _, _ => false

/-- Never copied, and no byte is read from its object any more: the import ends without it. -/
def leftOut (f : File) : Bool := f.sum.isNone && f.over.all (·.isSome)

/-- The import is complete (`Import::pass`): every file was copied or is left out. -/
def complete (b : Broken) (fs : List File) : Bool :=
  b.completeEarly || fs.all fun f => f.sum.isSome || leftOut f

/-- `delete_source`: the objects of the files that were copied go, only when `verify` passes for
all of them; None is a refusal. -/
def deleteSource (b : Broken) (deleting : Bool) (fs : List File) : Option (List File) :=
  if verifyOk b deleting (fs.filter (!leftOut ·)) then
    some (fs.map fun f => if leftOut f && !b.deleteLeftOut then f else { f with bucket := none })
  else none

/-- The copy, if any, is the listed object. -/
def CopyGood (f : File) : Prop := f.copy = none ∨ f.copy = some f.orig

/-- The checksum, if any, is the listed object's. -/
def SumGood (f : File) : Prop := f.sum = none ∨ f.sum = some f.orig

theorem step_orig (b : Broken) (f : File) (i : Input) : (step b f i).orig = f.orig := by
  cases i <;> simp only [step] <;> (try split) <;> (try split) <;> rfl

theorem sum_step (f : File) (h : SumGood f) (i : Input) : SumGood (step {} f i) := by
  cases i with
  | copy =>
    simp only [step]
    split
    · rename_i d _
      split
      · rename_i hd
        simp only [Bool.false_or, beq_iff_eq] at hd
        subst hd
        exact Or.inr rfl
      · exact h
    · exact h
  | write => exact h
  | put => exact h
  | remove => exact h
  | damage => exact h

theorem copy_step (f : File) (h : CopyGood f) (i : Input) (nd : ∀ c, i ≠ .damage c) :
    CopyGood (step {} f i) := by
  cases i with
  | copy =>
    simp only [step]
    split
    · split
      · rename_i hd
        simp only [Bool.false_or, beq_iff_eq] at hd
        subst hd
        exact Or.inr rfl
      · exact h
    · exact h
  | write => exact h
  | put => exact h
  | remove => exact h
  | damage c => exact absurd rfl (nd c)

theorem sum_run (f : File) (h : SumGood f) (inputs : List Input) : SumGood (run {} f inputs) := by
  induction inputs generalizing f with
  | nil => exact h
  | cons i rest ih => exact ih _ (sum_step f h i)

theorem copy_run (f : File) (h : CopyGood f) (inputs : List Input) (nd : ∀ c, .damage c ∉ inputs) :
    CopyGood (run {} f inputs) := by
  induction inputs generalizing f with
  | nil => exact h
  | cons i rest ih =>
    refine ih _ (copy_step f h i (fun c he => nd c (he ▸ List.mem_cons_self))) ?_
    intro c hc
    exact nd c (List.mem_cons_of_mem _ hc)

theorem readByte_good (f : File) (h : CopyGood f) (i : Nat) (c : Bool) (x : Nat)
    (r : readByte {} f i c = some x) : visible f i = some x := by
  have copied : f.copy.bind (·[i]?) = some x → f.orig[i]? = some x := by
    intro hc
    rcases h with hc0 | hc0 <;> simp [hc0] at hc
    exact hc
  have fetched : (if c = true then f.copy.bind (·[i]?) else
      match f.bucket with
      | some d => if (({} : Broken).readAny || d == f.orig) = true then d[i]? else f.copy.bind (·[i]?)
      | none => f.copy.bind (·[i]?)) = some x → f.orig[i]? = some x := by
    intro hr
    cases c
    · simp only [Bool.false_eq_true, ite_false] at hr
      cases hb : f.bucket with
      | none => simp only [hb] at hr; exact copied hr
      | some d =>
        simp only [hb] at hr
        by_cases he : d = f.orig
        · subst he; simpa using hr
        · simp only [Bool.false_or, beq_iff_eq, he, ite_false] at hr
          exact copied hr
    · exact copied (by simpa using hr)
  unfold readByte at r
  unfold visible
  rcases ho : f.over[i]? with _ | _ | y
  · simp only [ho] at r ⊢; exact fetched r
  · simp only [ho] at r ⊢; exact fetched r
  · simp only [ho] at r ⊢; exact r

/-- Claim 1: whatever happened to the bucket, whatever the copier did, and whichever source each
byte came from, a read answers the disk's writes over the listed object: never a byte of a
version the bucket got later, so never a mix of two versions. -/
theorem read_is_original_or_written (orig : List Nat) (inputs : List Input)
    (nd : ∀ c, .damage c ∉ inputs) (places : List (Nat × Bool)) (r : List Nat)
    (h : read {} (run {} (init orig) inputs) places = some r) :
    r.map some = places.map (fun p => visible (run {} (init orig) inputs) p.1) := by
  have good := copy_run (init orig) (Or.inl rfl) inputs nd
  generalize run {} (init orig) inputs = f at good h ⊢
  induction places generalizing r with
  | nil => simp only [read, Option.some.injEq] at h; subst h; rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    simp only [read] at h
    split at h
    · rename_i x xs hx hxs
      simp only [Option.some.injEq] at h
      subst h
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨(readByte_good f good i c x hx).symm, ih xs hxs⟩
    · cases h

theorem run_orig (f : File) (inputs : List Input) : (run {} f inputs).orig = f.orig := by
  induction inputs generalizing f with
  | nil => rfl
  | cons i rest ih => exact (ih _).trans (step_orig {} f i)

/-- Claim 2: when `verify` passes, every file's copy is its listed object, even if the store
damaged copies on the way: the checksum was taken from the listed object only. -/
theorem verify_means_copied (files : List (List Nat × List Input)) (deleting : Bool)
    (h : verifyOk {} deleting ((files.map fun p => run {} (init p.1) p.2).filter (!leftOut ·)) = true) :
    ∀ f ∈ files.map (fun p => run {} (init p.1) p.2), leftOut f = false → f.copy = some f.orig := by
  intro f hf kept
  have hv := List.all_eq_true.1 h f (List.mem_filter.2 ⟨hf, by simp [kept]⟩)
  obtain ⟨⟨orig, inputs⟩, _, rfl⟩ := List.mem_map.1 hf
  have hs := sum_run (init orig) (Or.inl rfl) inputs
  clear kept
  generalize run {} (init orig) inputs = g at hs hv ⊢
  revert hv
  rcases hs with hs | hs <;> simp only [hs]
  · intro hv; cases hv
  · split
    · rename_i h c he hc
      simp only [Option.some.injEq] at he
      subst he
      simp only [Bool.false_or, Bool.and_eq_true, beq_iff_eq]
      rintro ⟨rfl, _⟩
      exact hc
    · intro hv; cases hv

/-- Claim 2, the delete: it deletes only when every file's copy is its listed object, but for those
left out, and otherwise it refuses and leaves every object in place. -/
theorem delete_only_when_verified (files : List (List Nat × List Input)) (deleting : Bool)
    (after : List File)
    (h : deleteSource {} deleting (files.map fun p => run {} (init p.1) p.2) = some after) :
    ∀ f ∈ files.map (fun p => run {} (init p.1) p.2), leftOut f = false → f.copy = some f.orig := by
  unfold deleteSource at h
  split at h
  · rename_i hv
    exact verify_means_copied files deleting hv
  · cases h

/-- Claim 2, what is left out: its object stays as it is in the bucket. -/
theorem left_out_is_never_deleted (fs after : List File) (deleting : Bool)
    (h : deleteSource {} deleting fs = some after) : ∀ f ∈ fs, leftOut f = true → f ∈ after := by
  unfold deleteSource at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    intro f hf out
    exact List.mem_map.2 ⟨f, hf, by simp [out]⟩
  · cases h

/-- Claim 3: after a delete every byte of every file reads, from its copy or as the disk wrote it,
whatever source the read tries first: the disk no longer needs the bucket. -/
theorem after_delete_reads_everything (fs after : List File) (deleting : Bool)
    (h : deleteSource {} deleting fs = some after) (long : ∀ f ∈ fs, f.over.length = f.orig.length)
    (copied : ∀ f ∈ fs, leftOut f = false → f.copy = some f.orig) :
    ∀ g ∈ after, ∀ i < g.orig.length, ∀ c, readByte {} g i c = visible g i ∧
      (visible g i).isSome := by
  unfold deleteSource at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    intro g hg i hi c
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hg
    cases out : leftOut f with
    | true =>
      simp only [out, Bool.not_false, Bool.and_true, ite_true] at hi ⊢
      have hl : i < f.over.length := by rw [long f hf]; exact hi
      have all := (Bool.and_eq_true _ _ ▸ out).2
      have some_ := List.all_eq_true.1 all f.over[i] (List.getElem_mem hl)
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 some_
      have ho : f.over[i]? = some (some x) := by rw [List.getElem?_eq_getElem hl, hx]
      simp [readByte, visible, ho]
    | false =>
      simp only [out, Bool.false_and, Bool.false_eq_true, ite_false] at hi ⊢
      have hc := copied f hf out
      have ho : f.orig[i]? = some f.orig[i] := List.getElem?_eq_getElem hi
      unfold readByte visible
      split
      · simp
      · simp only [hc, Option.bind_some, ho]
        cases c <;> simp
  · cases h

/-- A file is copied whole or not at all, and keeps its size. -/
def Whole (f : File) : Prop :=
  ((f.sum = none ∧ f.copy = none) ∨ (f.sum = some f.orig ∧ f.copy = some f.orig)) ∧
    f.over.length = f.orig.length

theorem whole_step (f : File) (h : Whole f) (i : Input) (nd : ∀ c, i ≠ .damage c) :
    Whole (step {} f i) := by
  cases i with
  | copy =>
    simp only [step]
    split
    · split
      · rename_i hd
        simp only [Bool.false_or, beq_iff_eq] at hd
        subst hd
        exact ⟨.inr ⟨rfl, rfl⟩, h.2⟩
      · exact h
    · exact h
  | write i x => exact ⟨h.1, by simpa [step] using h.2⟩
  | put => exact h
  | remove => exact h
  | damage c => exact absurd rfl (nd c)

theorem whole_run (f : File) (h : Whole f) (inputs : List Input) (nd : ∀ c, .damage c ∉ inputs) :
    Whole (run {} f inputs) := by
  induction inputs generalizing f with
  | nil => exact h
  | cons i rest ih =>
    refine ih _ (whole_step f h i (fun c he => nd c (he ▸ List.mem_cons_self))) ?_
    intro c hc
    exact nd c (List.mem_cons_of_mem _ hc)

/-- What a complete import holds of a file: its copy, or every byte as the disk wrote it. -/
def Settled (f : File) : Prop := f.sum.isSome ∨ f.over.all (·.isSome) = true

theorem settled_step (f : File) (h : Settled f) (i : Input) : Settled (step {} f i) := by
  cases i with
  | copy =>
    simp only [step]
    split
    · split
      · exact .inl rfl
      · exact h
    · exact h
  | write i x =>
    rcases h with h | h
    · exact .inl h
    · refine .inr (List.all_eq_true.2 fun y hy => ?_)
      rcases List.mem_or_eq_of_mem_set hy with hy | hy
      · exact List.all_eq_true.1 h y hy
      · subst hy; rfl
  | put => exact h
  | remove => exact h
  | damage => exact h

theorem settled_run (f : File) (h : Settled f) (inputs : List Input) : Settled (run {} f inputs) := by
  induction inputs generalizing f with
  | nil => exact h
  | cons i rest ih => exact ih _ (settled_step f h i)

/-- Claim 4. `before` is what happened until the import was complete, `after` what happened since. -/
theorem complete_needs_no_bucket (files : List (List Nat × List Input))
    (done : complete {} (files.map fun p => run {} (init p.1) p.2) = true)
    (p : List Nat × List Input) (file : p ∈ files) (after : List Input)
    (nd : ∀ c, .damage c ∉ p.2 ∧ .damage c ∉ after) :
    let f := run {} (run {} (init p.1) p.2) after
    ∀ i < f.orig.length, ∀ c, readByte {} { f with bucket := none } i c = visible f i ∧
      (visible f i).isSome := by
  intro f i hi c
  have whole : Whole f := whole_run _ (whole_run _ ⟨.inl ⟨rfl, rfl⟩, by simp [init]⟩ _ fun c => (nd c).1) _
    fun c => (nd c).2
  have settled : Settled f := by
    refine settled_run _ ?_ after
    simp only [complete, Bool.false_or] at done
    have h := List.all_eq_true.1 done _ (List.mem_map.2 ⟨p, file, rfl⟩)
    simp only [leftOut, Bool.or_eq_true, Bool.and_eq_true] at h
    exact h.imp id And.right
  have ho : f.orig[i]? = some f.orig[i] := List.getElem?_eq_getElem hi
  rcases whole.1 with ⟨noSum, _⟩ | ⟨_, copied⟩
  · rcases settled with h | h
    · simp [noSum] at h
    · have hl : i < f.over.length := by rw [whole.2]; exact hi
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 h f.over[i] (List.getElem_mem hl))
      have written : f.over[i]? = some (some x) := by rw [List.getElem?_eq_getElem hl, hx]
      simp [readByte, visible, written]
  · unfold readByte visible
    dsimp only
    split
    · simp
    · simp only [copied, Option.bind_some, ho]
      cases c <;> simp

end FileSystem.Import
