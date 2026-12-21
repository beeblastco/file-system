import Byeol.Plain

/-!
The listing an import's create makes (`Import::list`, `make_disk`, `settled`): it lists the
bucket under the time and object caps, notes that it commits (`committing`), commits the
listing in batches, and notes that it is `listed`. A create asked again goes on from there.

A bucket is its keys. `Import.lean` has what happens to one file after this.
-/

namespace Byeol.Listing

structure Disk where
  /-- Keys committed into the disk. -/
  taken : List Plain.Key
  committing : Bool
  listed : Bool
  deriving Repr, DecidableEq

def new : Disk := { taken := [], committing := false, listed := false }

/-- How one create goes: the listing fails or is over a cap; the server stops after `batches`
keys were committed; or all of it goes through. -/
inductive Try where
  | failsToList
  | stopsAfter (keys : Nat)
  | goesThrough
  deriving Repr, DecidableEq

/-- What an import takes of a bucket: the keys no excluded prefix hides. -/
def wanted (exclude bucket : List Plain.Key) : List Plain.Key :=
  bucket.filter fun key => !Plain.hidden exclude key

/-- A create, and whether it answered success. `anyway` is the fault that lists again over a
listing that was partly taken in. -/
def create (exclude bucket : List Plain.Key) (d : Disk) (how : Try) (anyway : Bool := false) :
    Disk × Bool :=
  if d.listed then (d, true)
  else if d.committing && !anyway then (d, false)
  else match how with
    | .failsToList => (d, false)
    | .stopsAfter keys =>
      ({ d with taken := d.taken ++ (wanted exclude bucket).take keys, committing := true }, false)
    | .goesThrough =>
      ({ taken := d.taken ++ wanted exclude bucket, committing := true, listed := true }, true)

/-- Creates one after another, each with the bucket as it is then. -/
def creates (exclude : List Plain.Key) (d : Disk) (tries : List (List Plain.Key × Try)) : Disk :=
  tries.foldl (fun d t => (create exclude t.1 d t.2).1) d

/-- What every disk keeps true: nothing is in it before a listing is taken in, and one that is
listed holds what one listing of the bucket had, once. -/
def Good (exclude : List Plain.Key) (d : Disk) : Prop :=
  (d.committing = false → d.taken = [] ∧ d.listed = false) ∧
    (d.listed = true → ∃ bucket, d.taken = wanted exclude bucket)

theorem create_good (exclude bucket : List Plain.Key) (d : Disk) (how : Try)
    (h : Good exclude d) : Good exclude (create exclude bucket d how).1 := by
  obtain ⟨empty, whole⟩ := h
  unfold create
  split
  · exact ⟨empty, whole⟩
  · rename_i hl
    split
    · exact ⟨empty, whole⟩
    · rename_i hc
      have hc : d.committing = false := by simpa using hc
      cases how with
      | failsToList => exact ⟨empty, whole⟩
      | stopsAfter keys => exact ⟨by simp, fun e => absurd e (by simpa using hl)⟩
      | goesThrough => exact ⟨by simp, fun _ => ⟨bucket, by simp [(empty hc).1]⟩⟩

/-- A disk whose create said it was made holds exactly what one listing of the bucket had below
no excluded prefix, however many creates failed before. -/
theorem listed_is_whole (exclude : List Plain.Key) (tries : List (List Plain.Key × Try))
    (h : (creates exclude new tries).listed = true) :
    ∃ bucket, (creates exclude new tries).taken = wanted exclude bucket ∧
      ∀ key ∈ (creates exclude new tries).taken, Plain.hidden exclude key = false := by
  have good : Good exclude (creates exclude new tries) := by
    unfold creates
    have base : Good exclude new := ⟨fun _ => ⟨rfl, rfl⟩, fun e => by simp [new] at e⟩
    clear h
    generalize new = d at base
    induction tries generalizing d with
    | nil => exact base
    | cons t rest ih => exact ih _ (create_good exclude t.1 d t.2 base)
  obtain ⟨bucket, e⟩ := good.2 h
  refine ⟨bucket, e, ?_⟩
  intro key hk
  rw [e] at hk
  simpa using (List.mem_filter.1 hk).2

/-- However often the listing failed, the next create that gets through makes the disk. -/
theorem retry_goes_through (exclude bucket : List Plain.Key) (tries : List (List Plain.Key × Try))
    (h : ∀ t ∈ tries, t.2 = .failsToList) :
    (create exclude bucket (creates exclude new tries) .goesThrough).2 = true := by
  have : creates exclude new tries = new := by
    unfold creates
    induction tries with
    | nil => rfl
    | cons t rest ih =>
      simp only [List.foldl_cons, h t List.mem_cons_self]
      have : (create exclude t.1 new .failsToList).1 = new := by simp [create, new]
      rw [this]
      exact ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
  rw [this]
  simp [create, new]

end Byeol.Listing
