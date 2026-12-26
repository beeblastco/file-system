import FileSystem.Plain

/-!
The first listing of a disk over a bucket (`Import::list`, `Plain::list_first`, `make_disk`,
`settled`, `Disk::ready`): a create lists the bucket under the time and object caps, commits the
listing in batches, and notes that the disk is `listed`. A create asked again goes on from there: an
import empties what a listing cut short had left and starts over, a plain disk takes in what is
missing. Until it is listed nobody sees or changes the files.

A bucket is its keys. `Import.lean` has what happens to one file after this.
-/

namespace FileSystem.Listing

structure Disk where
  /-- Keys committed into the disk. -/
  taken : List Plain.Key
  committing : Bool
  listed : Bool
  deriving Repr, DecidableEq

def new : Disk := { taken := [], committing := false, listed := false }

/-- How one create goes: the listing fails or is over a cap; the server stops after `keys` keys were
committed; or all of it goes through. -/
inductive Try where
  | failsToList
  | stopsAfter (keys : Nat)
  | goesThrough
  deriving Repr, DecidableEq

/-- What an import takes of a bucket: the keys no excluded prefix hides. The empty key is the object
`prefix/`, which is the root of the disk itself; `root` is the fault that takes it for a file. -/
def wanted (exclude bucket : List Plain.Key) (root : Bool := false) : List Plain.Key :=
  bucket.filter fun key => (root || !key.isEmpty) && !Plain.hidden exclude key

/-- A create, and whether it answered success. `anyway` is the fault that lists again on top of a
listing that was partly taken in, `root` the one of `wanted`. -/
def create (exclude bucket : List Plain.Key) (d : Disk) (how : Try) (anyway : Bool := false)
    (root : Bool := false) : Disk × Bool :=
  let left := if anyway then d.taken else []
  if d.listed then (d, true)
  else match how with
    | .failsToList => ({ d with taken := left }, false)
    | .stopsAfter keys =>
      ({ d with taken := left ++ (wanted exclude bucket root).take keys, committing := true }, false)
    | .goesThrough =>
      ({ taken := left ++ wanted exclude bucket root, committing := true, listed := true }, true)

/-- What a mount, a file call or a checkpoint gets of the disk. -/
def served (d : Disk) : Option (List Plain.Key) := if d.listed then some d.taken else none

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
  by_cases hl : d.listed = true
  · simpa [hl] using ⟨empty, whole⟩
  · cases how with
    | failsToList => exact ⟨by simp [hl], by simp [hl]⟩
    | stopsAfter keys => exact ⟨by simp [hl], by simp [hl]⟩
    | goesThrough => exact ⟨by simp [hl], fun _ => ⟨bucket, by simp [hl]⟩⟩

theorem creates_good (exclude : List Plain.Key) (tries : List (List Plain.Key × Try)) (d : Disk)
    (h : Good exclude d) : Good exclude (creates exclude d tries) := by
  unfold creates
  induction tries generalizing d with
  | nil => exact h
  | cons t rest ih => exact ih _ (create_good exclude t.1 d t.2 h)

theorem new_good (exclude : List Plain.Key) : Good exclude new :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun e => by simp [new] at e⟩

/-- A disk whose create said it was made holds exactly what one listing of the bucket had below
no excluded prefix, without the root object, however many creates failed before. -/
theorem listed_is_whole (exclude : List Plain.Key) (tries : List (List Plain.Key × Try))
    (h : (creates exclude new tries).listed = true) :
    ∃ bucket, (creates exclude new tries).taken = wanted exclude bucket ∧
      ∀ key ∈ (creates exclude new tries).taken, key ≠ [] ∧ Plain.hidden exclude key = false := by
  have good := creates_good exclude tries new (new_good exclude)
  obtain ⟨bucket, e⟩ := good.2 h
  refine ⟨bucket, e, ?_⟩
  intro key hk
  rw [e] at hk
  simpa using (List.mem_filter.1 hk).2

/-- Whatever anyone gets of a disk is one whole listing of its bucket: never nothing, never half. -/
theorem served_is_whole (exclude : List Plain.Key) (tries : List (List Plain.Key × Try))
    (seen : List Plain.Key) (h : served (creates exclude new tries) = some seen) :
    ∃ bucket, seen = wanted exclude bucket := by
  unfold served at h
  split at h
  · rename_i listed
    obtain ⟨bucket, e, _⟩ := listed_is_whole exclude tries listed
    exact ⟨bucket, by simpa [← e] using h.symm⟩
  · simp at h

/-- However often the listing failed or was cut short, the next create that gets through makes the
disk. -/
theorem retry_goes_through (exclude bucket : List Plain.Key)
    (tries : List (List Plain.Key × Try)) :
    (create exclude bucket (creates exclude new tries) .goesThrough).2 = true := by
  simp only [create]
  by_cases h : (creates exclude new tries).listed = true <;> simp [h]

end FileSystem.Listing
