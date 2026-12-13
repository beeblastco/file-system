/-!
Appends across mounts (`Op::Append`, `log_ops` in `src/server/conn.rs`, `Item::Data` with
`append` in `src/client/`). A shared mount ships what it wrote with O_APPEND as an append: the
bytes and the file, no offset. The server takes commits one at a time under the disk lock and
puts an append at the end of the file as it is then, after the ops before it in the same
commit. A commit is `(mount, bytes)`; the list is the order the server took them in, any
interleaving of what the mounts sent.

Not modelled: positional writes and truncation mixed in, and the mount's own view of its
appends before they reach the server.
-/

namespace Byeol.Append

/-- The file after the server took `commits` in order, each at the end of the file then. -/
def serve {α : Type} (f : List α) (commits : List (Nat × List α)) : List α :=
  commits.foldl (fun file c => file ++ c.2) f

/-- Where commit `i` lands: after the file and every commit the server took before it. -/
def offset {α : Type} (f : List α) (commits : List (Nat × List α)) (i : Nat) : Nat :=
  f.length + ((commits.take i).map (fun c => c.2.length)).sum

theorem serve_eq {α : Type} (f : List α) (commits : List (Nat × List α)) :
    serve f commits = f ++ (commits.map Prod.snd).flatten := by
  induction commits generalizing f with
  | nil => simp [serve]
  | cons c rest ih =>
    simp only [serve, List.foldl_cons] at ih ⊢
    rw [ih]
    simp [List.append_assoc]

theorem flatten_length {α : Type} (commits : List (Nat × List α)) :
    ((commits.map Prod.snd).flatten).length = (commits.map (fun c => c.2.length)).sum := by
  induction commits with
  | nil => simp
  | cons c rest ih => simp [ih]

/-- Every commit lands whole at its offset: no append overwrites another. -/
theorem lands_whole {α : Type} (f : List α) (commits : List (Nat × List α)) (i : Nat)
    (h : i < commits.length) :
    ((serve f commits).drop (offset f commits i)).take (commits[i].2.length) = commits[i].2 := by
  have key : (commits.map Prod.snd).flatten = ((commits.take i).map Prod.snd).flatten ++
      (commits[i].2 ++ ((commits.drop (i + 1)).map Prod.snd).flatten) := by
    have whole : (commits.map Prod.snd).flatten =
        ((commits.take i ++ commits.drop i).map Prod.snd).flatten := by
      rw [List.take_append_drop]
    rw [whole, List.drop_eq_getElem_cons h]
    simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons]
  have at' : f.length + (List.map (fun c => c.2.length) (List.take i commits)).sum =
      (f ++ ((commits.take i).map Prod.snd).flatten).length := by
    rw [List.length_append, flatten_length]
  rw [serve_eq, offset, key, at', ← List.append_assoc, List.drop_left]
  simp

/-- Nothing is lost: the file grows by exactly what every commit appended. -/
theorem nothing_lost {α : Type} (f : List α) (commits : List (Nat × List α)) :
    (serve f commits).length = f.length + (commits.map (fun c => c.2.length)).sum := by
  rw [serve_eq, List.length_append, flatten_length]

/-- What the server did before: a mount wrote its bytes at the end of the file as it last saw
it, `seen`, as a positional write. -/
def writeAt {α : Type} (file : List α) (at' : Nat) (data : List α) : List α :=
  file.take at' ++ data ++ file.drop (at' + data.length)

def serveAt {α : Type} (f : List α) (commits : List (Nat × List α)) (seen : Nat) : List α :=
  commits.foldl (fun file c => writeAt file seen c.2) f

end Byeol.Append
