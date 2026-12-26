/-!
Lazy loading of a mount's table (`src/client/shared.rs`, `src/client/table.rs`). A mount no
longer loads the whole tree when it starts: it fetches a directory's entries, with the nodes of
its children, when the directory is first used, and keeps what it holds current with pulls.

A key is a piece of the tree a mount can hold: an inode's attributes, or a directory's entries.
`S s k` is what key `k` holds on the server at seq `s`. The eager mount held every key at the
seq its table stands at (`seen`). The lazy mount holds some keys, and takes two kinds of answer:

- a fetch, computed by the server at seq `t`: the keys asked for, at `t`. The mount takes it
  only when `t` is not older than `seen` (the rule), and only fills keys it does not hold.
- a pull from `seen`, computed at `h`: every key that changed in `(seen, h]`, at `h`, except
  those it does not `send`: the entries of a directory the mount never listed, or too many for
  one answer. The mount updates the keys it holds and ignores the rest, and drops a key it holds
  that came without its value: it lists that directory again when it next needs it. Its table
  then stands at `h`.

`last` is the newest seq of any answer taken. Answers on one connection are computed in the
order they are sent, so a mount that takes them in that order (`Shared` holds the connection
while it takes an answer in) only ever takes a pull with `h ≥ last`.

A directory with many entries comes in pages, each at its own seq; `Listing` shows that pages
that all carry the same directory version are the directory at one seq.

Not modelled: the whole lease and delegations, where the table is ahead of the server. There a
fetch only fills what the table lacks (`fetch_keeps_what_it_holds`), and the table never changes
a directory it has not listed, nor a node it does not hold, so the server's copy of what it
fills is the mount's own.
-/

namespace FileSystem.Lazy

/-- What every key holds at every seq. -/
abbrev History (K V : Type) := Nat → K → V

structure Client (K V : Type) where
  seen : Nat
  last : Nat
  table : K → Option V

inductive Answer (K : Type) where
  | fetch (t : Nat) (keys : K → Bool)
  | pull (h : Nat) (named : K → Bool) (sent : K → Bool)

/-- A mount right after `Hello`: its table stands at the disk's seq then and holds nothing yet.
The root's node it fetches at mount is its first fetch. -/
def start {K V : Type} (s : Nat) : Client K V := { seen := s, last := s, table := fun _ => none }

/-- Takes one answer in. `checked` is the rule: a fetch older than `seen` is refused. -/
def take {K V : Type} (S : History K V) (checked : Bool) (c : Client K V) : Answer K → Client K V
  | .fetch t keys =>
    if checked && decide (t < c.seen) then c
    else
      { c with
        last := max c.last t
        table := fun k => match c.table k with
          | some v => some v
          | none => if keys k then some (S t k) else none }
  | .pull h named sent =>
    { seen := h
      last := max c.last h
      table := fun k => match c.table k with
        | some v => if named k then (if sent k then some (S h k) else none) else some v
        | none => none }

/-- What the server promises about an answer: a pull from `seen` names every key that changed
in `(seen, h]` (`Changes::since` keeps every touched inode). -/
def Sound {K V : Type} (S : History K V) (c : Client K V) : Answer K → Prop
  | .fetch _ _ => True
  | .pull h named _ => c.seen ≤ h ∧ ∀ k s, c.seen < s → s ≤ h → S s k ≠ S (s - 1) k → named k = true

def run {K V : Type} (S : History K V) (checked : Bool) : Client K V → List (Answer K) → Client K V
  | c, [] => c
  | c, a :: rest => run S checked (take S checked c a) rest

def AllSound {K V : Type} (S : History K V) (checked : Bool) : Client K V → List (Answer K) → Prop
  | _, [] => True
  | c, a :: rest => Sound S c a ∧ AllSound S checked (take S checked c a) rest

/-- Every key the mount holds is the server's at some seq between `seen` and `last`. -/
def Inv {K V : Type} (S : History K V) (c : Client K V) : Prop :=
  c.seen ≤ c.last ∧ ∀ k v, c.table k = some v → ∃ t, c.seen ≤ t ∧ t ≤ c.last ∧ v = S t k

/-- A key no seq in `(a, b]` changed holds the same at `b` as at `a`. -/
theorem steady {K V : Type} (S : History K V) (k : K) (a : Nat) :
    ∀ b, a ≤ b → (∀ s, a < s → s ≤ b → S s k = S (s - 1) k) → S b k = S a k := by
  intro b
  induction b with
  | zero => intro hab _; have : a = 0 := by omega
            subst this; rfl
  | succ b ih =>
    intro hab hs
    by_cases hb : a = b + 1
    · subst hb; rfl
    · have step := hs (b + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at step
      rw [step]
      exact ih (by omega) (fun s h1 h2 => hs s h1 (by omega))

/-- A key a sound pull does not name held still over `(seen, h]`. -/
theorem unnamed_steady {K V : Type} (S : History K V) (c : Client K V) (h : Nat) (named : K → Bool)
    (sent : K → Bool) (hs : Sound S c (.pull h named sent)) (k : K) (hk : named k = false) (t : Nat)
    (h1 : c.seen ≤ t) (h2 : t ≤ h) : S h k = S t k := by
  obtain ⟨_, cover⟩ := hs
  apply steady S k t h h2
  intro s a b
  apply Classical.byContradiction
  intro hne
  have := cover k s (by omega) b hne
  rw [hk] at this
  exact Bool.false_ne_true this

theorem take_inv {K V : Type} (S : History K V) (c : Client K V) (a : Answer K)
    (hi : Inv S c) (hs : Sound S c a) : Inv S (take S true c a) := by
  obtain ⟨hle, held⟩ := hi
  cases a with
  | fetch t keys =>
    by_cases old : t < c.seen
    · simp only [take, Bool.true_and, old, decide_true, ↓reduceIte]
      exact ⟨hle, held⟩
    · simp only [take, Bool.true_and, old, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨show c.seen ≤ max c.last t by omega, fun k v hk => ?_⟩
      show ∃ t', c.seen ≤ t' ∧ t' ≤ max c.last t ∧ v = S t' k
      cases hc : c.table k with
      | some w =>
        simp only [hc] at hk
        obtain ⟨t0, a1, a2, a3⟩ := held k w hc
        exact ⟨t0, a1, by omega, by injection hk with hk; rw [← hk]; exact a3⟩
      | none =>
        simp only [hc] at hk
        by_cases hkey : keys k = true
        · simp only [hkey, ↓reduceIte] at hk
          exact ⟨t, by omega, by omega, by injection hk with hk; exact hk.symm⟩
        · simp only [hkey, Bool.false_eq_true, ↓reduceIte] at hk
          exact absurd hk (by simp)
  | pull h named sent =>
    have hseen : c.seen ≤ h := hs.1
    refine ⟨show h ≤ max c.last h by omega, fun k v hk => ?_⟩
    show ∃ t', h ≤ t' ∧ t' ≤ max c.last h ∧ v = S t' k
    simp only [take] at hk
    cases hc : c.table k with
    | none => simp only [hc] at hk; exact absurd hk (by simp)
    | some w =>
      simp only [hc] at hk
      by_cases hn : named k = true
      · by_cases hd : sent k = true
        · simp only [hn, hd, ↓reduceIte] at hk
          exact ⟨h, Nat.le_refl h, by omega, by injection hk with hk; exact hk.symm⟩
        · simp only [hn, hd, Bool.false_eq_true, ↓reduceIte] at hk
          exact absurd hk (by simp)
      · have hn' : named k = false := by simpa using hn
        simp only [hn', Bool.false_eq_true, ↓reduceIte] at hk
        obtain ⟨t0, a1, a2, a3⟩ := held k w hc
        have hv : v = S t0 k := by injection hk with hk; rw [← hk]; exact a3
        by_cases later : h ≤ t0
        · exact ⟨t0, later, by omega, hv⟩
        · refine ⟨h, Nat.le_refl h, by omega, ?_⟩
          rw [hv, unnamed_steady S c h named sent hs k hn' t0 a1 (by omega)]

/-- After a pull computed once every answer taken before it was, the lazy table holds exactly
what the server held at the pull's seq, on every key it holds. -/
theorem pull_exact {K V : Type} (S : History K V) (c : Client K V) (h : Nat) (named : K → Bool)
    (sent : K → Bool) (hi : Inv S c) (hs : Sound S c (.pull h named sent)) (ordered : c.last ≤ h) :
    ∀ k v, (take S true c (.pull h named sent)).table k = some v → v = S h k := by
  intro k v hk
  simp only [take] at hk
  cases hc : c.table k with
  | none => simp only [hc] at hk; exact absurd hk (by simp)
  | some w =>
    simp only [hc] at hk
    by_cases hn : named k = true
    · by_cases hd : sent k = true
      · simp only [hn, hd, ↓reduceIte] at hk; injection hk with hk; exact hk.symm
      · simp only [hn, hd, Bool.false_eq_true, ↓reduceIte] at hk; exact absurd hk (by simp)
    · have hn' : named k = false := by simpa using hn
      simp only [hn', Bool.false_eq_true, ↓reduceIte] at hk
      obtain ⟨t0, a1, a2, a3⟩ := hi.2 k w hc
      injection hk with hk
      rw [← hk, a3, unnamed_steady S c h named sent hs k hn' t0 a1 (by omega)]

theorem start_inv {K V : Type} (S : History K V) (s : Nat) : Inv S (start s : Client K V) :=
  ⟨Nat.le_refl s, fun _ _ hk => by simp [start] at hk⟩

theorem run_inv {K V : Type} (S : History K V) :
    ∀ (answers : List (Answer K)) (c : Client K V),
      Inv S c → AllSound S true c answers → Inv S (run S true c answers)
  | [], _, hi, _ => hi
  | a :: rest, c, hi, ⟨h1, h2⟩ => run_inv S rest (take S true c a) (take_inv S c a hi h1) h2

/-- A fetch fills only keys the table lacks: what the table holds, a fetch never changes. -/
theorem fetch_keeps_what_it_holds {K V : Type} (S : History K V) (checked : Bool) (c : Client K V)
    (t : Nat) (keys : K → Bool) (k : K) (v : V) (hk : c.table k = some v) :
    (take S checked c (.fetch t keys)).table k = some v := by
  simp only [take]
  split
  · exact hk
  · simp only [hk]

/-! ### Pages of a listing -/

/-- `D s` is a directory's entries at seq `s`, `ver s` its version (the ctime the server stamps
on it with every change of its entries). Stamped: a change of the entries makes a newer version,
and versions never go back. -/
def Stamped (D : Nat → Nat → Option Nat) (ver : Nat → Nat) : Prop :=
  ∀ s, ver s ≤ ver (s + 1) ∧ (D (s + 1) ≠ D s → ver s < ver (s + 1))

/-- A listing put together from pages: each page is the seq it was read at and the names it
covers, and each name is read from the first page that covers it. -/
def assemble (D : Nat → Nat → Option Nat) (pages : List (Nat × (Nat → Bool))) (n : Nat) : Option Nat :=
  match pages.find? (fun p => p.2 n) with
  | some p => D p.1 n
  | none => none

theorem same_version_same_entries (D : Nat → Nat → Option Nat) (ver : Nat → Nat)
    (hs : Stamped D ver) (t0 : Nat) : ∀ t, t0 ≤ t → ver t = ver t0 → D t = D t0 := by
  intro t
  induction t with
  | zero => intro h _; have : t0 = 0 := by omega
            subst this; rfl
  | succ t ih =>
    intro h hv
    by_cases he : t0 = t + 1
    · subst he; rfl
    · have mono : ∀ a b, a ≤ b → ver a ≤ ver b := by
        intro a b hab
        induction b with
        | zero => have : a = 0 := by omega
                  subst this; exact Nat.le_refl _
        | succ b ihb =>
          by_cases hab' : a = b + 1
          · subst hab'; exact Nat.le_refl _
          · exact Nat.le_trans (ihb (by omega)) (hs b).1
      have v1 : ver t0 ≤ ver t := mono t0 t (by omega)
      have v2 : ver t ≤ ver (t + 1) := (hs t).1
      have vt : ver t = ver t0 := by omega
      have dt := ih (by omega) vt
      apply Classical.byContradiction
      intro hne
      have : D (t + 1) ≠ D t := by rw [dt]; exact hne
      have := (hs t).2 this
      omega

/-- Pages that all carry the version of the first page, read at or after it, put together the
directory exactly as it was at the first page's seq. -/
theorem listing_one_seq (D : Nat → Nat → Option Nat) (ver : Nat → Nat) (hs : Stamped D ver)
    (t0 : Nat) (pages : List (Nat × (Nat → Bool)))
    (agree : ∀ p ∈ pages, t0 ≤ p.1 ∧ ver p.1 = ver t0)
    (covered : ∀ n, ∃ p ∈ pages, p.2 n = true) :
    ∀ n, assemble D pages n = D t0 n := by
  intro n
  unfold assemble
  cases hf : pages.find? (fun p => p.2 n) with
  | none =>
    obtain ⟨p, hp, hn⟩ := covered n
    have := List.find?_eq_none.1 hf p hp
    simp [hn] at this
  | some p =>
    have hp := List.mem_of_find?_eq_some hf
    obtain ⟨a1, a2⟩ := agree p hp
    simp only
    rw [same_version_same_entries D ver hs t0 p.1 a1 a2]

end FileSystem.Lazy
