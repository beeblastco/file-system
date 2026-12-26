/-!
File locks across mounts (`Locks` in `src/server/locks.rs`). A lock is held by an owner of one
mount (`client`, `owner`) on bytes `start` to `stop`, for reading or writing. The server grants
a lock only when no lock of another owner overlaps it with either one writing; the owner's own
locks there are cut away first, as fcntl replaces them. A mount's locks go when it says goodbye,
and `grace` after it left otherwise; a mount that comes back in time keeps them. A lock that
waits (F_SETLKW, in the mount's `setlk`) asks again until it is granted, or is cancelled when
its process gets a signal; a cancelled waiter asks no more.

`request` is what the server does with a mount's call before that: a read-only mount takes no
write lock, and a lock that would leave the mount or the disk with more than the caps is refused.

Not modelled: the data a lock makes the mount ship and pull, flock's whole-file locks (the code
takes them as locks on every byte), the pid reported to F_GETLK.
-/

namespace FileSystem.Locks

def grace : Nat := 5

structure Lock where
  client : Nat
  owner : Nat
  start : Nat
  stop : Nat
  write : Bool
  deriving DecidableEq, Repr

def same (a b : Lock) : Bool := a.client == b.client && a.owner == b.owner

def overlap (a b : Lock) : Bool := a.start ≤ b.stop && b.start ≤ a.stop

/-- Two locks of different owners that overlap, one of them writing. -/
def conflicts (a b : Lock) : Bool := !same a b && overlap a b && (a.write || b.write)

structure State where
  held : List Lock
  /-- Mounts whose last connection ended without a goodbye, and when. -/
  left : List (Nat × Nat)
  /-- Locks that wait, by waiter: each asks again until granted or cancelled. -/
  waiting : List (Nat × Lock)

/-- Locks of mounts gone for the grace go. -/
def expire (s : State) (now : Nat) : State :=
  { s with held := s.held.filter (fun l => !s.left.any (fun p => p.1 == l.client && p.2 + grace ≤ now)) }

/-- What stays of an owner's lock `l` when the same owner sets `req`: the parts outside it. -/
def cut (req l : Lock) : List Lock :=
  if same l req && overlap l req then
    (if l.start < req.start then [{ l with stop := req.start - 1 }] else []) ++
      (if req.stop < l.stop then [{ l with start := req.stop + 1 }] else [])
  else [l]

inductive Input where
  | set (l : Lock) (unlock : Bool) (now : Nat)
  | leave (client : Nat) (clean : Bool) (now : Nat)
  | join (client : Nat)
  /-- Waiter `w` starts waiting for `l`. -/
  | wait (w : Nat) (l : Lock)
  /-- Waiter `w` asks again. -/
  | retry (w : Nat) (now : Nat)
  /-- Waiter `w`'s process got a signal: it answers EINTR and stops asking. -/
  | cancel (w : Nat)

/-- Sets `l`, or with `unlock` drops it, when no lock of another owner stands in the way. -/
def setLock (s : State) (l : Lock) (unlock : Bool) (now : Nat) : State :=
  let e := expire s now
  if !unlock && e.held.any (conflicts l) then e
  else { e with held := e.held.flatMap (cut l) ++ (if unlock then [] else [l]) }

def step (s : State) : Input → State
  | .set l unlock now => setLock s l unlock now
  | .leave c clean now =>
    if clean then { s with held := s.held.filter (·.client != c), left := s.left.filter (·.1 != c) }
    else { s with left := (c, now) :: s.left.filter (·.1 != c) }
  | .join c => { s with left := s.left.filter (·.1 != c) }
  | .wait w l => { s with waiting := (w, l) :: s.waiting }
  | .retry w now =>
    match s.waiting.find? (·.1 == w) with
    | none => s
    | some (_, l) =>
      if (expire s now).held.any (conflicts l) then setLock s l false now
      else { setLock s l false now with waiting := s.waiting.filter (·.1 != w) }
  | .cancel w => { s with waiting := s.waiting.filter (·.1 != w) }

def run (s : State) (inputs : List Input) : State := inputs.foldl step s

/-- How many locks a mount holds. -/
def countOf (s : State) (client : Nat) : Nat := (s.held.filter (·.client == client)).length

/-- A mount's call to set or drop `l`: `maxClient` and `maxDisk` cap the locks held after it,
unless it leaves no more than there were. -/
def request (maxClient maxDisk : Nat) (readOnly : Bool) (s : State) (l : Lock) (unlock : Bool)
    (now : Nat) : State :=
  if readOnly && l.write && !unlock then s
  else
    let before := expire s now
    let after := setLock s l unlock now
    if before.held.length < after.held.length &&
        (decide (maxClient < countOf after l.client) || decide (maxDisk < after.held.length))
    then before else after

/-- No two locks held conflict. -/
def Exclusive (s : State) : Prop := ∀ a ∈ s.held, ∀ b ∈ s.held, conflicts a b = false

theorem conflicts_comm (a b : Lock) : conflicts a b = conflicts b a := by
  unfold conflicts same overlap
  cases a; cases b
  simp only [Bool.and_comm, Bool.or_comm, beq_iff_eq, eq_comm (a := (_ : Nat))]
  grind

/-- `p` is a part of `l`: same owner and mode, inside its bytes. -/
def Within (p l : Lock) : Prop :=
  p.client = l.client ∧ p.owner = l.owner ∧ p.write = l.write ∧ l.start ≤ p.start ∧ p.stop ≤ l.stop

theorem conflicts_within (a a' b b' : Lock) (ha : Within a' a) (hb : Within b' b)
    (h : conflicts a' b' = true) : conflicts a b = true := by
  obtain ⟨c1, o1, w1, s1, e1⟩ := ha
  obtain ⟨c2, o2, w2, s2, e2⟩ := hb
  unfold conflicts same overlap at *
  grind

theorem cut_within (req l p : Lock) (h : p ∈ cut req l) : Within p l := by
  unfold cut at h
  unfold Within
  split at h
  · rename_i hs
    unfold same overlap at hs
    grind
  · simp only [List.mem_singleton] at h; subst h
    exact ⟨rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩

/-- A part of a lock of another owner than `req`'s is the lock itself. -/
theorem cut_other (req l p : Lock) (h : p ∈ cut req l) (hs : same l req = false) : p = l := by
  unfold cut at h
  simp [hs] at h
  exact h

theorem cut_same (req l p : Lock) (h : p ∈ cut req l) : same p l = true := by
  obtain ⟨c, o, -⟩ := cut_within req l p h
  simp [same, c, o]

theorem expire_sub (s : State) (now : Nat) : ∀ l ∈ (expire s now).held, l ∈ s.held := by
  intro l hl
  exact (List.mem_filter.mp hl).1

theorem same_no_conflict (a b : Lock) (h : same a b = true) : conflicts a b = false := by
  simp [conflicts, h]

/-- Setting or dropping a lock keeps the locks held exclusive. -/
theorem setLock_exclusive (s : State) (l : Lock) (unlock : Bool) (now : Nat) (h : Exclusive s) :
    Exclusive (setLock s l unlock now) := by
    have he : Exclusive (expire s now) := fun a ha b hb =>
      h a (expire_sub s now a ha) b (expire_sub s now b hb)
    have pieces : ∀ a ∈ (expire s now).held.flatMap (cut l),
        ∀ b ∈ (expire s now).held.flatMap (cut l), conflicts a b = false := by
      intro a ha b hb
      obtain ⟨x, hx, ax⟩ := List.mem_flatMap.mp ha
      obtain ⟨y, hy, bx⟩ := List.mem_flatMap.mp hb
      cases hc : conflicts a b
      · rfl
      · have := conflicts_within x a y b (cut_within l x a ax) (cut_within l y b bx) hc
        rw [he x hx y hy] at this
        exact absurd this (by simp)
    simp only [setLock]
    split
    · exact he
    · rename_i hfree
      intro a ha b hb
      simp only [List.mem_append] at ha hb
      have fresh : ∀ x ∈ (expire s now).held.flatMap (cut l), unlock = false →
          conflicts x l = false := by
        intro x hx hu
        obtain ⟨y, hy, xy⟩ := List.mem_flatMap.mp hx
        cases hsame : same y l
        · rw [cut_other l y x xy hsame, conflicts_comm]
          simp only [hu, Bool.not_false, Bool.true_and, Bool.not_eq_true, List.any_eq_false] at hfree
          simpa using hfree y hy
        · have hxl : same x l = true := by
            have := cut_same l y x xy
            simp [same] at this hsame ⊢
            omega
          exact same_no_conflict x l hxl
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact pieces a ha b hb
      · cases unlock <;> simp at hb
        subst hb; exact fresh a ha rfl
      · cases unlock <;> simp at ha
        subst ha; rw [conflicts_comm]; exact fresh b hb rfl
      · cases unlock <;> simp at ha hb
        rw [ha, hb]; exact same_no_conflict l l (by simp [same])

/-- Every step keeps the locks held exclusive. -/
theorem step_exclusive (s : State) (i : Input) (h : Exclusive s) : Exclusive (step s i) := by
  cases i with
  | set l unlock now => exact setLock_exclusive s l unlock now h
  | leave c clean now =>
    simp only [step]
    split
    · intro a ha b hb
      exact h a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1
    · exact h
  | join c => exact h
  | wait w l => exact h
  | retry w now =>
    simp only [step]
    split
    · exact h
    · split
      · exact setLock_exclusive s _ false now h
      · exact setLock_exclusive s _ false now h
  | cancel w => exact h

/-- Whatever mounts lock, unlock, leave and come back, no two locks of different owners that
overlap are held with one of them writing. -/
theorem run_exclusive (s : State) (inputs : List Input) (h : Exclusive s) :
    Exclusive (run s inputs) := by
  induction inputs generalizing s with
  | nil => exact h
  | cons i rest ih => exact ih (step s i) (step_exclusive s i h)

/-- The caps and the read-only rule leave the locks held exclusive. -/
theorem request_exclusive (maxClient maxDisk : Nat) (readOnly : Bool) (s : State) (l : Lock)
    (unlock : Bool) (now : Nat) (h : Exclusive s) :
    Exclusive (request maxClient maxDisk readOnly s l unlock now) := by
  unfold request
  split
  · exact h
  · simp only
    split
    · exact fun a ha b hb => h a (expire_sub s now a ha) b (expire_sub s now b hb)
    · exact setLock_exclusive s l unlock now h

/-- A disk never holds more locks than its cap, and a call that adds one leaves its mount within
the mount's. -/
theorem request_capped (maxClient maxDisk : Nat) (readOnly : Bool) (s : State) (l : Lock)
    (unlock : Bool) (now : Nat) (h : s.held.length ≤ maxDisk) :
    let after := request maxClient maxDisk readOnly s l unlock now
    after.held.length ≤ maxDisk ∧
      (s.held.length < after.held.length → countOf after l.client ≤ maxClient) := by
  have he : (expire s now).held.length ≤ s.held.length := List.length_filter_le _ _
  unfold request
  simp only
  split
  · exact ⟨h, fun e => absurd e (Nat.lt_irrefl _)⟩
  · split
    · exact ⟨by omega, fun e => by omega⟩
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, not_and, not_or,
        Nat.not_lt] at hc
      by_cases grows : (expire s now).held.length < (setLock s l unlock now).held.length
      · exact ⟨(hc grows).2, fun _ => (hc grows).1⟩
      · exact ⟨by omega, fun e => by omega⟩

/-- A read-only mount's call for a write lock changes nothing. -/
theorem read_only_takes_no_write_lock (maxClient maxDisk : Nat) (s : State) (l : Lock) (now : Nat)
    (hw : l.write = true) : request maxClient maxDisk true s l false now = s := by
  simp [request, hw]

/-- The locks of a mount that left without a goodbye at `t` hold nothing from `t + grace` on. -/
theorem departed_locks_go (s : State) (c t now : Nat) (hl : (c, t) ∈ s.left)
    (hn : t + grace ≤ now) : ∀ l ∈ (expire s now).held, l.client ≠ c := by
  intro l hl' hc
  have := (List.mem_filter.mp hl').2
  simp only [Bool.not_eq_true', List.any_eq_false] at this
  have := this (c, t) hl
  simp [hc, hn] at this

/-- Whatever happens after waiter `w` is cancelled, as long as `w` does not wait again, `w` is
not waiting. -/
theorem cancelled_stays_out (s : State) (w : Nat) (inputs : List Input)
    (h : ∀ i ∈ inputs, ∀ l, i ≠ .wait w l) :
    ∀ x ∈ (run (step s (.cancel w)) inputs).waiting, x.1 ≠ w := by
  have base : ∀ x ∈ (step s (.cancel w)).waiting, x.1 ≠ w := by
    intro x hx
    simp only [step, List.mem_filter, bne_iff_ne] at hx
    exact hx.2
  generalize step s (.cancel w) = t at base
  induction inputs generalizing t with
  | nil => exact base
  | cons i rest ih =>
    apply ih (fun j hj => h j (List.mem_cons_of_mem i hj)) (step t i)
    intro x hx
    cases i with
    | set l unlock now =>
      simp only [step, setLock] at hx
      split at hx <;> exact base x hx
    | leave c clean now =>
      simp only [step] at hx
      split at hx <;> exact base x hx
    | join c => exact base x hx
    | wait v l =>
      simp only [step, List.mem_cons] at hx
      rcases hx with hx | hx
      · subst hx
        intro hv
        exact h (.wait v l) (List.mem_cons_self ..) l (by simp only at hv; rw [hv])
      · exact base x hx
    | retry v now =>
      simp only [step] at hx
      split at hx
      · exact base x hx
      · split at hx
        · simp only [setLock] at hx
          split at hx <;> exact base x hx
        · exact base x (List.mem_filter.mp hx).1
    | cancel v =>
      simp only [step, List.mem_filter] at hx
      exact base x hx.1

/-- A retry of a waiter that is not waiting changes nothing. -/
theorem retry_not_waiting (s : State) (w now : Nat) (h : ∀ x ∈ s.waiting, x.1 ≠ w) :
    step s (.retry w now) = s := by
  have : s.waiting.find? (·.1 == w) = none := by
    rw [List.find?_eq_none]
    intro x hx
    simpa using h x hx
  simp only [step, this]

end FileSystem.Locks
