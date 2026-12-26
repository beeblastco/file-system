/-!
A disk's identity (`Birth` in `src/server/disk.rs`, `admit` in `src/server/conn.rs`): ids are used
again, identities are not. A mount keeps the identity it started with and says it when it comes
back. A write carries, only here, the disk it was made for.

A token names only the id. What keeps one of an earlier disk out is its stamp: a disk takes those issued
after its birth, and a create answers only once the clock is past it (`made` in `src/server/admin.rs`).
Time is in milliseconds, by one clock: a token stamped by a clock that is ahead is not covered (README,
A6).
-/

namespace FileSystem.Birth

structure State where
  /-- The identity of the disk that has the id now, None while there is none. -/
  disk : Option Nat := none
  /-- Identities drawn so far. The code draws 128 random bits; here none comes twice. -/
  next : Nat := 0
  /-- What the disk took: for which disk each write was made. -/
  took : List Nat := []
  now : Nat := 0
  /-- The lowest stamp the disk takes. -/
  tokensFrom : Nat := 0
  /-- Every token made so far: its stamp and, only here, the disk it was made for. -/
  tokens : List (Nat × Nat) := []
  /-- The tokens that opened the disk that has the id now. -/
  opened : List (Nat × Nat) := []
  deriving Repr, DecidableEq

inductive Input where
  | create
  | purge
  /-- A mount that started on disk `identity` comes back and sends a write it held. -/
  | comeBack (identity : Nat)
  | tick (ms : Nat)
  | mint
  | open_ (token : Nat × Nat)
  deriving Repr

def step (s : State) : Input → State
  | .create => match s.disk with
    | some _ => s
    | none => { s with disk := some s.next, next := s.next + 1, took := [], opened := [],
                       tokensFrom := s.now + 1, now := s.now + 1 }
  | .purge => { s with disk := none, took := [], opened := [] }
  | .comeBack identity =>
    if s.disk = some identity then { s with took := identity :: s.took } else s
  | .tick ms => { s with now := s.now + ms }
  | .mint => match s.disk with
    | some d => { s with tokens := (s.now, d) :: s.tokens }
    | none => s
  | .open_ token =>
    if token ∈ s.tokens ∧ s.disk.isSome ∧ s.tokensFrom ≤ token.1 then
      { s with opened := token :: s.opened }
    else s

def run (s : State) (inputs : List Input) : State := inputs.foldl step s

/-- The disk took only what was meant for it, and no identity is drawn again. -/
def Own (s : State) : Prop :=
  (∀ d, s.disk = some d → d < s.next) ∧ (∀ w ∈ s.took, s.disk = some w)

theorem step_own (s : State) (i : Input) (h : Own s) : Own (step s i) := by
  obtain ⟨old, own⟩ := h
  cases i with
  | create =>
    simp only [step]
    split
    · exact ⟨old, own⟩
    · exact ⟨fun d hd => by simp_all, by simp⟩
  | purge => exact ⟨by simp [step], by simp [step]⟩
  | comeBack identity =>
    simp only [step]
    split
    · rename_i same
      refine ⟨old, fun w hw => ?_⟩
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact same
      · exact own w hw
    · exact ⟨old, own⟩
  | tick ms => exact ⟨old, own⟩
  | mint => simp only [step]; split <;> exact ⟨old, own⟩
  | open_ token => simp only [step]; split <;> exact ⟨old, own⟩

theorem run_own (inputs : List Input) (s : State) (h : Own s) : Own (run s inputs) := by
  induction inputs generalizing s with
  | nil => exact h
  | cons i rest ih => exact ih _ (step_own s i h)

/-- `next` never goes back. -/
theorem step_next (s : State) (i : Input) : s.next ≤ (step s i).next := by
  cases i with
  | create => simp only [step]; split <;> simp
  | purge => simp [step]
  | comeBack identity => simp only [step]; split <;> simp
  | tick ms => simp [step]
  | mint => simp only [step]; split <;> simp
  | open_ token => simp only [step]; split <;> simp

/-- Tokens are stamped in the past and for disks that were, those of an earlier disk before the birth of
the one there is, and only its own opened it. -/
def Later (s : State) : Prop :=
  s.tokensFrom ≤ s.now ∧ (∀ t ∈ s.tokens, t.1 ≤ s.now) ∧
    (∀ d, s.disk = some d → ∀ t ∈ s.tokens, t.2 = d ∨ t.1 < s.tokensFrom) ∧
    ∀ t ∈ s.opened, s.disk = some t.2

theorem step_later (s : State) (i : Input) (h : Later s) : Later (step s i) := by
  obtain ⟨born, past, before, own⟩ := h
  cases i with
  | create =>
    simp only [step]
    split
    · exact ⟨born, past, before, own⟩
    · refine ⟨Nat.le_refl _, fun t ht => ?_, fun d _ t ht => .inr ?_, by simp⟩ <;>
        (have := past t ht; simp only; omega)
  | purge => exact ⟨born, past, by simp [step], by simp [step]⟩
  | comeBack identity => simp only [step]; split <;> exact ⟨born, past, before, own⟩
  | tick ms =>
    exact ⟨Nat.le_trans born (Nat.le_add_right _ _),
      fun t ht => Nat.le_trans (past t ht) (Nat.le_add_right _ _), before, own⟩
  | mint =>
    simp only [step]
    split
    · rename_i d hd
      refine ⟨born, fun t ht => ?_, fun e he t ht => ?_, own⟩ <;>
        simp only [List.mem_cons] at ht <;> rcases ht with rfl | ht
      · exact Nat.le_refl _
      · exact past t ht
      · rw [hd] at he; cases he; exact .inl rfl
      · exact before e he t ht
    · exact ⟨born, past, before, own⟩
  | open_ token =>
    simp only [step]
    split
    · rename_i ok
      refine ⟨born, past, before, fun t ht => ?_⟩
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 ok.2.1
        rcases before d hd _ ok.1 with same | early
        · rw [same]; exact hd
        · have := ok.2.2; omega
      · exact own t ht
    · exact ⟨born, past, before, own⟩

theorem run_later (inputs : List Input) (s : State) (h : Later s) : Later (run s inputs) := by
  induction inputs generalizing s with
  | nil => exact h
  | cons i rest ih => exact ih _ (step_later s i h)

end FileSystem.Birth
