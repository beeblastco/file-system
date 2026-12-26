/-!
Mount tokens and the life of one connection (`src/proto.rs` `verify_token`, `src/server/conn.rs`
`admit`, `greet`, `talk`, `token_deadline`, `revoked`). Time is in milliseconds, but `exp`, which is in
whole seconds as in every JWT.

A token is admitted when its signature checks, it has not expired (`exp < now / 1000` refuses), it was
not issued more than `AHEAD` from now, which would let it outlive a revocation, its audience is
`mount`, and the disk has not revoked it (`iat < before` refuses). `before` stands for the latest of the
three cuts that count for a token: the disk's birth, its revocation, and that of the token's session.
A live connection answers requests until 5 s after `exp`, or 5 s after a revocation that covers its
token reached it.
Signatures are assumed unforgeable: a forged token is the input `sigOk := false`.

Abstraction: `token_deadline` turns `exp` into a monotonic `Instant` at hello time; the model
keeps one clock for both, so a wall clock that jumps is not modelled (README, A6).
-/

namespace FileSystem.Token

def GRACE : Nat := 5000
def AHEAD : Nat := 60000

inductive Aud where
  | mount
  | files
  deriving DecidableEq, Repr

structure Claims where
  aud : Aud
  /-- In seconds. -/
  exp : Nat
  iat : Nat
  write : Bool
  deriving DecidableEq, Repr

/-- `revoked` in conn.rs: tokens issued before the cut are refused. `orEqual` is the fault
`iat <= before`, kept here so the controls can name it. -/
def revoked (iat before : Nat) (orEqual : Bool := false) : Bool :=
  if orEqual then iat ≤ before else iat < before

/-- `admit` at hello: 0 when the connection gets in, else the errno it is refused with. -/
def admit (sigOk : Bool) (c : Claims) (now before : Nat) (orEqual : Bool := false) : Nat :=
  if !sigOk || decide (c.exp < now / 1000) || decide (now + AHEAD < c.iat) || c.aud != .mount then 13
  else if revoked c.iat before orEqual then 13
  else 0

inductive Kind where
  | read
  | commit
  deriving DecidableEq, Repr

/-- One connection. `revokedAt` is ghost: when a revocation covering its token reached it. -/
structure Conn where
  claims : Claims
  now : Nat
  before : Nat
  endsAt : Nat
  closed : Bool
  revokedAt : Option Nat
  served : List (Kind × Nat)
  deriving Repr

inductive Input where
  | wait (ms : Nat)
  | revoke (before : Nat)
  | request (k : Kind)
  deriving Repr

/-- A connection admitted at `now`: it ends `GRACE` after `exp` (`token_deadline`). -/
def open_ (c : Claims) (now before : Nat) : Conn :=
  { claims := c, now := now, before := before, endsAt := c.exp * 1000 + GRACE, closed := false,
    revokedAt := none, served := [] }

def step (s : Conn) : Input → Conn
  | .wait d => { s with now := s.now + d }
  | .revoke b =>
    let before := max s.before b
    if revoked s.claims.iat before then
      { s with before := before, endsAt := min s.endsAt (s.now + GRACE),
               revokedAt := s.revokedAt.orElse (fun _ => some s.now) }
    else { s with before := before }
  | .request k =>
    if s.closed || !decide (s.now < s.endsAt) then { s with closed := true }
    else if k == .commit && !s.claims.write then s
    else { s with served := s.served ++ [(k, s.now)] }

def run (s : Conn) (inputs : List Input) : Conn := inputs.foldl step s

/-- What every connection keeps true. -/
def Inv (s : Conn) : Prop :=
  s.endsAt ≤ s.claims.exp * 1000 + GRACE ∧
  (∀ r, s.revokedAt = some r → s.endsAt ≤ r + GRACE ∧ r ≤ s.now) ∧
  (∀ k t, (k, t) ∈ s.served → t ≤ s.now ∧ t < s.claims.exp * 1000 + GRACE ∧
    (k = .commit → s.claims.write = true) ∧ ∀ r, s.revokedAt = some r → t < r + GRACE)

theorem inv_open (c : Claims) (now before : Nat) : Inv (open_ c now before) :=
  ⟨Nat.le_refl _, ⟨fun r h => by simp [open_] at h, fun k t h => by simp [open_] at h⟩⟩

theorem inv_step {s : Conn} (h : Inv s) (i : Input) : Inv (step s i) := by
  obtain ⟨h1, h2, h3⟩ := h
  cases i with
  | wait d =>
    refine ⟨h1, fun r hr => ?_, fun k t ht => ?_⟩
    · obtain ⟨a, b⟩ := h2 r hr
      exact ⟨a, by simp only [step]; omega⟩
    · obtain ⟨a, b, c, e⟩ := h3 k t ht
      exact ⟨by simp only [step]; omega, b, c, e⟩
  | revoke b =>
    simp only [step]
    split
    · refine ⟨?_, ?_, ?_⟩
      · simp only; omega
      · intro r hr
        simp only at hr ⊢
        cases ho : s.revokedAt with
        | none =>
          rw [ho] at hr
          simp only [Option.orElse, Option.some.injEq] at hr
          rw [← hr]; exact ⟨Nat.min_le_right _ _, Nat.le_refl _⟩
        | some r0 =>
          rw [ho] at hr
          simp only [Option.orElse, Option.some.injEq] at hr
          rw [← hr]
          obtain ⟨a, b⟩ := h2 r0 ho
          exact ⟨Nat.le_trans (Nat.min_le_left _ _) a, b⟩
      · intro k t ht
        simp only at ht ⊢
        obtain ⟨a, b, c, e⟩ := h3 k t ht
        refine ⟨a, b, c, fun r hr => ?_⟩
        cases ho : s.revokedAt with
        | none =>
          rw [ho] at hr
          simp only [Option.orElse, Option.some.injEq] at hr
          rw [← hr]; unfold GRACE; omega
        | some r0 =>
          rw [ho] at hr
          simp only [Option.orElse, Option.some.injEq] at hr
          rw [← hr]; exact e r0 ho
    · exact ⟨h1, h2, h3⟩
  | request k =>
    simp only [step]
    split
    · exact ⟨h1, h2, h3⟩
    · split
      · exact ⟨h1, h2, h3⟩
      · rename_i hopen hkind
        refine ⟨h1, h2, ?_⟩
        intro k' t ht
        simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at ht
        rcases ht with ht | ⟨e1, e2⟩
        · exact h3 k' t ht
        · subst e1; subst e2
          have hlt : s.now < s.endsAt := by simp at hopen; omega
          refine ⟨Nat.le_refl _, show s.now < s.claims.exp * 1000 + GRACE by omega, ?_, fun r hr => ?_⟩
          · intro e; subst e; simpa using hkind
          · obtain ⟨a, _⟩ := h2 r hr; omega

theorem inv_run {s : Conn} (h : Inv s) (inputs : List Input) : Inv (run s inputs) := by
  induction inputs generalizing s with
  | nil => exact h
  | cons i rest ih => exact ih (inv_step h i)

/-- A connection gets in only with a mount token that is signed, unexpired, not from the future
and not revoked. -/
theorem admitted_valid {sigOk : Bool} {c : Claims} {now before : Nat}
    (h : admit sigOk c now before = 0) :
    sigOk = true ∧ c.aud = .mount ∧ now / 1000 ≤ c.exp ∧ before ≤ c.iat ∧ c.iat ≤ now + AHEAD := by
  unfold admit at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · cases h
    · rename_i h2
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, bne_iff_ne, ne_eq,
        not_or, Decidable.not_not, Bool.not_eq_false] at h1
      simp only [revoked, Bool.false_eq_true, ite_false, decide_eq_true_eq, Nat.not_lt] at h2
      obtain ⟨⟨⟨a, b⟩, f⟩, c⟩ := h1
      exact ⟨a, c, by omega, h2, by omega⟩

/-- A revocation at `now` ends every token issued so far: one that still gets in after a cut at
`now + AHEAD + 1` was issued after the cut was made. -/
theorem cut_ends_all_issued {sigOk : Bool} {c : Claims} {cutAt now before : Nat}
    (cut : cutAt + AHEAD < before) (h : admit sigOk c now before = 0) : cutAt < now := by
  obtain ⟨_, _, _, after, soon⟩ := admitted_valid h
  omega

/-- A signed mount token that has not expired and was issued at or after the cut gets in. -/
theorem valid_admitted {c : Claims} {now before : Nat} (aud : c.aud = .mount) (fresh : now / 1000 ≤ c.exp)
    (after : before ≤ c.iat) (soon : c.iat ≤ now + AHEAD) : admit true c now before = 0 := by
  unfold admit revoked
  simp [aud, Nat.not_lt.2 fresh, Nat.not_lt.2 after, Nat.not_lt.2 soon]

/-- Every request a connection answers comes before 5 s after `exp`, and before 5 s after a
revocation of its token reached it; it commits only with a write token. -/
theorem served_within_grace (c : Claims) (now before : Nat) (inputs : List Input) :
    let s := run (open_ c now before) inputs
    ∀ k t, (k, t) ∈ s.served → t < c.exp * 1000 + GRACE ∧ (k = .commit → c.write = true) ∧
      ∀ r, s.revokedAt = some r → t < r + GRACE := by
  intro s k t ht
  have inv := inv_run (inv_open c now before) inputs
  have cl : s.claims = c := by
    suffices ∀ (x : Conn) (is : List Input), (run x is).claims = x.claims from this _ _
    intro x is
    induction is generalizing x with
    | nil => rfl
    | cons i rest ih =>
      simp only [run, List.foldl_cons] at ih ⊢
      rw [ih]
      cases i <;> simp only [step] <;> (try split) <;> (try split) <;> rfl
  obtain ⟨_, _, h3⟩ := inv
  obtain ⟨_, a, b, e⟩ := h3 k t ht
  rw [cl] at a b
  exact ⟨a, b, e⟩

end FileSystem.Token
