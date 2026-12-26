/-!
The security batch's rules: session revocation (`src/server/disk.rs` `Revocation::refuses`,
`Disk::revoke`), delete into the trash (`src/server/admin.rs` `delete_disk`: it revokes every
token issued so far), disk quotas (the `grows_over` check in `Disk::append`), key rotation
(`src/proto.rs` `verify_token`: the token's `kid` names one of the server's two secrets) and the
plaintext bind check (`src/server/mod.rs` `run`).

Abstraction: session ids are strings compared for equality; the token signature is assumed
unforgeable, so a token whose kid names no secret of the server is a forged one.
-/

namespace FileSystem.Security

/-- `Revocation`: tokens issued before `before`, every token of a session in `subs`, and the tokens of a
session in `subBefore` issued before its cut there. Times are in milliseconds. -/
structure Revocation where
  before : Nat
  subs : List String
  subBefore : List (String × Nat) := []
  deriving Repr

/-- `Revocation::refuses`. -/
def refuses (r : Revocation) (iat : Nat) (sub : Option String) : Bool :=
  decide (iat < r.before) || (match sub with
    | some s => decide (s ∈ r.subs) || r.subBefore.any (fun p => p.1 == s && decide (iat < p.2))
    | none => false)

/-- `Disk::revoke`: a time alone cuts the disk's tokens, a session alone ends it for good, both cut that
session's tokens. A cut only moves forward and a revoked session stays revoked. -/
def revoke (r : Revocation) : Option Nat → Option String → Revocation
  | some before, some s => { r with subBefore := (s, before) :: r.subBefore }
  | none, some s => { r with subs := s :: r.subs }
  | some before, none => { r with before := max r.before before }
  | none, none => r

/-- `delete_disk` at Unix millisecond `now`: revokes every token issued up to `now`. -/
def delete (r : Revocation) (now : Nat) : Revocation :=
  revoke r (some (now + 1)) none

theorem refuses_iff (r : Revocation) (iat : Nat) (sub : Option String) :
    refuses r iat sub = true ↔ iat < r.before ∨
      ∃ s, sub = some s ∧ (s ∈ r.subs ∨ ∃ p ∈ r.subBefore, p.1 = s ∧ iat < p.2) := by
  cases sub <;> simp [refuses]

theorem revoke_monotone (r : Revocation) (b : Option Nat) (s : Option String) (iat : Nat)
    (sub : Option String) (h : refuses r iat sub = true) : refuses (revoke r b s) iat sub = true := by
  rw [refuses_iff] at *
  rcases h with low | ⟨t, own, gone | ⟨p, held, cut⟩⟩
  · left; cases b <;> cases s <;> simp only [revoke] <;> omega
  · right; refine ⟨t, own, .inl ?_⟩; cases b <;> cases s <;> simp [revoke, gone]
  · right; refine ⟨t, own, .inr ⟨p, ?_, cut⟩⟩; cases b <;> cases s <;> simp [revoke, held]

theorem revoke_session_apart (r : Revocation) (s : String) (before : Option Nat) (iat : Nat)
    (sub : Option String) (other : sub ≠ some s)
    (h : refuses (revoke r before (some s)) iat sub = true) : refuses r iat sub = true := by
  rw [refuses_iff] at *
  rcases h with low | ⟨t, own, gone⟩
  · left; cases before <;> exact low
  · right
    have ne : t ≠ s := fun same => other (by rw [own, same])
    refine ⟨t, own, ?_⟩
    cases before with
    | none =>
      rcases gone with gone | cut
      · exact .inl (by simpa [revoke, ne] using gone)
      · exact .inr cut
    | some b =>
      rcases gone with gone | ⟨p, held, mine, cut⟩
      · exact .inl gone
      · simp only [revoke, List.mem_cons] at held
        rcases held with rfl | held
        · exact absurd mine.symm ne
        · exact .inr ⟨p, held, mine, cut⟩

/-- A cut for session `s` leaves what it was issued from then on. -/
theorem revoke_session_cut (r : Revocation) (s : String) (before iat : Nat)
    (kept : refuses r iat (some s) = false) :
    refuses (revoke r (some before) (some s)) iat (some s) = decide (iat < before) := by
  have no : ¬ refuses r iat (some s) = true := by simp [kept]
  rw [refuses_iff] at no
  rw [Bool.eq_iff_iff, refuses_iff, decide_eq_true_eq]
  constructor
  · rintro (low | ⟨t, own, gone | ⟨p, held, mine, cut⟩⟩)
    · exact absurd (.inl low) no
    · exact absurd (.inr ⟨t, own, .inl gone⟩) no
    · simp only [revoke, List.mem_cons] at held
      rcases held with rfl | held
      · exact cut
      · exact absurd (.inr ⟨t, own, .inr ⟨p, held, mine, cut⟩⟩) no
  · intro cut
    exact .inr ⟨s, rfl, .inr ⟨(s, before), by simp [revoke], rfl, cut⟩⟩

theorem delete_refuses_issued (r : Revocation) (now iat : Nat) (sub : Option String)
    (issued : iat ≤ now) : refuses (delete r now) iat sub = true :=
  (refuses_iff ..).2 (.inl (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le issued) (Nat.le_max_right _ _)))

/-- The quota check in `Disk::append`: a change is refused when it takes usage over the limit
and up from where it was, so a disk over its limit may still shrink. -/
def growsOver (limit : Option Nat) (before after : Nat) : Bool :=
  match limit with
  | some max => decide (after > max) && decide (after > before)
  | none => false

/-- Usage after a run of changes, each proposing a new usage, refused ones dropped. -/
def usageAfter (limit : Option Nat) (usage : Nat) : List Nat → Nat
  | [] => usage
  | next :: rest => usageAfter limit (if growsOver limit usage next then usage else next) rest

theorem quota_holds (max usage : Nat) (changes : List Nat) (h : usage ≤ max) :
    usageAfter (some max) usage changes ≤ max := by
  induction changes generalizing usage with
  | nil => exact h
  | cons next rest ih =>
    unfold usageAfter
    apply ih
    unfold growsOver
    by_cases a : next > max <;> by_cases b : next > usage <;> simp [a, b] <;> omega

/-- `verify_token`: a token is checked against the secret its `kid` names, among the current
and the previous secret; with no such secret it is refused. -/
def secretFor (kids : List Nat) (kid : Nat) : Option Nat :=
  kids.find? (· == kid)

theorem accepted_kid_is_held (current : Nat) (previous : Option Nat) (kid k : Nat)
    (h : secretFor (current :: previous.toList) kid = some k) :
    k = kid ∧ (kid = current ∨ previous = some kid) := by
  unfold secretFor at h
  cases previous with
  | none =>
    simp only [Option.toList, List.find?] at h
    split at h <;> simp_all
  | some p =>
    simp only [Option.toList, List.find?] at h
    split at h
    · simp_all
    · split at h <;> simp_all

/-- The bind check in `run`: a plaintext listener beyond loopback is refused without
`--insecure`. -/
def refusesBind (tls loopback insecure : Bool) : Bool :=
  !tls && !loopback && !insecure

theorem plaintext_only_on_loopback (tls loopback insecure : Bool)
    (h : refusesBind tls loopback insecure = false) : tls = true ∨ loopback = true ∨ insecure = true := by
  cases tls <;> cases loopback <;> cases insecure <;> simp_all [refusesBind]

/-- `revoke_self` in `src/server/conn.rs`: a mount token revokes the session its own claims
name, never one the request could name. -/
def revokeSelf (r : Revocation) (own : String) : Revocation :=
  revoke r none (some own)

/-- A token that revokes itself leaves every other session, and every iat, as it was. -/
theorem self_revoke_spares_others (r : Revocation) (own : String) (iat : Nat)
    (sub : Option String) (other : sub ≠ some own) :
    refuses (revokeSelf r own) iat sub = refuses r iat sub := by
  unfold revokeSelf
  cases h : refuses r iat sub with
  | true => exact revoke_monotone r none (some own) iat sub h
  | false =>
    cases h' : refuses (revoke r none (some own)) iat sub with
    | false => rfl
    | true => rw [revoke_session_apart r own none iat sub other h'] at h; exact h

/-! ### Pruning revoked sessions (`Revocation::pruned`, `admit` in `src/server/conn.rs`) -/

/-- A revocation that keeps, for each revoked session, when it was revoked. -/
structure Timed where
  before : Nat
  subs : List (String × Nat)
  deriving Repr

def refusesTimed (r : Timed) (iat : Nat) (sub : Option String) : Bool :=
  decide (iat < r.before) || (match sub with
    | some s => r.subs.any (fun p => p.1 == s)
    | none => false)

/-- `admit` at Unix second `now`: unexpired (`verify_token` refuses `exp < now`), living no
longer than `life` (`--max-token-life`), and not revoked. -/
def admitTimed (life : Nat) (r : Timed) (iat exp now : Nat) (sub : Option String) : Bool :=
  decide (now ≤ exp) && decide (exp ≤ iat + life) && !refusesTimed r iat sub

/-- A session of an S3 access key (`KEY_SESSION_PREFIX`), whose key may outlive any token. -/
def keySession (s : String) : Bool := "s3-".toList.isPrefixOf s.toList

/-- `Revocation::pruned` at `now`: a session revoked at `t` stays while `now ≤ t + keep`, and a
key session stays for good. -/
def prune (keep now : Nat) (r : Timed) : Timed :=
  { r with subs := r.subs.filter (fun p => keySession p.1 || decide (now ≤ p.2 + keep)) }

/-- A revoked S3 key session is never pruned: every key of it stays refused, however long it
lives. -/
theorem pruned_keeps_key_sessions (keep now iat t : Nat) (r : Timed) (s : String)
    (mem : (s, t) ∈ r.subs) (key : keySession s = true) :
    refusesTimed (prune keep now r) iat (some s) = true := by
  unfold refusesTimed prune
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_filter, beq_iff_eq]
  exact Or.inr ⟨(s, t), ⟨mem, Or.inl key⟩, rfl⟩

/-- A session pruned from the list never lets in a token issued before its revocation, which may
be stamped up to `ahead` (`MAX_IAT_AHEAD_SECS`) after it: at any time from the prune on, such a
token is still listed as revoked or has expired. -/
theorem pruned_session_admits_no_older_token (life ahead grace now now' iat exp t : Nat)
    (r : Timed) (s : String) (mem : (s, t) ∈ r.subs) (older : iat ≤ t + ahead)
    (later : now ≤ now') :
    admitTimed life (prune (life + ahead + grace) now r) iat exp now' (some s) = false := by
  unfold admitTimed
  by_cases kept : now ≤ t + (life + ahead + grace)
  · have listed : refusesTimed (prune (life + ahead + grace) now r) iat (some s) = true := by
      unfold refusesTimed prune
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_filter,
        beq_iff_eq]
      exact Or.inr ⟨(s, t), ⟨mem, by simp [kept]⟩, rfl⟩
    simp [listed]
  · by_cases alive : now' ≤ exp
    · by_cases short : exp ≤ iat + life
      · omega
      · simp [short]
    · simp [alive]

/-- A session's cut (`subBefore`, in milliseconds) is dropped once `keep` seconds have passed since it: a
token issued before it has expired by then, as admission caps its life. -/
theorem pruned_cut_admits_no_older_token (life keep cut now now' iat exp : Nat)
    (dropped : (cut + 999) / 1000 + keep < now) (room : life ≤ keep) (older : iat < cut)
    (later : now ≤ now') (short : exp ≤ iat / 1000 + life) : exp < now' := by
  omega

end FileSystem.Security
