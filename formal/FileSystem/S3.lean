import FileSystem.Security

/-!
The S3 endpoint's key rules (`src/server/s3.rs`). `get_secret_key` finds the token secret a key's
kid names; `Access::check` then runs `admits` with the bucket the request names (none for the
service root) and whether the operation writes. A key id spells its disk, issue time, expiry,
mode and session, and its secret is the HMAC of the id under that token secret, so a client
signs only with keys made for it, exactly as made (A3: HMAC cannot be forged).

Abstraction: a key is the record its id spells; signing a request is holding the key.
-/

namespace FileSystem.S3

open FileSystem.Security

/-- `AccessKey`. `exp` none is a key without expiry; `session` is `s3-<nonce>`. -/
structure Key where
  disk : String
  kid : Nat
  iat : Nat
  exp : Option Nat
  write : Bool
  session : String
  deriving Repr, DecidableEq

/-- What `Access::check` sees of a request: the disk it names and whether it writes. -/
structure Request where
  bucket : Option String
  write : Bool
  deriving Repr

/-- `get_secret_key` (the kid names a held secret), then `admits`: the request names the key's
disk or none, the key has not expired, the disk's revocation does not refuse its session or
issue time, and only a read-write key writes. -/
def admits (kids : List Nat) (r : Revocation) (now : Nat) (k : Key) (q : Request) : Bool :=
  (secretFor kids k.kid).isSome &&
    (match q.bucket with
      | some b => decide (b = k.disk)
      | none => true) &&
    (match k.exp with
      | some e => decide (now ≤ e)
      | none => true) &&
    !refuses r k.iat (some k.session) &&
    (!q.write || k.write)

/-- A request a client gets past the endpoint with: signed with a key it holds. -/
def signedAdmits (held : List Key) (kids : List Nat) (r : Revocation) (now : Nat) (k : Key)
    (q : Request) : Bool :=
  decide (k ∈ held) && admits kids r now k q

theorem revoked_refused (kids : List Nat) (r : Revocation) (now : Nat) (k : Key) (q : Request)
    (h : refuses r k.iat (some k.session) = true) : admits kids r now k q = false := by
  simp [admits, h]

theorem revoke_ends_key (kids : List Nat) (r : Revocation) (now : Nat) (k : Key) (q : Request) :
    admits kids (revoke r none (some k.session)) now k q = false := by
  apply revoked_refused
  simp [refuses, revoke]

theorem delete_ends_keys (kids : List Nat) (r : Revocation) (now t : Nat) (k : Key) (q : Request)
    (issued : k.iat ≤ now) : admits kids (delete r now) t k q = false :=
  revoked_refused kids _ t k q (delete_refuses_issued r now k.iat (some k.session) issued)

theorem other_disk_refused (kids : List Nat) (r : Revocation) (now : Nat) (k : Key) (b : String)
    (q : Request) (named : q.bucket = some b) (other : b ≠ k.disk) :
    admits kids r now k q = false := by
  simp [admits, named, other]

theorem expired_refused (kids : List Nat) (r : Revocation) (now e : Nat) (k : Key) (q : Request)
    (h : k.exp = some e) (late : e < now) : admits kids r now k q = false := by
  have : ¬ now ≤ e := by omega
  simp [admits, h, this]

theorem read_only_never_writes (kids : List Nat) (r : Revocation) (now : Nat) (k : Key)
    (q : Request) (ro : k.write = false) (w : q.write = true) : admits kids r now k q = false := by
  simp [admits, ro, w]

theorem unknown_kid_refused (kids : List Nat) (r : Revocation) (now : Nat) (k : Key) (q : Request)
    (h : secretFor kids k.kid = none) : admits kids r now k q = false := by
  simp [admits, h]

theorem held_read_only_never_writes (held : List Key) (kids : List Nat) (r : Revocation) (now : Nat)
    (k : Key) (q : Request) (ro : ∀ x ∈ held, x.write = false) (w : q.write = true) :
    signedAdmits held kids r now k q = false := by
  unfold signedAdmits
  by_cases m : k ∈ held
  · simp [read_only_never_writes kids r now k q (ro k m) w]
  · simp [m]

theorem held_other_disks_never_reach (held : List Key) (kids : List Nat) (r : Revocation)
    (now : Nat) (k : Key) (b : String) (q : Request) (named : q.bucket = some b)
    (others : ∀ x ∈ held, b ≠ x.disk) : signedAdmits held kids r now k q = false := by
  unfold signedAdmits
  by_cases m : k ∈ held
  · simp [other_disk_refused kids r now k b q named (others k m)]
  · simp [m]

theorem revoke_keeps_other_keys (kids : List Nat) (r : Revocation) (now : Nat) (k : Key)
    (s : String) (q : Request) (other : k.session ≠ s) (h : admits kids r now k q = true) :
    admits kids (revoke r none (some s)) now k q = true := by
  have kept : refuses (revoke r none (some s)) k.iat (some k.session) = false := by
    cases e : refuses (revoke r none (some s)) k.iat (some k.session) with
    | false => rfl
    | true =>
      have := revoke_session_apart r s none k.iat (some k.session) (by simp [other]) e
      simp [admits, this] at h
  simp only [admits, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  exact ⟨⟨⟨⟨h.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩, kept⟩, h.2⟩

theorem admits_complete (kids : List Nat) (r : Revocation) (now : Nat) (k : Key) (q : Request)
    (held : (secretFor kids k.kid).isSome = true)
    (disk : ∀ b, q.bucket = some b → b = k.disk)
    (live : ∀ e, k.exp = some e → now ≤ e)
    (kept : refuses r k.iat (some k.session) = false)
    (mode : q.write = true → k.write = true) : admits kids r now k q = true := by
  simp only [admits, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨⟨⟨⟨held, ?_⟩, ?_⟩, kept⟩, ?_⟩
  · cases hb : q.bucket with
    | none => rfl
    | some b => simp [disk b hb]
  · cases he : k.exp with
    | none => rfl
    | some e => simp [live e he]
  · cases hw : q.write <;> simp_all

end FileSystem.S3
