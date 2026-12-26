/-!
Workload identity mounts (`src/server/identity.rs` `admit_oidc`, `admit_aws`, `arn_matches`;
`src/server/conn.rs` `verify_identity`). A disk trusts principals; a mount that presents an
identity one of them names gets in without a mount token, writable when a matching principal
says so.

OIDC: the token's issuer and subject equal the principal's, its audiences hold the
principal's, it says when it was issued and that is not in the future, it has not expired, and
one of the principal's keys signed it. AWS: the request has no header but those the server knows,
names the disk it is presented for and its time in signed headers, it was signed within the clock
skew, STS
accepted the signature and answered the caller, and the caller is the principal: the same ARN,
or for a role any session of it in the same account.

Abstraction: names, accounts and keys are numbers; "key `k` signed it" is a field the
signature check decides, ring's verification being assumed sound (A3); STS is assumed to answer
the true signer of a request it accepts.
-/

namespace FileSystem.Identity

def SKEW : Nat := 300
def AHEAD : Nat := 60

inductive Kind where
  | role
  | user
  deriving Repr, DecidableEq

inductive Principal where
  | oidc (issuer audience subject key : Nat) (write : Bool)
  | aws (account : Nat) (kind : Kind) (name : Nat) (write : Bool)
  deriving Repr, DecidableEq

/-- Who STS says signed: an IAM user, or a session of a role. -/
inductive Caller where
  | user (account name : Nat)
  | session (account role : Nat)
  deriving Repr, DecidableEq

inductive Credential where
  | oidc (issuer : Nat) (audiences : List Nat) (subject signedBy : Nat) (issued : Option Nat)
    (exp : Nat)
  /-- `named` is the disk in the signed header; `plain` that it has only known headers, each
  once, its time among the signed ones; `caller` is what STS answered, none when it refused the
  signature. -/
  | aws (named : Nat) (signedAt : Nat) (plain : Bool) (caller : Option Caller)
  deriving Repr, DecidableEq

structure Config where
  /-- Fault: the audience is not checked. -/
  anyAudience : Bool := false
  /-- Fault: a role matches by name in any account. -/
  anyAccount : Bool := false
  /-- Fault: the disk the request names is not checked. -/
  anyDisk : Bool := false
  /-- Fault: a request with other headers or an unsigned time is sent on to STS. -/
  anyHeaders : Bool := false

def callerMatches (c : Config) (account : Nat) (kind : Kind) (name : Nat) : Caller → Bool
  | .user a n => kind == .user && a == account && n == name
  | .session a r => kind == .role && (c.anyAccount || a == account) && r == name

/-- Whether principal `p` names the credential presented for `disk` at `now`. -/
def trusts (c : Config) (disk now : Nat) : Principal → Credential → Bool
  | .oidc iss aud sub key _, .oidc i auds s signedBy issued exp =>
    issued.any (· ≤ now + AHEAD) && iss == i && (c.anyAudience || auds.contains aud) && sub == s && key == signedBy && now < exp
  | .aws account kind name _, .aws named signedAt plain caller =>
    (c.anyHeaders || plain) && (c.anyDisk || named == disk) && signedAt ≤ now + SKEW && now ≤ signedAt + SKEW &&
      match caller with
      | some who => callerMatches c account kind name who
      | none => false
  | _, _ => false

def write : Principal → Bool
  | .oidc _ _ _ _ w => w
  | .aws _ _ _ w => w

/-- `verify_identity`: none when no principal of the disk trusts the credential, else whether
the mount may write. -/
def admit (c : Config) (principals : List Principal) (disk now : Nat) (cred : Credential) :
    Option Bool :=
  match principals.filter (fun p => trusts c disk now p cred) with
  | [] => none
  | trusted => some (trusted.any write)

/-- Admitted only when a principal of that disk names the credential; writable only when such
a principal may write. -/
theorem admit_sound (principals : List Principal) (disk now : Nat) (cred : Credential) (w : Bool)
    (h : admit {} principals disk now cred = some w) :
    ∃ p ∈ principals, trusts {} disk now p cred = true ∧ (w = true → ∃ q ∈ principals,
      trusts {} disk now q cred = true ∧ write q = true) := by
  unfold admit at h
  generalize hf : principals.filter (fun p => trusts {} disk now p cred) = trusted at h
  cases trusted with
  | nil => cases h
  | cons p rest =>
    simp only [Option.some.injEq] at h
    have hp : p ∈ principals.filter (fun p => trusts {} disk now p cred) := by simp [hf]
    simp only [List.mem_filter] at hp
    refine ⟨p, hp.1, hp.2, ?_⟩
    intro hw
    rw [← h, ← hf] at hw
    simp only [List.any_eq_true, List.mem_filter] at hw
    obtain ⟨q, ⟨hq, ht⟩, hwq⟩ := hw
    exact ⟨q, hq, ht, hwq⟩

/-- A disk that trusts nobody lets no identity in. -/
theorem nobody_trusted (disk now : Nat) (cred : Credential) : admit {} [] disk now cred = none := by
  simp [admit]

/-- A signed AWS request opens only the disk it names. -/
theorem aws_opens_named_disk_only (principals : List Principal) (disk named at_ now : Nat)
    (plain : Bool) (caller : Option Caller) (hd : named ≠ disk) :
    admit {} principals disk now (.aws named at_ plain caller) = none := by
  have : principals.filter (fun p => trusts {} disk now p (.aws named at_ plain caller)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p _
    cases p <;> simp [trusts, hd]
  simp [admit, this]

/-- An ID token without its issue time, which no revocation could reach, gets in nowhere. -/
theorem undated_never_admitted (principals : List Principal)
    (disk now issuer subject key exp : Nat) (audiences : List Nat) :
    admit {} principals disk now (.oidc issuer audiences subject key none exp) = none := by
  have : principals.filter
      (fun p => trusts {} disk now p (.oidc issuer audiences subject key none exp)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p _
    cases p <;> simp [trusts]
  simp [admit, this]

/-- A role's session in another account never matches it. -/
theorem other_account_never_matches (account name a : Nat) (ha : a ≠ account) :
    callerMatches {} account .role name (.session a name) = false := by
  simp [callerMatches, ha]

/-- And every credential a principal of the disk names gets in. -/
theorem admit_complete (principals : List Principal) (disk now : Nat) (cred : Credential)
    (p : Principal) (hp : p ∈ principals) (ht : trusts {} disk now p cred = true) :
    (admit {} principals disk now cred).isSome = true := by
  unfold admit
  split
  · rename_i hf
    have : p ∈ principals.filter (fun q => trusts {} disk now q cred) := by
      simp [List.mem_filter, hp, ht]
    rw [hf] at this; cases this
  · rfl

end FileSystem.Identity
