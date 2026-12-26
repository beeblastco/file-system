/-!
Who may mount a disk besides what its token says (`src/server/disk.rs` `Access`,
`Disk::consume`, `src/server/conn.rs` `admit`, `shut_out`): one-use tokens and the address
allowlist.

One-use: the first mount that uses a one-use token takes its session (`sub`); `consume` writes
that to the disk's store before the mount gets in, and a restart reads it back. Later hellos
with the same session get in only for the same mount.

Allowlist: an address is a number and a network the range of numbers it holds, as a CIDR is.
An empty list lets any address in; a token with `anywhere` gets in from any address. A live
connection outside a new list ends at once.

Abstraction: the store write is atomic and durable once it returns (README, A2); sessions and
client ids are strings compared for equality.
-/

namespace FileSystem.Access

/-! ## One-use tokens -/

/-- The sessions consumed so far, each with the mount that took it. Kept in the store. -/
structure Server where
  consumed : String → Option String

inductive Input where
  /-- A hello of mount `client` with a one-use token for session `sub`. -/
  | hello (sub client : String)
  | restart

/-- `Disk::consume`: whether the hello gets in, and the record after it. -/
def consume (s : Server) (sub client : String) : Bool × Server :=
  match s.consumed sub with
  | some owner => (owner == client, s)
  | none => (true, { consumed := fun t => if t = sub then some client else s.consumed t })

/-- A restart reads the record back from the store, where `consume` wrote it before admitting. -/
def restart (s : Server) : Server :=
  { consumed := s.consumed }

/-- Runs the inputs with `admit` deciding each hello and `reload` each restart; the log holds
`(sub, client, admitted)` per hello. The controls swap in broken ones. -/
def runWith (admit : Server → String → String → Bool × Server) (reload : Server → Server)
    (s : Server) : List Input → Server × List (String × String × Bool)
  | [] => (s, [])
  | .hello sub client :: rest =>
    let after := runWith admit reload (admit s sub client).2 rest
    (after.1, (sub, client, (admit s sub client).1) :: after.2)
  | .restart :: rest => runWith admit reload (reload s) rest

/-- The server as the code runs it. -/
def run (s : Server) (inputs : List Input) : Server × List (String × String × Bool) :=
  runWith consume restart s inputs

/-- A session once taken stays with its mount. -/
theorem consume_keeps (s : Server) (sub client t c : String) (h : s.consumed t = some c) :
    (consume s sub client).2.consumed t = some c := by
  unfold consume
  cases hs : s.consumed sub with
  | some owner => simpa using h
  | none =>
    simp only
    by_cases ht : t = sub
    · subst ht; rw [hs] at h; cases h
    · simp [ht, h]

theorem run_keeps (inputs : List Input) :
    ∀ (s : Server) (t c : String), s.consumed t = some c → (run s inputs).1.consumed t = some c := by
  induction inputs with
  | nil => intro s t c h; simpa [run, runWith] using h
  | cons input rest ih =>
    intro s t c h
    cases input with
    | hello sub client =>
      simp only [run, runWith]
      exact ih _ t c (consume_keeps s sub client t c h)
    | restart =>
      simp only [run, runWith]
      exact ih _ t c (by simpa [restart] using h)

/-- Every mount the log shows let in with a session holds that session at the end. -/
theorem admitted_hold (inputs : List Input) :
    ∀ (s : Server) (sub client : String), (sub, client, true) ∈ (run s inputs).2 →
      (run s inputs).1.consumed sub = some client := by
  induction inputs with
  | nil => intro s sub client h; simp [run, runWith] at h
  | cons input rest ih =>
    intro s sub client h
    cases input with
    | restart => simpa [run, runWith] using ih (restart s) sub client (by simpa [run, runWith] using h)
    | hello sub' client' =>
      simp only [run, runWith, List.mem_cons, Prod.mk.injEq] at h ⊢
      rcases h with ⟨rfl, rfl, ok⟩ | h
      · apply run_keeps
        unfold consume at ok ⊢
        cases hs : s.consumed sub with
        | some owner =>
          simp only [hs] at ok ⊢
          rw [beq_iff_eq.mp ok.symm]
        | none => simp
      · exact ih _ sub client h

/-- A one-use session lets in one mount only, whatever comes in between, restarts included. -/
theorem one_use_one_mount (s0 : Server) (inputs : List Input) (sub a b : String)
    (ha : (sub, a, true) ∈ (run s0 inputs).2) (hb : (sub, b, true) ∈ (run s0 inputs).2) :
    a = b := by
  have := admitted_hold inputs s0 sub a ha
  rw [admitted_hold inputs s0 sub b hb] at this
  exact (Option.some.inj this).symm

/-! ## Address allowlist -/

/-- A network: the addresses `lo` to `hi`. -/
structure Net where
  lo : Nat
  hi : Nat

def Net.holds (n : Net) (peer : Nat) : Bool :=
  decide (n.lo ≤ peer) && decide (peer ≤ n.hi)

/-- `Access::admits`. -/
def admits (allowed : List Net) (peer : Nat) (anywhere : Bool) : Bool :=
  anywhere || allowed.isEmpty || allowed.any (·.holds peer)

theorem empty_list_admits_all (peer : Nat) (anywhere : Bool) : admits [] peer anywhere = true := by
  simp [admits]

theorem outside_is_refused (allowed : List Net) (peer : Nat) (nonempty : allowed ≠ [])
    (outside : ∀ n ∈ allowed, n.holds peer = false) : admits allowed peer false = false := by
  cases allowed with
  | nil => exact absurd rfl nonempty
  | cons n rest =>
    simp only [admits, Bool.false_or, List.isEmpty_cons, Bool.false_or, List.any_eq_false]
    intro m hm
    simpa using outside m hm

/-- A live connection from `peer`: it answers until `endsAt`. -/
structure Conn where
  peer : Nat
  anywhere : Bool
  now : Nat
  endsAt : Nat
  served : List Nat

inductive Event where
  | wait (seconds : Nat)
  | setAllowed (allowed : List Net)
  | request

/-- `talk` with `shut_out`: a new list that leaves the peer out ends the connection now. -/
def step (c : Conn) : Event → Conn
  | .wait d => { c with now := c.now + d }
  | .setAllowed allowed =>
    if admits allowed c.peer c.anywhere then c else { c with endsAt := min c.endsAt c.now }
  | .request => if decide (c.now < c.endsAt) then { c with served := c.served ++ [c.now] } else c

def steps (c : Conn) : List Event → Conn
  | [] => c
  | e :: rest => steps (step c e) rest

theorem steps_served_grow (events : List Event) :
    ∀ (c : Conn), ∃ more, (steps c events).served = c.served ++ more := by
  induction events with
  | nil => intro c; exact ⟨[], by simp [steps]⟩
  | cons e rest ih =>
    intro c
    obtain ⟨more, h⟩ := ih (step c e)
    cases e with
    | wait d => exact ⟨more, by simpa [steps, step] using h⟩
    | setAllowed allowed =>
      by_cases ok : admits allowed c.peer c.anywhere = true
      · exact ⟨more, by simpa [steps, step, ok] using h⟩
      · exact ⟨more, by simpa [steps, step, ok] using h⟩
    | request =>
      by_cases live : c.now < c.endsAt
      · exact ⟨[c.now] ++ more, by simp [steps, step, live] at h ⊢; simp [h]⟩
      · exact ⟨more, by simpa [steps, step, live] using h⟩

theorem steps_ended (events : List Event) :
    ∀ (c : Conn), c.endsAt ≤ c.now → (steps c events).served = c.served := by
  induction events with
  | nil => intro c _; rfl
  | cons e rest ih =>
    intro c ended
    cases e with
    | wait d => exact ih _ (by simp [step]; omega)
    | setAllowed allowed =>
      by_cases ok : admits allowed c.peer c.anywhere = true
      · simpa [steps, step, ok] using ih c ended
      · simp only [steps, step, ok]
        exact ih _ (by simp; omega)
    | request =>
      have : ¬ c.now < c.endsAt := by omega
      simpa [steps, step, this] using ih c ended

/-- After a list that leaves the peer out, a connection without `anywhere` answers nothing more. -/
theorem shut_out_serves_nothing (c : Conn) (allowed : List Net) (events : List Event)
    (out : admits allowed c.peer c.anywhere = false) :
    (steps (step c (.setAllowed allowed)) events).served = c.served := by
  have h := steps_ended events (step c (.setAllowed allowed))
  simp only [step, out] at h ⊢
  exact h (by simp; omega)

end FileSystem.Access
