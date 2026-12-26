/-!
Who may write a disk (`src/server/lease.rs`): the whole lease, shared writers, per-directory
delegations, recalls with a grace, and the flush a snapshot asks for.

Time is milliseconds. Clients and connections are numbers. The directory tree is an input: a
function from a directory to its parent, as the table has it when the commit is checked.

Abstraction: `conflicts` walks up from each changed directory with a `walked` set that stops at a
directory an earlier op already walked (lease.rs:149). The model asks the question the walk
answers, "is this delegation at or above a changed directory", directly. The two agree because a
walked directory's ancestors were walked with it; that step is assumed, not proved (README, A4).
-/

namespace FileSystem.Lease

def GRACE : Nat := 5000
def REGRANT_AFTER : Nat := 10000
/-- How long the one left waits for a writer that lost its place in silence (lease.rs). -/
def AWAY_LIMIT : Nat := 120000
/-- How long after a recall a holder that keeps shipping may keep the whole lease (lease.rs). -/
def SHIP_LIMIT : Nat := 40000
/-- How long a writer may owe a flush without shipping anything (lease.rs). -/
def OWED_LIMIT : Nat := 120000

structure Writer where
  client : Nat
  conn : Nat
  connected : Bool
  seen : Nat
  asked : Nat
  flushed : Nat
  /-- When it was asked for the flush it owes, or last shipped something since. -/
  owes : Option Nat := none
  deriving Repr, DecidableEq

structure Deleg where
  dir : Nat
  holder : Nat
  recalled : Bool
  deriving Repr, DecidableEq

structure Leases where
  writers : List Writer
  whole : Option Nat
  delegs : List Deleg
  recalled : Bool
  guarded : Bool
  flushes : Nat
  otherAt : Option Nat
  /-- When the whole lease was recalled, and when its holder loses it, alive or not. -/
  recallDeadline : Option (Nat × Nat)
  /-- The writers that lost their place in silence, and when. -/
  away : List (Nat × Nat) := []
  deriving Repr, DecidableEq

inductive Lease where
  | whole
  | shared
  | readOnly
  deriving Repr, DecidableEq

inductive Join where
  | lease (l : Lease)
  | wait (untilAt : Nat)
  /-- The mount has said hello on a later connection already. -/
  | late
  deriving Repr, DecidableEq

inductive Resume where
  | nothing
  | whole
  | delegations (dirs : List Nat)
  deriving Repr, DecidableEq

def empty : Leases :=
  { writers := [], whole := none, delegs := [], recalled := false, guarded := false,
    flushes := 0, otherAt := none, recallDeadline := none }

namespace Leases

def find (s : Leases) (c : Nat) : Option Writer := s.writers.find? (·.client == c)

/-- Nobody waits for `c`: it said goodbye, was sent away, or is back. -/
def notAway (s : Leases) (c : Nat) : Leases :=
  { s with away := s.away.filter (·.1 != c) }

/-- `lose`: the writer goes with its delegations; a holder gives the whole lease up. It went
silent and may come back; `remove` in lease.rs is this and then `notAway`. -/
def remove (s : Leases) (c : Nat) (at_ : Nat) : Leases :=
  let s1 := { s with writers := s.writers.filter (·.client != c),
                     delegs := s.delegs.filter (·.holder != c),
                     away := (c, at_) :: s.away }
  if s.whole = some c then { s1 with whole := none, recalled := false, recallDeadline := none }
  else { s1 with otherAt := some (match s.otherAt with | some b => max b at_ | none => at_) }

/-- Removes every writer in `cs`, one after the other. -/
def removeAll (s : Leases) (cs : List Nat) (at_ : Nat) : Leases :=
  cs.foldl (fun acc c => acc.remove c at_) s

/-- A recalled holder past its deadline loses the whole lease (lease.rs `expire`). -/
def overdue (s : Leases) (now : Nat) : Leases :=
  match s.whole, s.recallDeadline with
  | some h, some (_, d) => if d ≤ now then s.remove h now else s
  | _, _ => s

/-- True for a writer whose connection has been gone for the grace, or that has owed a flush for
`OWED_LIMIT`, heard from or not. -/
def isOut (w : Writer) (now : Nat) : Bool :=
  (!w.connected && decide (w.seen + GRACE ≤ now)) || w.owes.any (fun t => decide (t + OWED_LIMIT ≤ now))

/-- `expire`: an overdue holder, then the writers that are out. -/
def expire (s : Leases) (now : Nat) : Leases :=
  let s := s.overdue now
  s.removeAll ((s.writers.filter (isOut · now)).map (·.client)) now

def writes (s : Leases) (c conn : Nat) : Bool :=
  s.writers.any (fun w => w.client == c && w.connected && w.conn == conn)

def touch (s : Leases) (c conn now : Nat) : Leases :=
  { s with writers := s.writers.map (fun w =>
      if w.client == c && w.conn == conn then { w with seen := now } else w) }

def leave (s : Leases) (c conn : Nat) (clean : Bool) (now : Nat) : Leases :=
  match s.find c with
  | some w =>
    if w.conn = conn then
      if clean then (s.remove c now).notAway c
      else { s with writers := s.writers.map (fun w =>
              if w.client == c then { w with connected := false, seen := now } else w) }
    else s
  | none => s

/-- The first recall gives the holder `GRACE` from now, alive or not. -/
def markRecalled (s : Leases) (now : Nat) : Leases :=
  if s.recallDeadline.isNone then { s with recallDeadline := some (now, now + GRACE) } else s

/-- When the holder `w` loses the whole lease: silent for the grace, or at the deadline. -/
def limitOf (s : Leases) (w : Writer) : Nat :=
  match s.recallDeadline with
  | some (_, d) => min (w.seen + GRACE) d
  | none => w.seen + GRACE

/-- `recall`: asks the holder of the whole lease to share. A holder silent for the grace, or
past the recall's deadline, loses its place here; none means nobody holds it (any more). -/
def recall (s : Leases) (now : Nat) : Leases × Option Nat :=
  let s := s.expire now
  match s.whole with
  | none => ({ s with otherAt := some now }, none)
  | some h =>
    match s.find h with
    | none => ({ s with otherAt := some now }, none)
    | some w =>
      let m := s.markRecalled now
      if now < m.limitOf w then ({ m with recalled := true }, some (m.limitOf w))
      else ({ m.remove h now with otherAt := some now }, none)

/-- A writer that ships something has `OWED_LIMIT` again for the flush it owes. -/
def renewed (s : Leases) (c now : Nat) : Leases :=
  { s with writers := s.writers.map (fun w =>
      if w.client == c then { w with owes := w.owes.map (fun _ => now) } else w) }

/-- `shipped`: `renewed`, and a recalled holder that commits gets `GRACE` more, up to
`SHIP_LIMIT`. -/
def shipped (s : Leases) (c now : Nat) : Leases :=
  let s := s.renewed c now
  match s.whole, s.recallDeadline with
  | some h, some (r, d) =>
    if h = c then { s with recallDeadline := some (r, max d (min (now + GRACE) (r + SHIP_LIMIT))) } else s
  | _, _ => s

/-- `stalled`: the server keeps a commit of `c` waiting for memory, so the recall of its whole
lease counts from now on. -/
def stalled (s : Leases) (c now : Nat) : Leases :=
  let s := s.shipped c now
  match s.whole, s.recallDeadline with
  | some h, some _ => if h = c then { s with recallDeadline := some (now, now + GRACE) } else s
  | _, _ => s

def share (s : Leases) (c conn now : Nat) : Leases :=
  if s.whole = some c ∧ s.writes c conn then
    { s with whole := none, recalled := false, recallDeadline := none, otherAt := some now }
  else s

def grant (s : Leases) (c : Nat) (dirs : List Nat) : Leases :=
  { s with delegs := dirs.map (fun d => { dir := d, holder := c, recalled := false }) ++
                     s.delegs.filter (fun d => !dirs.contains d.dir) }

def release (s : Leases) (c conn : Nat) (dirs : List Nat) : Leases :=
  if s.writes c conn then
    { s with delegs := s.delegs.filter (fun d => !(dirs.contains d.dir && d.holder == c)) }
  else s

/-- True for a writer silent for the grace, or gone (`is_none_or`, lease.rs:540). -/
def silent (s : Leases) (h now : Nat) : Bool :=
  match s.find h with
  | some w => w.seen + GRACE ≤ now
  | none => true

/-- `recall_delegations`: the holders of the wanted delegations that are silent lose their
place, the others are asked to give them up. True while one is still held. -/
def recallDelegs (s : Leases) (wanted : List Nat) (now : Nat) : Leases × Bool :=
  let s := s.expire now
  let live := s.delegs.filter (fun d => wanted.contains d.dir)
  let gone := (live.filter (fun d => s.silent d.holder now)).map (·.holder)
  let waiting := live.any (fun d => !s.silent d.holder now)
  let s1 := s.removeAll gone now
  ({ s1 with delegs := s1.delegs.map (fun d =>
      if wanted.contains d.dir then { d with recalled := true } else d) }, waiting)

/-- True when `d` is `anc` or below it, walking `parent` at most `fuel` times. -/
def inside (parent : Nat → Option Nat) (d anc : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 => d == anc || match parent d with
    | some p => inside parent p anc fuel
    | none => false

/-- The delegations of others that a commit of `client` (none for the API) reaches: at or above
a directory whose entries it changes, or at or below one it moves, removes or replaces. -/
def wanted (s : Leases) (client : Option Nat) (parent : Nat → Option Nat) (fuel : Nat)
    (dirs subtrees : List Nat) : List Nat :=
  (s.delegs.filter (fun d =>
    some d.holder != client &&
      (dirs.any (fun x => inside parent x d.dir fuel) ||
       subtrees.any (fun t => inside parent d.dir t fuel)))).map (·.dir)

/-- `nests`: another holder's delegation sits at, above or below one of `dirs`. `Disk::join`
folds it into `stale`, so a client the server forgot cannot get such directories back. -/
def nests (s : Leases) (parent : Nat → Option Nat) (fuel : Nat) (c : Nat) (dirs : List Nat) : Bool :=
  s.delegs.any (fun x => x.holder != c &&
    dirs.any (fun d => inside parent d x.dir fuel || inside parent x.dir d fuel))

def conflicts (s : Leases) (client : Option Nat) (parent : Nat → Option Nat) (fuel : Nat)
    (dirs subtrees : List Nat) (now : Nat) : Leases × Bool :=
  s.recallDelegs (s.wanted client parent fuel dirs subtrees) now

/-- The second half of `join`, once nobody else holds the whole lease: the writer is put in,
with the flushes it owes, and gets its delegations back, a shared lease, or the whole one. -/
def admit (s : Leases) (c conn : Nat) (resume : Resume) (now : Nat) : Leases × Join :=
  let others := s.writers.any (·.client != c)
  let (asked, flushed, owes) := match s.find c with
    | some w => (w.asked, w.flushed, w.owes)
    | none => (0, 0, none)
  let w : Writer := { client := c, conn := conn, connected := true, seen := now,
                      asked := asked, flushed := flushed, owes := owes }
  let s := { s.notAway c with writers := w :: s.writers.filter (·.client != c) }
  match resume with
  | .delegations dirs => ({ s.grant c dirs with otherAt := some now }, .lease .shared)
  | _ =>
    if others || s.guarded then ({ s with otherAt := some now }, .lease .shared)
    else ({ s with whole := some c }, .lease .whole)

/-- Whether a client that comes back keeps what it says it held (lease.rs:246). -/
def kept (s : Leases) (c : Nat) (resume : Resume) (stale : Bool) : Bool :=
  let heldByOther := s.whole.any (· != c)
  match resume with
  | .nothing => true
  | .whole => !stale && !heldByOther && (s.whole.isSome || !s.writers.any (·.client != c))
  | .delegations dirs =>
    if s.guarded then false
    else if (s.find c).isSome then
      dirs.all (fun d => s.delegs.any (fun x => x.dir == d && x.holder == c))
    else !stale && !heldByOther && dirs.all (fun d => !s.delegs.any (·.dir == d))

/-- True when `c` said hello on a later connection than `conn` already. -/
def late (s : Leases) (c conn : Nat) : Bool :=
  s.writers.any (fun w => w.client == c && decide (conn < w.conn))

/-- `join` in lease.rs. `stale` is what `Writers::stale` said. -/
def join (s : Leases) (c conn : Nat) (resume : Resume) (stale : Bool) (now : Nat) :
    Leases × Join :=
  let s := s.expire now
  if s.late c conn then (s, .late)
  else if !s.kept c resume stale then ((s.remove c now).notAway c, .lease .readOnly)
  else if s.whole.any (· != c) then
    match s.recall now with
    | (s', some u) => (s'.notAway c, .wait u)
    | (s', none) => s'.admit c conn resume now
  else s.admit c conn resume now

/-- True once no second writer or API write was seen for `REGRANT_AFTER`. -/
def quietSince (otherAt : Option Nat) (now : Nat) : Bool :=
  match otherAt with
  | none => true
  | some at_ => at_ + REGRANT_AFTER ≤ now

/-- True while a writer that went silent may still come back and find its place. -/
def awaits (s : Leases) (now : Nat) : Bool :=
  s.away.any (fun a => decide (now < a.2 + AWAY_LIMIT))

/-- `poll`, on every pull: the lease now, and the last writer left gets the whole lease back. -/
def poll (s : Leases) (c conn now : Nat) : Leases × Lease × Bool :=
  let s := s.expire now
  if !s.writes c conn then (s, .readOnly, false)
  else
    let s := s.touch c conn now
    if s.whole = some c then (s, .whole, s.recalled)
    else if s.whole.isNone && s.writers.length == 1 && quietSince s.otherAt now && !s.guarded &&
        !s.awaits now then
      ({ s with whole := some c, delegs := [] }, .whole, false)
    else (s, .shared, false)

/-- The time a flush may take counts from the first one still owed. -/
def askFlush (s : Leases) (now : Nat) : Leases × Nat :=
  ({ s with flushes := s.flushes + 1,
            writers := s.writers.map (fun w =>
              { w with asked := s.flushes + 1, owes := some (w.owes.getD now) }) },
   s.flushes + 1)

/-- An answer to an older flush than the latest is progress; one to the latest ends the debt. -/
def answerFlush (s : Leases) (c conn f now : Nat) : Leases :=
  { s with writers := s.writers.map (fun w =>
      if w.client == c && w.conn == conn && decide (w.flushed < min f w.asked) then
        { w with flushed := min f w.asked,
                 owes := if min f w.asked < w.asked then some now else none }
      else w) }

/-- `unflushed`: none once every writer asked for flush `f` answered it or lost its place. -/
def unflushed (s : Leases) (f now : Nat) : Leases × Option Nat :=
  let s := s.expire now
  let owing := s.writers.filter (fun w => f ≤ w.asked && w.flushed < f)
  let silentOnes := (owing.filter (fun w => w.seen + GRACE ≤ now)).map (·.client)
  let waiting := (owing.filter (fun w => now < w.seen + GRACE)).map (·.seen + GRACE)
  (s.removeAll silentOnes now, waiting.min?)

end Leases

/-- Everything that happens to a lease table, for traces. -/
inductive Input where
  | join (c conn : Nat) (resume : Resume) (stale : Bool) (now : Nat)
  | poll (c conn now : Nat)
  | recall (now : Nat)
  | share (c conn now : Nat)
  | leave (c conn : Nat) (clean : Bool) (now : Nat)
  | touch (c conn now : Nat)
  | release (c conn : Nat) (dirs : List Nat)
  | conflicts (client : Option Nat) (dirs subtrees : List Nat) (now : Nat)
  | grant (c : Nat) (dirs : List Nat)
  | askFlush (now : Nat)
  | answerFlush (c conn f now : Nat)
  | unflushed (f now : Nat)
  | guard (on : Bool)
  /-- A commit of `c` went in (`Disk::apply`), or bytes of a large commit frame arrived. -/
  | shipped (c now : Nat)
  /-- A request of `c`, or the answer to one, waits for room in the server's budget (`Session::room`). -/
  | stalled (c now : Nat)
  /-- The commit path's `tick`: the expiry every commit runs first. -/
  | tick (now : Nat)
  /-- An operator takes everything `c` holds away (`LeaseTable::evict`, `POST .../leases/release`). -/
  | evict (c now : Nat)
  deriving Repr

def step (parent : Nat → Option Nat) (s : Leases) : Input → Leases
  | .join c conn r st now => (s.join c conn r st now).1
  | .poll c conn now => (s.poll c conn now).1
  | .recall now => (s.recall now).1
  | .share c conn now => s.share c conn now
  | .leave c conn clean now => s.leave c conn clean now
  | .touch c conn now => s.touch c conn now
  | .release c conn dirs => s.release c conn dirs
  | .conflicts cl dirs subs now => (s.conflicts cl parent 64 dirs subs now).1
  | .grant c dirs => s.grant c dirs
  | .askFlush now => (s.askFlush now).1
  | .answerFlush c conn f now => s.answerFlush c conn f now
  | .unflushed f now => (s.unflushed f now).1
  | .guard on => { s with guarded := on }
  | .shipped c now => s.shipped c now
  | .stalled c now => s.stalled c now
  | .tick now => s.expire now
  | .evict c now => if (s.find c).isSome then (s.remove c now).notAway c else s

def run (parent : Nat → Option Nat) (inputs : List Input) : Leases :=
  inputs.foldl (step parent) empty

end FileSystem.Lease
