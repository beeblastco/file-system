/-!
What `file-system session` says of a sandbox's mount (`src/client/session.rs`, `src/client/record.rs`,
`Held`, `finish` and `note_sent` in `src/client/shared.rs`). The mark and the notice are files; everything
else is in the mount process and gone with it. `gone` is what no process can see: a write that
was answered, dropped, and that nobody has read about yet.
-/

namespace FileSystem.Session

structure State where
  alive : Bool := false
  /-- The mount holds a change the server has not confirmed. -/
  held : Bool := false
  mark : Bool := false
  notice : Bool := false
  gone : Bool := false
  deriving Repr, DecidableEq

inductive Input where
  /-- `up` on a mount point where nothing lives. -/
  | start
  | write
  | send
  | noteSent
  /-- SIGKILL, a restart, a lost machine. -/
  | die
  /-- Another writer took over, or the server says it may never write again. -/
  | losePlace
  /-- The disk is full: what the mount holds is refused, dropped and told, and it goes on. -/
  | refuse
  /-- The mount ends itself when asked. -/
  | quit
  /-- Any command that finds the mount dead. -/
  | settle
  | acknowledge
  /-- `down --discard` on a mount that did not save in time. -/
  | discard
  deriving Repr

def step (s : State) : Input → State
  | .start => if !s.alive && !s.mark then { s with alive := true } else s
  | .write => if s.alive then { s with held := true, mark := true } else s
  | .send => if s.alive then { s with held := false } else s
  | .noteSent => if s.alive && !s.held then { s with mark := false } else s
  | .die => { s with alive := false, held := false, gone := s.gone || s.held }
  | .losePlace | .refuse =>
    if s.alive && s.held then { s with held := false, notice := true, gone := true } else s
  | .quit => if s.alive && !s.held then { s with alive := false, mark := false } else s
  | .settle => if !s.alive && s.mark then { s with mark := false, notice := true } else s
  /- Only what was told: a loss still behind the mark of a dead mount stays. -/
  | .acknowledge => { s with notice := false, gone := s.gone && !s.alive && s.mark }

  | .discard =>
    if s.alive then
      { alive := false, held := false, mark := false, notice := true, gone := s.gone || s.held }
    else s

def run (s : State) (inputs : List Input) : State := inputs.foldl step s

/-- The `saved` of an answer. -/
def saved (s : State) : Bool := !s.mark && !s.notice

/-- What is held is marked, and what is gone is told or marked by a mount that is dead. -/
def Honest (s : State) : Prop :=
  (s.held = true → s.mark = true ∧ s.alive = true) ∧
    (s.gone = true → s.notice = true ∨ (s.alive = false ∧ s.mark = true))

theorem step_honest (s : State) (i : Input) (h : Honest s) : Honest (step s i) := by
  obtain ⟨alive, held, mark, notice, gone⟩ := s
  revert h
  cases i <;> cases alive <;> cases held <;> cases mark <;> cases notice <;> cases gone <;>
    simp [Honest, step]

theorem run_honest (inputs : List Input) (s : State) (h : Honest s) : Honest (run s inputs) := by
  induction inputs generalizing s with
  | nil => exact h
  | cons i rest ih => exact ih _ (step_honest s i h)

theorem saved_is_true (s : State) (h : Honest s) (said : saved s = true) :
    s.held = false ∧ s.gone = false := by
  obtain ⟨alive, held, mark, notice, gone⟩ := s
  revert h said
  cases alive <;> cases held <;> cases mark <;> cases notice <;> cases gone <;>
    simp [Honest, saved]

end FileSystem.Session
