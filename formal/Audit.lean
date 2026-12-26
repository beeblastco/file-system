import Lean
import FileSystem

/-!
The kernel-side audit. `lake env lean Audit.lean` fails if any declaration under `FileSystem` rests on
an axiom other than Lean's three standard ones (so `sorry` and `native_decide` fail it), or is
`unsafe` or `partial`. It then prints every front theorem (module `FileSystem.Theorems`, plus the
controls in `FileSystem.Controls`) as the kernel holds it; `STATEMENTS.txt` keeps that output.
-/

open Lean Elab Command

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def ownModule (env : Environment) (name : Name) : Option Name :=
  match env.getModuleIdxFor? name with
  | some idx =>
    let moduleName := env.header.moduleNames[idx.toNat]!
    if (`FileSystem).isPrefixOf moduleName then some moduleName else none
  | none => none

def isFront (env : Environment) (name : Name) : Bool :=
  match ownModule env name with
  | some m => !name.isInternal && !isReservedName env name && (m == `FileSystem.Theorems || m == `FileSystem.Controls)
  | none => false

elab "#audit_file-system" : command => do
  let env ← getEnv
  let own := env.constants.fold (init := #[]) fun acc name info =>
    if (ownModule env name).isSome then acc.push (name, info) else acc
  let mut theorems : Nat := 0
  let mut rejected : Array String := #[]
  for (name, info) in own do
    if !name.isInternal && info.isUnsafe then rejected := rejected.push s!"{name} is unsafe"
    if !name.isInternal && info.isPartial then rejected := rejected.push s!"{name} is partial"
    if let .thmInfo _ := info then
      theorems := theorems + 1
      let axioms ← liftCoreM (collectAxioms name)
      for a in axioms do
        if !allowedAxioms.contains a then rejected := rejected.push s!"{name} rests on {a}"
  if !rejected.isEmpty then
    throwError "audit failed:\n{String.intercalate "\n" rejected.toList}"
  logInfo m!"AUDIT PASSED: {own.size} declarations, {theorems} theorems, standard axioms only"

elab "#print_statements" : command => do
  let env ← getEnv
  let front := env.constants.fold (init := #[]) fun acc name info =>
    match info with
    | .thmInfo val => if isFront env name then acc.push (name, val.type) else acc
    | _ => acc
  let sorted := front.qsort fun a b => a.1.toString < b.1.toString
  for (name, type) in sorted do
    let text ← liftTermElabM (Meta.ppExpr type)
    IO.println s!"{name}\n  {text}\n"

#audit_file-system
#print_statements
