import Mathlib.Order.Lattice
import RoundTrip
/-! The trial of one lemma, `sup_le`, in both directions, and three edits of its LaTeX. -/
open Lean Elab Command RoundTrip

def report (o n : Name) : CommandElabM Unit := do
  let some a := (← getEnv).find? o | IO.println s!"  {o}: not found"
  let some b := (← getEnv).find? n | IO.println s!"  {n}: not made"
  let d := compare a b
  IO.println s!"  {n} against {o}: same type {d.types}, same binder kinds {d.binders}, same names {d.names}, same universes {d.levels}"
  let ax ← liftCoreM <| collectAxioms n
  IO.println s!"  axioms used by {n}: {ax.toList}"

def back (tex pre : String) : CommandElabM Unit := do
  match ofTex tex with
  | .error e => IO.println s!"  not read: {e}"
  | .ok (st, ex) => match toLean st ex pre with
    | .error e => IO.println s!"  not read: {e}"
    | .ok src =>
      IO.println src
      match ← runLean src with
      | [] => IO.println "  Lean accepts it."
      | es => for e in es do IO.println s!"  Lean refuses it: {e}"

run_cmd do
  let some root ← IO.getEnv "MATHLIB" | throwError "set MATHLIB"
  let (tex, src) ← toTex root `sup_le
  IO.println s!"==== 1. The lemma in Mathlib\n{src.text}\n\n==== 2. Lean to LaTeX\n{tex}"
  if let some out ← IO.getEnv "TEXOUT" then IO.FS.writeFile out tex
  IO.println "==== 3. LaTeX to Lean (only the LaTeX above is read)"
  back tex "Back."
  IO.println "\n==== 4. Comparison with Mathlib"
  report `sup_le `Back.sup_le
  report `le_inf `Back.le_inf
  IO.println "\n==== 5. Edits of the LaTeX"
  let edits := [
    ("the conclusion is reworded as b v a", "then $a\\vee b\\le c$", "then $b\\vee a\\le c$"),
    ("a hypothesis is deleted", "$a\\le c$ and $b\\le c$, then", "$a\\le c$, then"),
    ("an undeclared letter d", "then $a\\vee b\\le c$", "then $a\\vee b\\le d$"),
    ("a sentence outside the grammar", "Let $L$ be a join-semilattice", "Suppose $L$ is some join-semilattice"),
    ("another class, a lattice", "join-semilattice", "lattice")]
  let mut i := 1
  for (what, a, b) in edits do
    IO.println s!"--- {what}"
    back (tex.replace a b) s!"Edit{i}."
    i := i + 1
  IO.println "\n==== 6. Control: the comparison must notice the edit that Lean accepted"
  report `sup_le `Edit5.sup_le
