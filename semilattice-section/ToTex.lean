import Mathlib.Order.Lattice
import Print
/-! Lean → LaTeX for lines FIRST to LAST of a file of Mathlib. Every item is read back before it is written. -/
open Lean Elab Command TwoWay

run_cmd do
  let env (v : String) : CommandElabM String := do
    let some x ← IO.getEnv v | throwError "set {v}"
    return x
  let mod := (← env "MODULE").toName
  let first := (← env "FIRST").toNat!; let last := (← env "LAST").toNat!
  let all := (← IO.FS.readFile (modToFilePath (← env "MATHLIB") mod "lean")).splitOn "\n"
  let text := "\n".intercalate ((all.drop (first - 1)).take (last - first + 1))
  let cmds ← match commands (← getEnv) text with | .ok c => pure c | .error e => throwError e
  let mut out := ""; let mut bad := 0
  let mut count : List (String × Nat) := []; let mut skipped := 0; let mut noted := 0; let mut stated := 0
  for c in cmds do
    let what := ((srcOf text c).splitOn "\n").find? (fun l => !(l.startsWith "@[") && !(l.startsWith "/--")) |>.getD ""
    try
      let some i ← item text first mod c | skipped := skipped + 1; continue
      let t := i.tex
      -- read back now: a difference is an error, not a quiet change
      match readFile t with
      | .error e => throwError "its own LaTeX is not read: {e}\n{t}"
      | .ok [j] =>
        unless j.tex == { i with dual := none, says := [] }.tex && j.body == i.body && j.doc == i.doc do throwError "reads back differently:\n{t}\n{j.tex}"
      | .ok _ => throwError "reads back as several items"
      if let .st s _ := i.body then
        stated := stated + 1
        unless s.options.isEmpty do noted := noted + 1
      out := out ++ t ++ "\n"
      count := (i.kind, (count.lookup i.kind).getD 0 + 1) :: count.filter (·.1 != i.kind)
    catch e => bad := bad + 1; IO.println s!"NOT PRINTED: {what}\n   {← e.toMessageData.toString}"
  IO.println s!"commands in the source: {cmds.length}; set-up lines of Lean that need no text: {skipped}; not printed: {bad}"
  IO.println s!"printed: {count.reverse}"
  IO.println s!"statements that needed a note beside the sentence: {noted} of {stated}"
  IO.FS.writeFile (← env "TEXOUT") out
