import Read
import Write
/-! `ToLean.lean File.tex New.lean`: LaTeX → Lean. -/
open TwoWay
def main (a : List String) : IO UInt32 := do
  let [src, out] := a | IO.eprintln "usage: ToLean.lean File.tex New.lean"; return 2
  match readTex (← IO.FS.readFile src) with
  | .ok is => IO.FS.writeFile out (fileLean is); return 0
  | .error e => IO.eprintln s!"the LaTeX was not understood: {e}"; return 1
