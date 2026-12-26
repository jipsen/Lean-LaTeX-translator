import Write
/-! LaTeX → Lean. Reads only the .tex file and writes the whole Lean file.
Usage: lean --run ToLean.lean file.tex new.lean -/
open TwoWay
def readTex (f : System.FilePath) : IO (List Item) := do
  let s ← IO.FS.readFile f
  let s := match splitAt1 s "\\maketitle" with | some (_, r) => r | none => s
  match readFile s with
  | .error e => throw (.userError s!"not read: {e}")
  | .ok l => return l
def main (args : List String) : IO UInt32 := do
  let [tex, out] := args | IO.eprintln "usage: file.tex new.lean"; return 2
  try
    let items ← readTex tex
    IO.FS.writeFile out (fileLean items ++ "\n")
    IO.println s!"items read: {items.length}"
    return 0
  catch e => IO.eprintln (toString e); return 1
