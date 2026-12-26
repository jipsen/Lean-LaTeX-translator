import TwoWay
/-! LaTeX → Lean. Reads only the .tex file, and puts the result in place of lines FIRST to LAST of the original.
Usage: lean --run ToLean.lean file.tex original.lean FIRST LAST new.lean -/
open TwoWay

def main (args : List String) : IO UInt32 := do
  let [tex, orig, a, b, out] := args | IO.eprintln "usage: file.tex original.lean first last new.lean"; return 2
  let s ← IO.FS.readFile tex
  let s := match splitAt1 s "\\maketitle" with | some (_, r) => r | none => s
  match readFile s with
  | .error e => IO.eprintln s!"not read: {e}"; return 1
  | .ok items =>
    let ls := (← IO.FS.readFile orig).splitOn "\n"
    let new := "\n".intercalate (items.map Item.lean)
    IO.FS.writeFile (out ++ ".section") new
    IO.FS.writeFile out ("\n".intercalate (ls.take (a.toNat! - 1)) ++ "\n" ++ new ++ "\n" ++ "\n".intercalate (ls.drop b.toNat!))
    IO.println s!"items read: {items.length}"
    return 0
