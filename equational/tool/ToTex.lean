import FromLean
import Read
import Write
/-! `ToTex.lean File.lean Title out.tex`: Lean → LaTeX. Each item is read back before it is written;
one that does not return the same Lean text is printed as Lean code. -/
open TwoWay
def preamble (title src : String) : String := "\\documentclass[11pt]{article}
\\usepackage[margin=1in]{geometry}
\\usepackage[T1]{fontenc}
\\usepackage[utf8]{inputenc}
\\usepackage{lmodern}
\\usepackage{twoway}
\\title{\\vspace{-3.5em}" ++ title ++ "}
\\date{From \\texttt{" ++ esc src ++ "}, printed by Lean}
\\author{}
\\begin{document}
\\maketitle
"
unsafe def main (a : List String) : IO UInt32 := do
  let [src, title, out] := a | IO.eprintln "usage: ToTex.lean File.lean Title out.tex"; return 2
  let (is, _) ← readLean src
  let mut n := 0; let mut code := 0; let mut inLean := 0; let mut parts : List String := []
  for i in is do
    let back := match readTex i.tex with | .ok [j] => i.lean {} == j.lean {} | _ => false
    let j := if back then i else { i with body := .code "the sentence would not read back" (i.lean {}), kind := "", name := "", attr := "", doc := none }
    unless back do IO.println s!"not read back: {i.name}"
    match j.body with | .code .. => code := code + 1 | .raw .. => inLean := inLean + 1 | .thm .. | .df .. | .eqs .. | .wher .. | .struct .. | .ind .. => n := n + 1 | _ => pure ()
    parts := parts ++ [j.tex]
  IO.FS.writeFile out (preamble title src ++ "\n".intercalate parts ++ "\\end{document}\n")
  IO.println s!"{title}: {n} in words, {inLean} in words with the value in Lean code, {code} as Lean code"
  return 0
