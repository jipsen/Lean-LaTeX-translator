import Read
/-! Edits of lattice.tex that must be refused, with the message for each. -/
open TwoWay
def edits : List (String × String × String) := [
  ("undeclared letter in a lemma", "then $a\\vee b\\le c$.\n\\leangenerated{\\leandual{le_inf}", "then $a\\vee b\\le d$.\n\\leangenerated{\\leandual{le_inf}"),
  ("undeclared structure under ≤", "$x\\le_{A}y$ if and only if $x\\le_{B}y$ \\leanhyp{H}, then $A=B$", "$x\\le_{A}y$ if and only if $x\\le_{C}y$ \\leanhyp{H}, then $A=B$"),
  ("unknown symbol", "Then $a\\le a\\vee b$", "Then $a\\le a+b$"),
  ("two relations in a row", "Then $b\\le a\\vee b$", "Then $a\\le b\\le a\\vee b$"),
  ("a noun outside the table", "Let $L$ be a set with a join operation", "Let $L$ be a commutative band"),
  ("an axiom with a letter that has no \"for all\"", "for all $a,b\\in L$, $a\\le \\operatorname{sup}(a,b)$", "for all $a\\in L$, $a\\le \\operatorname{sup}(a,b)$"),
  ("an adjective outside the table", "is idempotent", "is self-absorbing"),
  ("a missing full stop", "as join-semilattices.", "as join-semilattices"),
  ("free prose added after a lemma", "Then $b\\le a\\vee b$.", "Then $b\\le a\\vee b$. This is clear."),
  ("text between items", "\\begin{leanalias}[name={le_of_sup_eq'}]", "Next we name the two directions.\n\\begin{leanalias}[name={le_of_sup_eq'}]"),
  ("a set that is not declared", "let $f\\colon L\\to M$ and let $x,y\\in L$", "let $f\\colon L\\to N$ and let $x,y\\in L$"),
  ("a member of a family with the wrong index", "\\prod_{i\\in I}L_{i}", "\\prod_{i\\in I}L_{j}"),
  ("an element of a subset, with two readings", "let $s\\subseteq L$ and let $x,y\\in L$", "let $s\\subseteq L$ and let $x,y\\in s$"),
  ("a function outside the table", "\\operatorname{ofDual}(a)", "\\operatorname{flip}(a)"),
  ("a relation without words", "let $\\le$ on $L$ be total", "let $\\le$ on $L$ be dense"),
  ("an option with an unknown name", "\\begin{leanlemma}[name={inf_le_sup}]", "\\begin{leanlemma}[name={inf_le_sup}, simp={yes}]"),
  ("a lemma without its Lean proof", "\\end{leanlemma}\n\\begin{leanproof}\n:=\n  inf_le_left.trans le_sup_left\n\\end{leanproof}", "\\end{leanlemma}")]
def main : IO UInt32 := do
  let s ← IO.FS.readFile "lattice.tex"
  let some (_, s) := splitAt1 s "\\maketitle" | return 2
  let mut n := 0
  for (what, a, b) in edits do
    let some (x, y) := splitAt1 s a | IO.println s!"{what}: TEXT NOT FOUND"; continue
    match readFile (x ++ b ++ y) with
    | .ok _ => IO.println s!"{what}: ACCEPTED"
    | .error e => n := n + 1; IO.println s!"{what}\n   {e}"
  IO.println s!"refused: {n} of {edits.length}"
  return 0
