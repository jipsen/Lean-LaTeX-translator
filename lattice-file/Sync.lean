import Write
/-! Which side changed? Compares a LaTeX file that may have been edited with a fresh print of the Lean file.
The stamps at the end of the edited file say what each item was when it was printed.
Usage: lean --run Sync.lean fresh.tex edited.tex -/
open TwoWay

def readTex (f : System.FilePath) : IO (List Item × List (String × String)) := do
  let s ← IO.FS.readFile f
  let b := match splitAt1 s "\\maketitle" with | some (_, r) => r | none => s
  match readFile b with
  | .error e => throw (.userError s!"{f} is not read: {e}")
  | .ok l => return (l, stampsOf s)

/-- what an item says, part by part -/
def aspects (i : Item) : List (String × String) :=
  [("attributes", i.attr), ("remark in the docstring", i.doc.getD "")] ++ match i.body with
  | .st s p => [("sentence", s.sentence), ("options", toString s.options ++ i.prio ++ toString i.prot ++ toString i.abbr), ("Lean proof", p)]
  | _ => [("text", i.core.tex)]

inductive Who | same | tex | lean | both deriving BEq
/-- the stamp when the LaTeX was printed, the stamp now in Lean, the stamp now in the LaTeX -/
def who (was lean tex : Option String) : Who :=
  if lean == tex then .same else if was == lean then .tex else if was == tex then .lean else .both

def main (args : List String) : IO UInt32 := do
  let [fresh, edited] := args | IO.eprintln "usage: fresh.tex edited.tex"; return 2
  try
    let (a, _) ← readTex fresh
    let (b, st) ← readTex edited
    let ka := keys a; let kb := keys b
    let all := ka.map (·.1) ++ (kb.map (·.1)).filter fun k => (ka.lookup k).isNone
    let mut count : List Who := []
    for k in all do
      let x := ka.lookup k; let y := kb.lookup k
      let w := who (st.lookup k) (x.map stamp) (y.map stamp)
      count := w :: count
      if w == .same then continue
      let side := match w with | .tex => "LaTeX changed" | .lean => "Lean changed" | _ => "BOTH changed"
      match x, y with
      | some x, some y =>
        let what := ", ".intercalate (((aspects x).zip (aspects y)).filterMap fun (p, q) => if p.2 == q.2 then none else some p.1)
        IO.println s!"{side}: {k} ({what})"
        if let (.st s _, .st t _) := (x.body, y.body) then
          if s.sentence != t.sentence then IO.println s!"    Lean:  {s.sentence}\n    LaTeX: {t.sentence}"
      | none, _ => IO.println s!"{side}: {k} is only in the LaTeX"
      | _, none => IO.println s!"{side}: {k} is only in Lean"
    let n (w : Who) := (count.filter (· == w)).length
    IO.println s!"unchanged {n .same}, changed in the LaTeX {n .tex}, changed in Lean {n .lean}, changed in both {n .both}"
    if n .tex > 0 && n .lean + n .both == 0 then IO.println "The LaTeX leads: turn it into Lean."
    if n .lean > 0 && n .tex + n .both == 0 then IO.println "Lean leads: print the LaTeX again."
    if n .both > 0 || (n .tex > 0 && n .lean > 0) then IO.println "Both files have changes: carry one side's changes over before you write either file."
    return 0
  catch e =>
    IO.eprintln (toString e)
    return 1
