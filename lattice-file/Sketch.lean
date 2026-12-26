import Print
/-! # Proof sketches, for the reader only
Which results a Lean proof names, how it argues, and the steps of a `calc`. The sketch is computed
from the Lean proof, marked as generated, and skipped when the LaTeX is read. -/
open Lean Meta Elab Command

namespace TwoWay

/-- the names in a piece of source, with every part of a dotted name -/
def tokens (s : String) : List String :=
  let cs := s.toList.map fun c => if c.isAlphanum || c == '_' || c == '\'' || c == '.' || c.toNat > 127 && !"⟨⟩←↦·▸‹›≤≥⊔⊓∧∨→↔∀∃".contains c then c else ' '
  ((String.ofList cs).splitOn " ").flatMap (·.splitOn ".") |>.filter (· != "")
def noComments (s : String) : String := "\n".intercalate ((s.splitOn "\n").map fun l => (l.splitOn "--").head!)

/-- for a name of the file: the word for it and the item that states it -/
abbrev Refs := List (String × String × String)
def refsOf (items : List Item) : Refs := items.flatMap fun i =>
  if i.name == "" then [] else
  let w := match i.kind with | "def" => "Construction" | "instance" => "Proposition" | "class" => "Definition" | "code" => "Item" | "alias" => "Names" | _ => "Lemma"
  let own := (i.name, w, i.name)
  let d := match i.dual with | some (n, _) => [(n, s!"the dual of {w}", i.name)] | none => []
  let fs := match i.body with | .cls _ _ _ _ fs => fs.map fun f => (i.name ++ "." ++ f.name, w, i.name) | .alias2 _ a b => [(a, w, i.name), (b, w, i.name)] | _ => []
  own :: d ++ fs

def silent : List Name := [`Eq, `Iff, `And, `Or, `LE, `LT, `Exists, `Ne, `Trans, `HEq, `True, `False, `Not, `GE, `GT, `Monotone.dual, `Antitone.dual]
/-- results that a proof term uses and its source names -/
def cited (refs : Refs) (toks : List String) (self : Name) (e : Expr) : MetaM (List String) := do
  let env ← getEnv
  let mut out : List String := []
  for n in e.getUsedConstants do
    if n == self || n.isInternal || silent.contains n.getPrefix then continue
    unless (env.find? n matches some (.thmInfo _)) && toks.contains n.getString! do continue
    let t := match refs.lookup n.toString with
      | some (w, l) => s!"\\leancite\{{w}}\{{l}}" | none => s!"\\leanname\{{n}}"
    unless out.contains t do out := out ++ [t]
  return out
def listTex (l : List String) : String := match l with
  | [] => "" | [a] => a | _ => ", ".intercalate l.dropLast ++ " and " ++ l.getLast!

/-- the steps of a `calc` at the top of a proof -/
partial def chain (e : Expr) : MetaM (Option (List (Expr × Expr))) := do
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``Trans.trans, args) =>
    if args.size < 12 then return none
    let h1 := args[args.size - 2]!; let h2 := args[args.size - 1]!
    let a := (← chain h1).getD [(← instantiateMVars (← inferType h1), h1)]
    return some (a ++ [(← instantiateMVars (← inferType h2), h2)])
  | _ => return none

def sketch (refs : Refs) (i : Item) : MetaM String := do
  let .st s proof := i.body | return ""
  unless i.kind == "theorem" do return ""
  let some c := (← getEnv).find? i.name.toName | return ""
  let some v := c.value? (allowOpaque := true) | return ""
  let src := noComments proof
  let toks := tokens src
  if toks == ["rfl"] then return "By definition."
  let has (l : List String) := l.any toks.contains
  let how := (if has ["cases", "rcases", "obtain", "split_ifs", "elim", "match", "by_cases", "rintro"] || (src.splitOn "if h").length > 1 then ["a distinction of cases"] else []) ++
    (if has ["simp", "simpa"] then ["simplification"] else []) ++ (if has ["grind"] then ["an automatic search"] else []) ++
    (if has ["rw", "rwa"] then ["rewriting"] else [])
  let names ← cited refs toks c.name v
  -- a chain of equations
  if toks.contains "calc" then
    let t ← lambdaTelescope v fun xs b => do
      let some steps ← chain b | return none
      let mut cars : List (FVarId × String) := []; let mut ls := s.cars.map (·.1)
      for x in xs do if (← inferType x).isSort then
        cars := cars ++ [(x.fvarId!, ls.head?.getD "L")]; ls := ls.drop 1
      let mut out := ""; let mut first := true
      for (t, h) in steps do
        try
          let .bin op _ l r ← (fm t).run { cars } | return none
          let why ← cited refs toks c.name h
          out := out ++ (if first then l.tex else "") ++ "&" ++ (symL op).get!.tex ++ " " ++ r.tex ++
            "&&" ++ (if why.isEmpty then "" else "\\text{by " ++ listTex why ++ "}") ++ "\\\\"
          first := false
        catch _ => return none
      return some out
    if let some t := t then return "\\leanchain{" ++ String.ofList (t.toList.take (t.length - 2)) ++ "}"
  if names.isEmpty && how.isEmpty then return ""
  if names.isEmpty then return s!"By {listTex how}."
  return s!"From {listTex names}" ++ (if how.isEmpty then "." else s!", by {listTex how}.")

end TwoWay
