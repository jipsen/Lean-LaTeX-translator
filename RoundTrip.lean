import Lean
/-!
# RoundTrip: a trial of a two-way Lean ⇄ LaTeX format

One statement of Mathlib goes Lean → LaTeX → Lean, and Lean compares the result with the
original declaration. Both directions use the same tables and the same middle form `Stmt`.

* `toTex`  : reads the compiled declaration (`Expr`) and its attributes and proof (`Syntax`).
* `ofTex`  : parses the LaTeX sentence with a fixed grammar. No match means an error, never a guess.
* `compare`: checks names, binder kinds, universes and types against the original.

This is a trial, not the tool: it covers elements of one or more carriers, hypotheses, and
statements built from the symbols in `symbols`.
-/
open Lean Meta Elab Command

namespace RoundTrip

/-! ## The two-way tables -/

/-- How tightly a symbol binds. A child is bracketed unless it is of a strictly tighter class. -/
inductive Cls | oper | rel | conn deriving BEq, Inhabited
def Cls.rank : Cls → Nat | .oper => 3 | .rel => 2 | .conn => 1

structure Sym where
  lean : String
  tex  : String
  cls  : Cls
  deriving Inhabited

/-- Lean symbol ⇄ LaTeX symbol. Each column has no repeats (checked below). -/
def symbols : List Sym := [
  ⟨"⊔", "\\vee", .oper⟩, ⟨"⊓", "\\wedge", .oper⟩,
  ⟨"≤", "\\le", .rel⟩, ⟨"<", "<", .rel⟩, ⟨"≥", "\\ge", .rel⟩, ⟨">", ">", .rel⟩,
  ⟨"=", "=", .rel⟩, ⟨"≠", "\\ne", .rel⟩,
  ⟨"∧", "\\mathbin{\\&}", .conn⟩, ⟨"∨", "\\mathbin{\\mathrm{or}}", .conn⟩,
  ⟨"→", "\\Rightarrow", .conn⟩, ⟨"↔", "\\Leftrightarrow", .conn⟩]

/-- Mathlib class ⇄ noun phrase (article, noun). -/
def nouns : List (Name × String × String) := [
  (`SemilatticeSup, "a", "join-semilattice"), (`SemilatticeInf, "a", "meet-semilattice"),
  (`Lattice, "a", "lattice"), (`DistribLattice, "a", "distributive lattice"),
  (`Preorder, "a", "preordered set"), (`PartialOrder, "a", "partially ordered set"),
  (`LinearOrder, "a", "linearly ordered set")]

/-- Preferred carrier letters, by class. -/
def letters : List (Name × List String) := [(`Preorder, ["P","Q"]), (`PartialOrder, ["P","Q"])]
def defaultLetters : List String := ["L","M","N","K"]

def noDup (l : List String) : Bool := l.eraseDups.length == l.length
/-- info: true -/
#guard_msgs in #eval noDup (symbols.map (·.lean)) && noDup (symbols.map (·.tex))
  && noDup (nouns.map (·.2.2))

/-! ## The middle form -/

structure Stmt where
  /-- (letter in the PDF, class) -/
  carriers : Array (String × Name) := #[]
  /-- (variable, letter of its carrier) -/
  elems : Array (String × String) := #[]
  /-- (Lean name if it has one, formula in LaTeX) -/
  hyps : Array (Option String × String) := #[]
  /-- conclusion: sides of an "if and only if", each a list joined by "and", in LaTeX -/
  concl : Array (Array String) := #[]
  deriving Inhabited

/-- What the sentence does not say. A field is written only where the default is wrong. -/
structure Extra where
  name : String := ""
  attr : String := ""
  /-- variables whose binder is not the default one -/
  implicit : List String := []
  explicit : List String := []
  order : List String := []
  universes : List String := []
  /-- letter ⇄ Lean name of the carrier -/
  carriers : List (String × String) := []
  proof : String := ""
  deriving Inhabited

/-! ## Defaults -/

def isLetterTok (c : Char) : Bool := c.isAlpha
/-- Tokens of a formula: `\commands` (with one brace group for `\mathbin{…}`), names, signs. -/
partial def mathToks (s : List Char) : List String :=
  match s with
  | [] => []
  | c :: cs =>
    if c.isWhitespace then mathToks cs
    else if c == '\\' then
      let w := cs.takeWhile Char.isAlpha
      let rest := cs.drop w.length
      if w == "mathbin".toList then
        let rec grab (d : Nat) (acc : List Char) : List Char → List Char × List Char
          | [] => (acc.reverse, [])
          | '{' :: r => grab (d+1) ('{' :: acc) r
          | '}' :: r => if d ≤ 1 then (('}' :: acc).reverse, r) else grab (d-1) ('}' :: acc) r
          | x :: r => grab d (x :: acc) r
        let (g, r) := grab 0 [] rest
        ("\\mathbin" ++ String.ofList g) :: mathToks r
      else ("\\" ++ String.ofList w) :: mathToks rest
    else if c.isAlpha then
      let w := c :: cs.takeWhile (fun x => x == '\'' || x == '_' || x.isDigit)
      String.ofList w :: mathToks (cs.drop (w.length - 1))
    else c.toString :: mathToks cs

/-- `x` is implicit by default iff an explicit hypothesis mentions it, or the conclusion is
not an equation (an `=` outermost in the only formula). This is Mathlib's usual habit. -/
def defaultImplicit (st : Stmt) (x : String) : Bool :=
  st.hyps.any (fun h => (mathToks h.2.toList).contains x) ||
  !(st.concl.size == 1 && st.concl[0]!.size == 1 && (mathToks st.concl[0]![0]!.toList).contains "=")

def defaultOrder (st : Stmt) : List String :=
  st.elems.toList.map (·.1) ++ st.hyps.toList.filterMap (·.1)

/-! ## Lean → LaTeX -/

partial def texTerm (ren : List (String × String)) (stx : Syntax) : MetaM (String × Cls) := do
  let strict (r : String × Cls) (c : Cls) := if r.2.rank > c.rank then r.1 else "(" ++ r.1 ++ ")"
  match stx with
  | .ident _ _ n _ =>
    let s := n.eraseMacroScopes.toString
    return ((ren.lookup s).getD s, .oper)
  | .node _ k args =>
    if k == `Lean.Parser.Term.paren then texTerm ren args[1]!
    else if args.size == 3 && args[1]!.isAtom then
      let op := args[1]!.getAtomVal.trimAscii.toString
      let some s := symbols.find? (·.lean == op) | throwError "no LaTeX for the symbol {op}"
      let atom (t : Syntax) := t.isIdent
      let l ← texTerm ren args[0]!; let r ← texTerm ren args[2]!
      let l' := if atom args[0]! then l.1 else strict l s.cls
      let r' := if atom args[2]! then r.1 else strict r s.cls
      let glue := if s.tex.startsWith "\\" then " " else ""
      return (l' ++ s.tex ++ glue ++ r', s.cls)
    else throwError "no LaTeX for the construction {k}"
  | _ => throwError "no LaTeX for {stx}"

def formula (ren : List (String × String)) (e : Expr) : MetaM String := do
  return (← texTerm ren (← PrettyPrinter.delab e)).1

def conj (ren : List (String × String)) (e : Expr) : MetaM (Array String) := do
  let rec go (fuel : Nat) (e : Expr) : MetaM (Array String) := do
    match fuel, e.and? with
    | f+1, some (a, b) => return #[← formula ren a] ++ (← go f b)
    | _, _ => return #[← formula ren e]
  go 50 e

/-- Read a statement. Fails on anything the trial format has no words for. -/
def toStmt (lvls : List Name) (type : Expr) : MetaM (Stmt × Extra) :=
  forallTelescope type fun xs body => do
    let mut st : Stmt := {}
    let mut ex : Extra := { universes := lvls.map toString }
    let mut kinds : List (String × Bool) := []
    let mut order : List String := []
    let mut ren : List (String × String) := []
    let mut anon := false
    -- carriers first, to know their classes
    let mut pending : List (FVarId × String) := []
    for x in xs do
      let d ← x.fvarId!.getDecl
      let nm := d.userName.eraseMacroScopes.toString
      let anonName := d.userName.hasMacroScopes
      if d.type.isSort && !d.type.isProp then
        unless d.binderInfo == .implicit do throwError "explicit carrier {nm}"
        pending := pending ++ [(x.fvarId!, nm)]
      else if d.binderInfo.isInstImplicit then
        let .app (.const c _) (.fvar f) := d.type | throwError "instance {d.type}"
        let some nmC := pending.lookup f | throwError "instance {d.type}"
        unless nouns.any (·.1 == c) do throwError "no noun for the class {c}"
        if ren.any (·.1 == nmC) then throwError "two classes on one carrier"
        let pool := (letters.lookup c).getD defaultLetters
        let some l := pool.find? (fun l => !(ren.any (·.2 == l))) | throwError "too many carriers"
        ren := ren ++ [(nmC, l)]
        st := { st with carriers := st.carriers.push (l, c) }
      else if ← isProp d.type then
        unless d.binderInfo == .default do throwError "hypothesis {nm} is not explicit"
        let f ← formula ren d.type
        if anonName then anon := true
        else
          if anon then throwError "named hypothesis after an unnamed one"
          order := order ++ [nm]
        st := { st with hyps := st.hyps.push (if anonName then none else some nm, f) }
      else
        let .fvar f := d.type | throwError "variable {nm} of type {d.type}"
        let some l := (pending.lookup f).bind (fun nm => ren.lookup nm) | throwError "variable {nm} of a type with no class"
        if anon then throwError "variable after an unnamed hypothesis"
        st := { st with elems := st.elems.push (nm, l) }
        kinds := kinds ++ [(nm, d.binderInfo == .implicit)]
        unless d.binderInfo == .implicit || d.binderInfo == .default do throwError "strict-implicit {nm}"
        order := order ++ [nm]
    unless pending.length == st.carriers.size do throwError "a type with no class"
    let concl ← match body.iff? with
      | some (a, b) => pure #[← conj ren a, ← conj ren b]
      | none => pure #[← conj ren body]
    st := { st with concl }
    ex := { ex with
      carriers := ren.map fun (a, b) => (b, a)
      implicit := kinds.filterMap fun (x, i) => if i && !defaultImplicit st x then some x else none
      explicit := kinds.filterMap fun (x, i) => if !i && defaultImplicit st x then some x else none
      order := if order == defaultOrder st then [] else order }
    return (st, ex)

def Stmt.sentence (st : Stmt) : String := Id.run do
  let mut s := ""
  let mut parts : List String := []
  for (l, c) in st.carriers do
    let (_, art, noun) := (nouns.find? (·.1 == c)).get!
    parts := parts ++ [s!"${l}$ be {art} {noun}"]
    let es := (st.elems.toList.filter (·.2 == l)).map (·.1)
    unless es.isEmpty do parts := parts ++ [s!"${",".intercalate es}\\in {l}$"]
  unless parts.isEmpty do s := "Let " ++ " and let ".intercalate parts ++ ". "
  let side (c : Array String) := " and ".intercalate (c.toList.map fun f => s!"${f}$")
  let concl := " if and only if ".intercalate (st.concl.toList.map side)
  let hyp (h : Option String × String) := s!"${h.2}$" ++ (match h.1 with | some n => s!" \\leanhyp\{{n}}" | none => "")
  if st.hyps.isEmpty then s := s ++ (if s.isEmpty then "" else "Then ") ++ concl ++ "."
  else s := s ++ "If " ++ " and ".intercalate (st.hyps.toList.map hyp) ++ ", then " ++ concl ++ "."
  return s

def Extra.options (e : Extra) : String :=
  let l (k : String) (v : List String) := if v.isEmpty then [] else [s!"{k}=\{{",".intercalate v}}"]
  ", ".intercalate ([s!"name=\{{e.name}}"] ++ (if e.attr.isEmpty then [] else [s!"attr=\{{e.attr}}"])
    ++ l "implicit" e.implicit ++ l "explicit" e.explicit ++ l "order" e.order)

/-- The lemma as LaTeX. `dual` is printed for the reader and skipped on the way back. -/
def emit (st : Stmt) (ex : Extra) (dual : Option (String × String)) : String :=
  let letters := ",".intercalate (ex.carriers.map fun (a, b) => s!"{a}={b}")
  s!"\\leannames\{{letters}}\{{",".intercalate ex.universes}}\n" ++
  s!"\\begin\{leanlemma}[{ex.options}]\n{st.sentence}\n" ++
  (match dual with
   | some (n, t) => s!"\\leangenerated\{\\leandual\{{n}}\{{t}}}\n" | none => "") ++
  "\\end{leanlemma}\n\\begin{leanproof}\n" ++ ex.proof ++ "\n\\end{leanproof}\n"

/-! ## LaTeX → Lean -/

inductive Tok | w (s : String) | m (s : String) | p (c : Char) | h (s : String) deriving BEq, Repr
def Tok.show : Tok → String | .w s => s | .m s => s!"${s}$" | .p c => c.toString | .h s => s!"({s})"

abbrev P := StateT (List Tok) (Except String)

partial def lexText : List Char → Except String (List Tok)
  | [] => .ok []
  | '$' :: cs => do
    let f := cs.takeWhile (· != '$')
    if (cs.drop f.length).isEmpty then throw "a formula is not closed"
    return .m (String.ofList f) :: (← lexText (cs.drop (f.length + 1)))
  | '\\' :: cs => do
    let w := String.ofList (cs.takeWhile Char.isAlpha)
    let rest := cs.drop w.length
    match w, rest with
    | "leanhyp", '{' :: r =>
      let n := r.takeWhile (· != '}')
      return .h (String.ofList n) :: (← lexText (r.drop (n.length + 1)))
    | _, _ => throw s!"the command \\{w} has no meaning in a statement"
  | c :: cs => do
    if c.isWhitespace then lexText cs
    else if c == ',' || c == '.' then return .p c :: (← lexText cs)
    else
      let w := (c :: cs).takeWhile fun x => !x.isWhitespace && x != ',' && x != '.' && x != '$' && x != '\\'
      return .w (String.ofList w) :: (← lexText ((c :: cs).drop w.length))

def fail {α} (want : String) : P α := do
  let ctx := " ".intercalate (((← get).take 6).map Tok.show)
  throw s!"expected {want}, found: {if ctx.isEmpty then "the end" else ctx}"
def peek : P (Option Tok) := return (← get).head?
def tryToks (ts : List Tok) : P Bool := do
  if ts.isPrefixOf (← get) then set ((← get).drop ts.length); return true else return false
def need (ts : List Tok) (want : String) : P Unit := do unless ← tryToks ts do fail want
def math (want : String) : P String := do
  match ← get with | .m s :: r => set r; return s | _ => fail want
def words (s : String) : List Tok := (s.splitOn " ").map .w

def noun : P Name := do
  for (c, art, n) in nouns do
    if ← tryToks (words s!"{art} {n}") then return c
  fail "a noun of the table (for example: a join-semilattice)"

partial def lets (st : Stmt) : P Stmt := do
  let f ← math "a formula after Let"
  let st ← if ← tryToks [.w "be"] then
      pure { st with carriers := st.carriers.push (f, ← noun) }
    else match f.splitOn "\\in" with
      | [xs, l] =>
        let l := l.trimAscii.toString
        unless st.carriers.any (·.1 == l) do throw s!"{l} is not declared as a carrier"
        pure { st with elems := st.elems ++ ((xs.splitOn ",").map fun x => (x.trimAscii.toString, l)).toArray }
      | _ => throw s!"cannot read the declaration ${f}$"
  if ← tryToks [.w "and", .w "let"] then lets st
  else if ← tryToks [.p '.', .w "Let"] then lets st
  else need [.p '.'] "a full stop"; return st

partial def hyps (acc : Array (Option String × String)) : P (Array (Option String × String)) := do
  let f ← math "a hypothesis"
  let n ← match ← get with | .h s :: r => set r; pure (some s) | _ => pure none
  if ← tryToks [.w "and"] then hyps (acc.push (n, f)) else return acc.push (n, f)

partial def side (acc : Array String) : P (Array String) := do
  let f ← math "a formula"
  if ← tryToks [.w "and"] then side (acc.push f) else return acc.push f

def statement : P Stmt := do
  let mut st : Stmt := {}
  if ← tryToks [.w "Let"] then st ← lets st
  if ← tryToks [.w "If"] then
    st := { st with hyps := ← hyps #[] }
    need [.p ',', .w "then"] "\", then\""
  else discard <| tryToks [.w "Then"]
  let a ← side #[]
  let concl ← if ← tryToks (words "if and only if") then pure #[a, ← side #[]] else pure #[a]
  need [.p '.'] "a full stop"
  unless (← get).isEmpty do fail "the end of the statement"
  return { st with concl }

/-- Take a balanced `{…}` or `[…]` group. -/
partial def group (o c : Char) (s : List Char) : Except String (String × List Char) :=
  match s with
  | x :: r => if x != o then throw s!"expected {o}" else
    let rec go (d : Nat) (acc : List Char) : List Char → Except String (String × List Char)
      | [] => throw s!"{o} is not closed"
      | y :: r => if y == c then (if d == 0 then .ok (String.ofList acc.reverse, r) else go (d-1) (y::acc) r)
                  else go (if y == o then d+1 else d) (y::acc) r
    go 0 [] r
  | [] => throw s!"expected {o}"

partial def optionList (s : List Char) : Except String (List (String × String)) := do
  let s := s.dropWhile fun c => c.isWhitespace || c == ','
  if s.isEmpty then return []
  let k := s.takeWhile (· != '=')
  let (v, r) ← group '{' '}' (s.drop (k.length + 1))
  return (String.ofList k, v) :: (← optionList r)

/-- Drop `\leangenerated{…}`: printed for the reader, computed from Lean. -/
partial def dropGenerated (s : String) : Except String String := do
  match s.splitOn "\\leangenerated" with
  | [a] => return a
  | a :: rest =>
    let (_, r) ← group '{' '}' ("\\leangenerated".intercalate rest).toList
    return a ++ (← dropGenerated (String.ofList r))
  | [] => return s

def between (s o c : String) : Except String (String × String) := do
  let _ :: rest := s.splitOn o | throw s!"no {o}"
  if rest.isEmpty then throw s!"no {o}"
  let body := o.intercalate rest
  let a :: after := body.splitOn c | throw s!"no {c}"
  if after.isEmpty then throw s!"no {c}"
  return (a, c.intercalate after)

def list (s : String) : List String :=
  (s.splitOn ",").filterMap fun x => let x := x.trimAscii.toString; if x.isEmpty then none else some x

def ofTex (s : String) : Except String (Stmt × Extra) := do
  let _ :: r1 := s.splitOn "\\leannames" | throw "no \\leannames"
  let (cs, r) ← group '{' '}' ("\\leannames".intercalate r1).toList
  let (us, _) ← group '{' '}' r
  let (body, rest) ← between s "\\begin{leanlemma}" "\\end{leanlemma}"
  let (opts, text) ← group '[' ']' body.toList
  let o ← optionList opts.toList
  for (k, _) in o do
    unless ["name","attr","implicit","explicit","order"].contains k do throw s!"unknown option {k}"
  let g k := (o.lookup k).getD ""
  let toks ← lexText (← dropGenerated (String.ofList text)).toList
  let (st, _) ← statement.run toks
  let (proof, _) ← between rest "\\begin{leanproof}\n" "\n\\end{leanproof}"
  let cs := (list cs).filterMap fun x => match x.splitOn "=" with
    | [a, b] => some (a, b)
    | _ => none
  let ex : Extra := {
    name := g "name"
    attr := g "attr"
    implicit := list (g "implicit")
    explicit := list (g "explicit")
    order := list (g "order")
    universes := list us
    carriers := cs
    proof := proof }
  return (st, ex)

/-- A formula as Lean text: token by token through the table, so Lean's own precedences apply. -/
def leanFormula (ex : Extra) (vars : List String) (f : String) : Except String String := do
  let ts ← (mathToks f.toList).mapM fun t => do
    if let some s := symbols.find? (·.tex == t) then return s.lean
    if t == "(" || t == ")" then return t
    if vars.contains t then return t
    if let some a := ex.carriers.lookup t then return a
    if t.startsWith "\\" then throw s!"{t} is not in the symbol table"
    throw s!"{t} is not declared"
  return " ".intercalate ts

/-- The whole declaration as Lean source, under the name `pre ++ name`. -/
def toLean (st : Stmt) (ex : Extra) (pre : String) : Except String String := do
  let vars := st.elems.toList.map (·.1)
  let lf := leanFormula ex vars
  let mut s := if ex.attr.isEmpty then "" else s!"@[{ex.attr}]\n"
  s := s ++ s!"theorem {pre}{ex.name}"
  unless ex.universes.isEmpty do s := s ++ ".{" ++ ", ".intercalate ex.universes ++ "}"
  let mut us := ex.universes
  for (l, c) in st.carriers do
    let a := (ex.carriers.lookup l).getD l
    let u :: us' := us | throw "not enough universe names"
    us := us'
    s := s ++ s!" \{{a} : Type {u}} [{c} {a}]"
  for x in (if ex.order.isEmpty then defaultOrder st else ex.order) do
    if let some (_, l) := st.elems.find? (·.1 == x) then
      let imp := ex.implicit.contains x || (defaultImplicit st x && !ex.explicit.contains x)
      let a := (ex.carriers.lookup l).getD l
      s := s ++ (if imp then s!" \{{x} : {a}}" else s!" ({x} : {a})")
    else if let some (_, f) := st.hyps.find? (·.1 == some x) then s := s ++ s!" ({x} : {← lf f})"
    else throw s!"{x} in order= is not declared"
  s := s ++ " :\n    "
  -- unnamed hypotheses are arrows, so no named hypothesis may follow one
  let tail := st.hyps.toList.dropWhile (·.1.isSome)
  if tail.any (·.1.isSome) then throw "a hypothesis with a name follows one without a name"
  for (_, f) in tail do s := s ++ s!"({← lf f}) → "
  let sides ← st.concl.toList.mapM fun c => do
    return " ∧ ".intercalate (← c.toList.mapM fun f => return s!"({← lf f})")
  s := s ++ (if sides.length > 1 then "(" ++ " ↔ ".intercalate (sides.map fun x => s!"({x})") ++ ")"
    else sides.head!)
  return s ++ " " ++ ex.proof

/-! ## Reading the source of a declaration -/

structure Source where
  attr : String
  proof : String
  text : String

partial def findNode (k : Name → Bool) (s : Syntax) : Option Syntax :=
  if k s.getKind then some s else s.getArgs.findSome? (findNode k)

def srcOf (s : Syntax) : String := ((s.getSubstring? false false).map (·.toString)).getD ""

def source (root : System.FilePath) (n : Name) : CommandElabM Source := do
  let some r ← findDeclarationRanges? n | throwError "no source range for {n}"
  let some i := (← getEnv).getModuleIdxFor? n | throwError "{n} is not imported"
  let mod := (← getEnv).header.moduleNames[i.toNat]!
  let file := modToFilePath root mod "lean"
  let lines := (← IO.FS.readFile file).splitOn "\n"
  let ls := (lines.drop (r.range.pos.line - 1)).take (r.range.endPos.line - r.range.pos.line + 1)
  let text := "\n".intercalate ls
  match Parser.runParserCategory (← getEnv) `command text with
  | .error e => throwError "cannot parse the source: {e}"
  | .ok stx =>
    let some th := findNode (· == ``Parser.Command.theorem) stx | throwError "not a theorem"
    let some id := findNode (· == ``Parser.Command.declId) th | throwError "no name"
    unless (id[0].getId).isSuffixOf n do throwError "generated from {id[0].getId}"
    let attr := match findNode (· == ``Parser.Term.attributes) stx with
      | some a => srcOf a[1] | none => ""
    return { attr, proof := srcOf th[3], text }

/-! ## Comparison -/

structure Diff where
  types : Bool
  binders : Bool
  names : Bool
  levels : Bool

partial def binderList : Expr → List (Name × BinderInfo)
  | .forallE n _ b i => (n, i) :: binderList b
  | _ => []

def compare (a b : ConstantInfo) : Diff :=
  let x := binderList a.type; let y := binderList b.type
  let nm (l : List (Name × BinderInfo)) := l.map fun (n, _) => if n.hasMacroScopes then `_ else n
  { types := a.type == b.type.instantiateLevelParams b.levelParams (a.levelParams.map .param)
    binders := x.map (·.2) == y.map (·.2)
    names := nm x == nm y
    levels := a.levelParams == b.levelParams }
def Diff.ok (d : Diff) : Bool := d.types && d.binders && d.names && d.levels

def dualName (attr : String) : Option String :=
  -- the explicit name at the end of `to_dual (…) name`
  match attr.splitOn "to_dual" with
  | [_, r] => (((r.splitOn ")").getLast!.splitOn ",").head!.trimAscii.toString |> fun s => if s.isEmpty then none else some s)
  | _ => none

/-- Lean → LaTeX for a declaration of the environment. -/
def toTex (root : System.FilePath) (n : Name) : CommandElabM (String × Source) := do
  let src ← source root n
  let c ← getConstInfo n
  let (st, ex) ← liftTermElabM <| toStmt c.levelParams c.type
  let dual ← match dualName src.attr with
    | none => pure none
    | some d => match (← getEnv).find? d.toName with
      | none => pure none
      | some dc => try
          let (ds, _) ← liftTermElabM <| toStmt dc.levelParams dc.type
          pure (some (d, ds.sentence))
        catch _ => pure none
  return (emit st { ex with name := n.toString, attr := src.attr, proof := src.proof } dual, src)

/-- Elaborate source text as one command and return the error messages. -/
def runLean (text : String) : CommandElabM (List String) := do
  match Parser.runParserCategory (← getEnv) `command text with
  | .error e => return [s!"parse error: {e}"]
  | .ok stx =>
    let old := (← get).messages
    modify ({ · with messages := {} })
    -- proofs are checked now, not in a background task, so their errors are counted
    withScope (fun sc => { sc with opts := sc.opts.setBool `Elab.async false }) do
      withReader ({ · with fileName := "<back>", fileMap := .ofString text }) do
        try elabCommandTopLevel stx catch e => logException e
    let ms := (← get).messages
    modify ({ · with messages := old })
    ms.toList.filterMapM fun m => do
      if m.severity == .error then return some (← m.data.toString) else return none

end RoundTrip
