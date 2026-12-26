import Words
/-!
# The middle form, and how it is printed as LaTeX

    declaration (`Expr` + source) → Item → LaTeX → Item → Lean source

Anything without words is an error with a reason, never a guess.
-/
open Lean

namespace TwoWay

/-! ## Middle form -/

/-- A formula. `sub` names the structure an operation comes from, as in `x ≤_A y`. -/
inductive Fm where
  | v (n : String)
  /-- a constant such as 1 -/
  | con (n : String)
  /-- a function with a name in the text: `sup(a,b)`, `ofDual(a)`, `π₁(p)` -/
  | ap (f : String) (args : List Fm)
  /-- a function that is itself a variable or a formula: `f(x)`, `(f ∨ g)(i)` -/
  | app (f : Fm) (args : List Fm)
  | bin (op : String) (sub : Option String) (l r : Fm)
  | nrel (op : String) (sub : Option String) (l r : Fm)
  | ite (p a b : Fm)
  | pair (a b : Fm)
  /-- `x ↦ b` -/
  | lam (x : String) (b : Fm)
  /-- `(b)_{i ∈ I}` -/
  | fam (i l : String) (b : Fm)
  /-- an operation by itself -/
  | opn (op : String)
  deriving Inhabited, BEq

/-- A set, that is, a type of Lean. -/
inductive Tp where
  | car (l : String)
  /-- member `L_i` of a family -/
  | mem (l i : String)
  | dual (t : Tp)
  | prod (a b : Tp)
  /-- `∏_{i ∈ I} L_i` -/
  | pi (i idx l : String)
  /-- a set with a name of its own, by its Lean text -/
  | const (n : String)
  /-- `{x ∈ L | P(x)}` -/
  | sub (x : String) (t : Tp) (p : Fm)
  /-- the same, given by the property alone: `{L | P}` -/
  | subP (t : Tp) (p : String)
  | ulift (u : String) (t : Tp)
  | fn (a b : Tp)
  | equiv (a b : Tp)
  | hom (c : Name) (a b : Tp)
  /-- property of elements, relation -/
  | pred (n : Nat) (t : Tp)
  | set (t : Tp)
  | part (c : Name) (t : Tp)
  | binop (t : Tp)
  /-- a structure of class `c` on the set, named by a letter -/
  | str (c : Name) (l : String)
  deriving Inhabited, BEq

/-- Kind of bracket around bound variables: "" explicit, "implicit" `{x}`, "strict" `⦃x⦄`. -/
abbrev BK := String
/-- "for all x, y ∈ …"; the domain is a set or a subset. -/
inductive Dom | ty (t : Tp) | ss (s : String) deriving Inhabited, BEq
structure Qu where
  vs : List String
  dom : Dom
  deriving Inhabited, BEq

inductive At where
  | f (m : Fm)
  | ex (q : Qu) (m : Fm)
  | adj (m : Fm) (a : Name) (on : Option String)
  | all (q : Qu) (hyps : List Fm) (m : Fm) (bk : BK)
  deriving Inhabited, BEq
/-- One side of an "if and only if": parts joined by "and" or by "or". -/
structure Side where
  isOr : Bool := false
  parts : List At
  deriving Inhabited, BEq
/-- for all …, if hyps, then sides -/
structure Ax where
  q : Option Qu := none
  bk : BK := ""
  hyps : List Fm := []
  sides : List Side
  deriving Inhabited, BEq

inductive Co where
  | prop (a : Ax)
  | isA (t : Tp) (cls : Name) (defs : List (Fm × Fm))
  | opIs (op : String) (l : String) (adj : Name)
  | structEq (a b : Tp) (cls : Name)
  deriving Inhabited, BEq

/-- What a binder of Lean says. -/
inductive Bk where
  /-- a set; with an index letter, a family of sets -/
  | car (lean univ : String) (idx : Option String)
  | cls (l : String) (c : Name) (inst : Option String)
  | cond (c : Name) (l rel : String)
  | el (t : Tp)
  | dec
  | hy (a : Ax)
  deriving Inhabited, BEq
structure Bn where
  /-- the letter; for a class or condition a key used by `order=` -/
  name : String
  impl : Bool := true
  k : Bk
  deriving Inhabited, BEq
def Bn.rank (b : Bn) : Nat := match b.k with
  | .car .. => 0 | .cls .. => 1 | .cond .. => 2 | .el (.str ..) => 3 | .el _ => 4 | .dec => 5 | .hy _ => 6

structure St where
  bns : List Bn := []
  anon : List Ax := []
  co : Co
  deriving Inhabited, BEq

structure Field where
  name : String
  doc : Option String := none
  prot : Bool := false
  /-- none: a binary operation -/
  ax : Option Ax
  deriving Inhabited, BEq

inductive Body where
  | st (s : St) (proof : String)
  | cls (parents : List Name) (l lean univ : String) (fields : List Field)
  /-- an empty name is Lean's `_` -/
  | alias2 (of fwd bwd : String)
  /-- Lean commands that the reader does not see -/
  | raw (text : String)
  | header (text : String)
  | heading (level : Nat) (text : String)
  | remark (style text : String)
  /-- a declaration without words: its Lean code -/
  | code (why text : String)
  deriving Inhabited, BEq

structure Item where
  /-- theorem, def, instance, class, alias, command, heading, remark, code, header -/
  kind : String
  name : String := ""
  attr : String := ""
  doc : Option String := none
  prot : Bool := false
  abbr : Bool := false
  prio : String := ""
  body : Body
  /-- The rest is printed for the reader only and skipped on the way back. -/
  dual : Option (String × St) := none
  says : List (String × St) := []
  sketch : String := ""
  /-- operations that are defined in the Lean part -/
  hidden : List String := []
  deriving Inhabited
/-- without the parts that are only for the reader -/
def Item.core (i : Item) : Item := { i with dual := none, says := [], sketch := "", hidden := [] }

/-! ## Free variables and defaults, shared by both directions -/

partial def Fm.all (f : Fm → List α) (m : Fm) : List α :=
  f m ++ match m with
    | .v _ | .con _ | .opn _ => []
    | .ap _ as => as.flatMap (all f) | .app g as => all f g ++ as.flatMap (all f)
    | .bin _ _ l r | .nrel _ _ l r | .pair l r => all f l ++ all f r
    | .ite p a b => all f p ++ all f a ++ all f b
    | .lam _ b | .fam _ _ b => all f b
partial def Fm.vars : Fm → List String
  | .v n => [n] | .con _ | .opn _ => []
  | .ap _ as => as.flatMap vars | .app g as => g.vars ++ as.flatMap vars
  | .bin _ _ l r | .nrel _ _ l r | .pair l r => l.vars ++ r.vars
  | .ite p a b => p.vars ++ a.vars ++ b.vars
  | .lam x b | .fam x _ b => b.vars.filter (· != x)
def Fm.fns (m : Fm) : List String := m.all fun | .ap f _ => [f] | _ => []
/-- structures named under an operation, as in `≤_A` -/
def Fm.subs (m : Fm) : List String := m.all fun | .bin _ s _ _ | .nrel _ s _ _ => s.toList | _ => []
/-- index sets named in a formula -/
def Fm.idxs (m : Fm) : List String := m.all fun | .fam _ l _ => [l] | _ => []

partial def Tp.vars : Tp → List String
  | .mem _ i => [i] | .dual t | .set t | .pred _ t | .part _ t | .binop t | .ulift _ t => t.vars
  | .prod a b | .fn a b | .equiv a b | .hom _ a b => a.vars ++ b.vars
  | .sub x t p => t.vars ++ p.vars.filter (· != x) | .subP t p => p :: t.vars
  | .car _ | .pi .. | .const _ | .str .. => []
partial def Tp.lets : Tp → List String
  | .car l | .mem l _ | .str _ l => [l] | .pi _ i l => [i, l]
  | .dual t | .set t | .pred _ t | .part _ t | .binop t | .ulift _ t | .sub _ t _ | .subP t _ => t.lets
  | .prod a b | .fn a b | .equiv a b | .hom _ a b => a.lets ++ b.lets
  | .const _ => []
def Dom.vars : Dom → List String | .ty t => t.vars | .ss s => [s]
def Dom.lets : Dom → List String | .ty t => t.lets | .ss _ => []

def At.vars : At → List String
  | .f m => m.vars | .ex q m => q.dom.vars ++ m.vars.filter (!q.vs.contains ·)
  | .adj m _ on => m.vars ++ on.toList
  | .all q hs m _ => q.dom.vars ++ (hs.flatMap Fm.vars ++ m.vars).filter (!q.vs.contains ·)
def At.fms : At → List Fm | .f m | .ex _ m | .adj m .. => [m] | .all _ hs m _ => m :: hs
def At.lets : At → List String | .ex q _ | .all q .. => q.dom.lets | _ => []
def Ax.vars (a : Ax) : List String :=
  let vs := (a.q.map (·.vs)).getD []
  (a.q.map (·.dom.vars)).getD [] ++
    (a.hyps.flatMap Fm.vars ++ a.sides.flatMap (·.parts.flatMap At.vars)).filter (!vs.contains ·)
def Ax.fms (a : Ax) : List Fm := a.hyps ++ a.sides.flatMap (·.parts.flatMap At.fms)
def Ax.lets (a : Ax) : List String := (a.q.map (·.dom.lets)).getD [] ++ a.sides.flatMap (·.parts.flatMap At.lets)

def St.hyps (s : St) : List Ax := s.bns.filterMap (fun b => match b.k with | .hy a => some a | _ => none) ++ s.anon
def St.cars (s : St) : List (String × String × String × Option String) :=
  s.bns.filterMap fun b => match b.k with | .car a u i => some (b.name, a, u, i) | _ => none
/-- Implicit by default: mentioned by a hypothesis, or the conclusion is not a bare equation. -/
def defaultImpl (hyps : List Ax) (co : Co) (x : String) : Bool :=
  hyps.any (·.vars.contains x) || !(match co with
    | .prop { hyps := [], sides := [{ parts := [.f (.bin "=" ..)], .. }], .. } => true
    | _ => false)
def defaultOrder (bs : List Bn) : List Bn := (List.range 7).flatMap fun r => bs.filter (·.rank == r)
def defaultUniv (i : Nat) : String := ["u", "v", "w"].getD i "*"
def commaSep (l : List String) : String := ",".intercalate l

/-! ## Middle form → LaTeX -/

/-- A variable: `x₁` is `x_{1}`, a name of several letters is upright. -/
def varTex (n : String) : String :=
  if let some g := greek.lookup n then g else
  let cs := n.toList
  let sub := cs.filter fun c => '₀' ≤ c && c ≤ '₉'
  let base := String.ofList (cs.takeWhile fun c => !('₀' ≤ c && c ≤ '₉'))
  let b := if ((base.toList.filter (· != '\'')).length) == 1 then base else s!"\\operatorname\{{base}}"
  if sub.isEmpty then b else b ++ "_{" ++ String.ofList (sub.map fun c => Char.ofNat (c.toNat - '₀'.toNat + 48)) ++ "}"

/-- an operation such as `ld` that the text writes between its arguments -/
def infix? (f : String) : Option Sym := (symL f).filter (·.call)
/-- an operation by itself: its symbol, or its name -/
def opTex (f : String) : String := match infix? f with | some s => s.tex | none => s!"\\operatorname\{{f}}"
def subTex : Option String → String | none => "" | some s => "_{" ++ s ++ "}"
partial def Fm.tex : Fm → String
  | .v n => varTex n
  | .con n => ((constants.find? (·.2.1 == n)).map (·.1)).getD n
  | .ap "fst" [a] => s!"\\pi_\{1}({a.tex})" | .ap "snd" [a] => s!"\\pi_\{2}({a.tex})"
  | .ap f as =>
    if let (some s, [a, b]) := (infix? f, as) then kid s a ++ s.tex ++ (if s.tex.startsWith "\\" then " " else "") ++ kid s b
    else s!"\\operatorname\{{f}}({commaSep (as.map tex)})"
  | .app f as => (match f with | .v _ | .ap .. | .app .. => f.tex | _ => s!"({f.tex})") ++ s!"({commaSep (as.map tex)})"
  | .ite p a b => s!"\\leanite\{{p.tex}}\{{a.tex}}\{{b.tex}}"
  | .pair a b => s!"({a.tex},{b.tex})"
  | .lam x b => s!"{varTex x}\\mapsto {b.tex}"
  | .fam i l b => s!"({b.tex})_\{{varTex i}\\in {l}}"
  | .opn op => (symL op).get!.tex
  | .bin op sub l r =>
    let s := (symL op).get!
    let glue := if s.tex.startsWith "\\" && sub.isNone then " " else ""
    kid s l ++ s.tex ++ subTex sub ++ glue ++ kid s r
  | .nrel op sub l r =>
    let s := (symL op).get!
    kid s l ++ s.neg ++ subTex sub ++ (if sub.isNone then " " else "") ++ kid s r
where kid (s : Sym) (m : Fm) : String :=
  -- operations inside operations are always bracketed
  let bare : Bool := match m with
    | .ap f [_, _] => (infix? f).isNone || s.cls != .oper
    | .bin o .. | .nrel o .. => match s.cls, ((symL o).get!).cls with
      | .rel, .oper | .conn, .oper | .conn, .rel => true
      | _, _ => false
    | .lam .. | .opn _ => false
    | _ => true
  if bare then m.tex else s!"({m.tex})"

partial def Tp.tex : Tp → String
  | .car l => l
  | .mem l i => l ++ "_{" ++ varTex i ++ "}"
  | .dual t =>
    let rec strip (n : Nat) : Tp → Tp × Nat | .dual t => strip (n+1) t | t => (t, n)
    let (b, n) := strip 1 t
    atomic b ++ "^{" ++ String.join (List.replicate n "\\partial") ++ "}"
  | .prod a b => atomic a ++ "\\times " ++ atomic b
  | .pi i idx l => s!"\\prod_\{{varTex i}\\in {idx}}{l}_\{{varTex i}}"
  | .const n => ((sets.find? (·.2.1 == n)).map (·.1)).getD n
  | .sub x t p => s!"\\\{{varTex x}\\in {t.tex}\\mid {p.tex}\\}"
  | .subP t p => s!"\\\{{t.tex}\\mid {varTex p}\\}"
  | .ulift u t => s!"\\operatorname\{ULift}_\{{u}}({t.tex})"
  | .fn a b | .equiv a b | .hom _ a b => a.tex ++ "\\to " ++ b.tex
  | .pred _ t | .set t | .part _ t | .binop t => t.tex
  | .str _ l => l
where atomic (t : Tp) : String := match t with
  | .prod .. | .pi .. | .fn .. => s!"({t.tex})" | _ => t.tex

def mt (s : String) : String := s!"${s}$"
def Dom.tex : Dom → String | .ty t => t.tex | .ss s => varTex s
def Qu.tex (q : Qu) : String := mt (commaSep (q.vs.map varTex) ++ "\\in " ++ q.dom.tex)
def At.tex : At → String
  | .f m => mt m.tex
  | .ex q m => s!"there is {q.tex} with {mt m.tex}"
  | .adj m a on => s!"{mt m.tex} is {(fnAdjectives.lookup a).get!.1}" ++ (match on with | some s => s!" on {mt (varTex s)}" | none => "")
  | .all q hs m _ => s!"for all {q.tex}, " ++
    (if hs.isEmpty then "" else s!"if {" and ".intercalate (hs.map fun h => mt h.tex)}, then ") ++ mt m.tex
def Side.tex (s : Side) : String := (if s.isOr then " or " else " and ").intercalate (s.parts.map At.tex)
def Ax.tex (a : Ax) : String :=
  (match a.q with | none => "" | some q => s!"for all {q.tex}, ") ++
  (if a.hyps.isEmpty then "" else s!"if {" and ".intercalate (a.hyps.map fun h => mt h.tex)}, then ") ++
  " if and only if ".intercalate (a.sides.map Side.tex)

/-- "join-semilattice" or "set with a join operation and a meet operation" -/
def classPhrase (cs : List Name) (plural : Bool := false) : Option String := do
  let s := if plural then "s" else ""
  if let [c] := cs then if let some n := nouns.lookup c then return n ++ s
  let e ← cs.mapM fun c => equipment.lookup c
  if e.isEmpty then return "set" ++ s
  let last := e.getLast!
  return s!"set{s} with " ++ (if e.length == 1 then last else ", ".intercalate e.dropLast ++ " and " ++ last)

def Fm.isRel : Fm → Bool | .bin op .. => (symL op).get!.cls == .rel | _ => false
def Co.tex : Co → String
  | .prop a => a.tex
  | .isA t c ds => s!"{mt t.tex} is a {(classPhrase [c]).get!}" ++ (if ds.isEmpty then "" else
      ", where " ++ " and ".intercalate (ds.map fun (l, r) => mt (l.tex ++ (if l.isRel then ":\\Leftrightarrow " else ":=") ++ r.tex)))
  | .opIs op l adj => s!"the operation {mt (symL op).get!.tex} on {mt l} is {(adjectives.lookup adj).get!}"
  | .structEq a b c => s!"{mt (a.tex ++ "=" ++ b.tex)} as {(nouns.lookup c).get!}s"

/-- The "Let" part. -/
def St.lets (s : St) : List String := Id.run do
  let mut p : List String := []
  for (l, _, _, idx) in s.cars do
    let cs := s.bns.filterMap fun b => match b.k with | .cls l' c _ => if l' == l then some c else none | _ => none
    p := p ++ [match idx with
      | none => s!"{mt l} be a {(classPhrase cs).getD "?"}"
      | some i => mt s!"({l}_\{i})_\{i\\in {i}}" ++ s!" be a family of {(classPhrase cs true).getD "?"}"]
  let adjOf (c : Name) := ((conditions.lookup c).map (·.2)).getD "?"
  for b in s.bns do if let .cond c l rel := b.k then
    if l != "" then p := p ++ [s!"{mt (symL rel).get!.tex} on {mt l} be {adjOf c}"]
  let mut els := (defaultOrder s.bns).filter fun b => b.rank == 3 || b.rank == 4 || b.rank == 5
  while !els.isEmpty do
    let some b := els.head? | break
    let run := els.takeWhile fun c => c.k == b.k
    let ns := commaSep (run.map (varTex ·.name))
    let one := run.length == 1
    p := p ++ [match b.k with
      | .el (.str c l) => s!"{mt ns} be {(nouns.lookup c).getD "?"} structures on {mt l}"
      | .el (.fn a c) => mt s!"{ns}\\colon {a.tex}\\to {c.tex}"
      | .el (.equiv a c) => mt s!"{ns}\\colon {a.tex}\\to {c.tex}" ++ " be " ++ (if one then "a bijection" else "bijections")
      | .el (.hom k a c) => mt s!"{ns}\\colon {a.tex}\\to {c.tex}" ++ " be " ++ (if one then s!"a {(homs.lookup k).getD "?"}" else s!"{(homs.lookup k).getD "?"}s")
      | .el (.pred 1 t) => mt ns ++ " be " ++ (if one then "a property" else "properties") ++ s!" of elements of {mt t.tex}"
      | .el (.pred _ t) => mt ns ++ " be " ++ (if one then "a relation" else "relations") ++ s!" on {mt t.tex}"
      | .el (.binop t) => mt ns ++ " be " ++ (if one then "a binary operation" else "binary operations") ++ s!" on {mt t.tex}"
      | .el (.part k t) => mt ns ++ " be " ++ (if one then s!"a {(parts.lookup k).getD "?"}" else s!"{(parts.lookup k).getD "?"}s") ++ s!" of {mt t.tex}"
      | .el (.set t) => mt s!"{ns}\\subseteq {t.tex}"
      | .el t => mt s!"{ns}\\in {t.tex}"
      | _ => mt ns ++ " be " ++ (if one then "a decidable statement" else "decidable statements")]
    els := els.drop run.length
  -- a condition on a relation that was just declared comes last
  for b in s.bns do if let .cond c "" rel := b.k then p := p ++ [s!"{mt (varTex rel)} be {adjOf c}"]
  return p

def St.sentence (s : St) : String :=
  let p := s.lets
  let l := match p with
    | [] => "" | [a] => s!"Let {a}. " | [a, b] => s!"Let {a} and let {b}. "
    | _ => "Let " ++ ", let ".intercalate p.dropLast ++ " and let " ++ p.getLast! ++ ". "
  let hs := s.bns.filterMap (fun b => match b.k with | .hy a => some (a.tex ++ " \\leanhyp{" ++ b.name ++ "}") | _ => none) ++ s.anon.map Ax.tex
  l ++ (if hs.isEmpty then (if p.isEmpty then "" else "Then ") else "If " ++ " and ".intercalate hs ++ ", then ") ++ s.co.tex ++ "."

/-- What the sentence does not say; empty where the defaults are right. -/
def St.options (s : St) : List (String × String) := Id.run do
  let hyps := s.hyps
  let mut o : List (String × List String) := []
  let cs := s.cars.zipIdx
  o := o ++ [("carrier", cs.filterMap fun ((l, a, _, _), _) => if leanLetters.lookup l == some a then none else some s!"{l}={a}")]
  let us := cs.filterMap fun ((l, _, u, _), i) => if u == defaultUniv i then none else some s!"{l}={u}"
  o := o ++ [("universe", if cs.length > 1 && cs.all (fun ((_, _, u, _), _) => u == "*") then ["*"] else us)]
  o := o ++ [("instance", s.bns.filterMap fun b => match b.k with | .cls l _ (some i) => some s!"{l}={i}" | _ => none)]
  let els := s.bns.filter fun b => b.rank == 3 || b.rank == 4
  o := o ++ [("implicit", els.filterMap fun b => if b.impl && !defaultImpl hyps s.co b.name then some b.name else none)]
  o := o ++ [("explicit", (s.bns.filterMap fun b => if b.rank == 0 && !b.impl then some b.name else none) ++
    els.filterMap fun b => if !b.impl && defaultImpl hyps s.co b.name then some b.name else none)]
  let inner := s.bns.filterMap fun b => match b.k with | .hy a => if a.bk != "" then some s!"{b.name}={a.bk}" else none | _ => none
  let conc := match s.co with
    | .prop a => (if a.bk != "" then ["then=" ++ a.bk] else []) ++ a.sides.flatMap (fun (sd : Side) => sd.parts.filterMap fun | At.all _ _ _ b => if b != "" then some ("then=" ++ b) else none | _ => none)
    | _ => []
  o := o ++ [("bound", inner ++ conc.eraseDups)]
  if defaultOrder s.bns != s.bns then o := o ++ [("order", s.bns.map (·.name))]
  return o.filterMap fun (k, v) => if v.isEmpty then none else some (k, commaSep v)

/-- Text of a docstring or remark as LaTeX; every step can be undone by `undoc`.
With `math`, formulas between dollar signs are kept as formulas. -/
partial def docTex (s : String) (math : Bool := false) : String := go true s.toList where
  go (bol : Bool) : List Char → String
  | [] => ""
  | '`' :: r =>
    let w := r.takeWhile (· != '`')
    if w.length < r.length then "\\leancode{" ++ go false w ++ "}" ++ go false (r.drop (w.length + 1)) else "\\leantick{}" ++ go false r
  | '*' :: r =>
    let w := r.takeWhile Char.isAlpha
    if bol && math && r.head? == some ' ' then "\\leanitem{}" ++ go false (r.drop 1)
    else if !w.isEmpty && (r.drop w.length).head? == some '*' then "\\emph{" ++ String.ofList w ++ "}" ++ go false (r.drop (w.length + 1))
    else "*" ++ go false r
  | '#' :: r =>
    let h := r.takeWhile (· == '#')
    let t := (r.drop h.length).takeWhile (· != '\n')
    if bol && math && t.head? == some ' ' && t.length > 1 then
      "\\leanhead{" ++ toString (h.length + 1) ++ "}{" ++ go false (t.drop 1) ++ "}" ++ go false (r.drop (h.length + t.length))
    else "\\#" ++ go false r
  | '$' :: r =>
    let w := r.takeWhile fun c => c != '$' && c != '\n'
    if math && !w.isEmpty && (r.drop w.length).head? == some '$' then "$" ++ String.ofList w ++ "$" ++ go false (r.drop (w.length + 1))
    else "\\$" ++ go false r
  | '\\' :: r => "\\textbackslash{}" ++ go false r
  | '^' :: r => "\\textasciicircum{}" ++ go false r
  | '~' :: r => "\\textasciitilde{}" ++ go false r
  | c :: r => (if "_&%{}".contains c then "\\" ++ c.toString else c.toString) ++ go (c == '\n') r

def optTex (l : List (String × String)) : String :=
  if l.isEmpty then "" else "[" ++ ", ".intercalate (l.map fun (k, v) => s!"{k}=\{{v}}") ++ "]"
def Item.env (i : Item) : String := match i.body, i.kind with
  | .st .., "def" => "leandefinition" | .st .., "instance" => "leaninstance" | .st .., _ => "leanlemma"
  | .cls .., _ => "leanclass" | .alias2 .., _ => "leanalias" | .raw _, _ => "leancommand"
  | .header _, _ => "leanheader" | .remark .., _ => "leanremark" | .code .., _ => "leannosentence" | .heading .., _ => ""

def Item.tex (i : Item) : String :=
  let doc (d : Option String) := match d with | some d => "\\leandoc{" ++ docTex d ++ "}\n" | none => ""
  let gen (s : String) := "\\leangenerated{" ++ s ++ "}\n"
  let base := (if i.name == "" then [] else [("name", i.name)]) ++ (if i.abbr then [("kind", "abbrev")] else []) ++
    (if i.prio == "" then [] else [("priority", i.prio)]) ++ (if i.prot then [("protected", "yes")] else []) ++
    (if i.attr == "" then [] else [("attr", i.attr)])
  let wrap (opts body : String) := "\\begin{" ++ i.env ++ "}" ++ opts ++ "\n" ++ body ++ "\n\\end{" ++ i.env ++ "}\n"
  match i.body with
  | .heading n t => (if n == 3 then "\\section{" else "\\subsection{") ++ docTex t ++ "}\n"
  | .raw t | .header t => wrap "" t
  | .remark st t => wrap (optTex (if st == "block" then [] else [("style", st)])) (docTex t true)
  | .code why t => wrap (optTex base) ("\\leanwhy{" ++ docTex why ++ "}") ++ "\\begin{leansource}\n" ++ t ++ "\n\\end{leansource}\n"
  | .alias2 o f b =>
    let nm := if f == "" then b else f
    "\\begin{leanalias}" ++ optTex [("name", nm)] ++ "\n" ++ (
      if f == "" then s!"The converse direction of \\leanref\{{o}} is \\leanname\{{b}}."
      else if b == "" then s!"The forward direction of \\leanref\{{o}} is \\leanname\{{f}}."
      else s!"The two directions of \\leanref\{{o}} are \\leanname\{{f}} and, conversely, \\leanname\{{b}}.") ++ "\n" ++
    String.join (i.says.map fun (n, d) => gen ("\\leansays{" ++ n ++ "}{" ++ d.sentence ++ "}")) ++ "\\end{leanalias}\n"
  | .st s proof =>
    "\\begin{" ++ i.env ++ "}" ++ optTex (base ++ s.options) ++ "\n" ++ doc i.doc ++ s.sentence ++ "\n" ++
    (if i.hidden.isEmpty then "" else gen (if i.hidden == ["*"] then "\\leanhiddenall" else "\\leanhidden{" ++ ", ".intercalate i.hidden ++ "}")) ++
    (match i.dual with | some (n, d) => gen ("\\leandual{" ++ n ++ "}{" ++ d.sentence ++ "}") | none => "") ++
    (if i.sketch == "" then "" else gen ("\\leansketch{" ++ i.sketch ++ "}")) ++
    "\\end{" ++ i.env ++ "}\n\\begin{leanproof}\n" ++ proof ++ "\n\\end{leanproof}\n"
  | .cls ps l lean univ fs =>
    let o := (if leanLetters.lookup l == some lean then [] else [("carrier", s!"{l}={lean}")]) ++
      (if univ == "u" then [] else [("universe", s!"{l}={univ}")]) ++
      (let p := fs.filterMap fun f => if f.prot then some f.name else none
       if p.isEmpty then [] else [("fields", commaSep p)])
    let ns := ps.map fun p => (nouns.lookup p).get!
    "\\begin{leanclass}" ++ optTex (base ++ o) ++ "\n" ++ doc i.doc ++
    s!"A \\emph\{{(nouns.lookup i.name.toName).get!}} is a {ns.head!} {mt l}" ++
    (match ns.tail with | [] => "" | t => " that is also a " ++ " and a ".intercalate t) ++
    (if fs.isEmpty then ".\n" else (if ns.length > 1 then ", with\n" else " with\n") ++ "\\begin{leanfields}\n" ++
    String.join (fs.map fun f => "\\leanfield{" ++ f.name ++ "} " ++ (match f.ax with
      | none => s!"a binary operation {mt (opTex f.name)} on {mt l}." | some a => a.tex ++ ".") ++ "\n" ++ doc f.doc) ++
    "\\end{leanfields}\n") ++ "\\end{leanclass}\n"

end TwoWay
