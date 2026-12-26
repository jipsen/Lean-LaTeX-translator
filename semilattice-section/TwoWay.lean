import Lean
/-!
# TwoWay: sections of a Lean file ⇄ LaTeX

The second trial. Lean declarations are printed as sentences and the sentences are read back
as Lean source. Both directions meet in one middle form (`Fm`, `Ax`, `St`, `Item`):

    declaration (`Expr` + source syntax) → Item → LaTeX → Item → Lean source

It covers classes, instances, definitions by fields, lemmas, aliases, docstrings and headings.
Anything without words in the grammar is an error with a reason, never a guess.
-/
open Lean Meta Elab Command

namespace TwoWay

/-! ## Tables, read in both directions -/

inductive Cls | oper | rel | conn deriving BEq, Inhabited
structure Sym where
  lean : String
  tex : String
  cls : Cls
  prec : Nat
  /-- LaTeX for the negated relation, if there is one -/
  neg : String := ""
  deriving Inhabited

def symbols : List Sym := [
  ⟨"⊔", "\\vee", .oper, 68, ""⟩, ⟨"⊓", "\\wedge", .oper, 69, ""⟩,
  ⟨"≤", "\\le", .rel, 50, "\\nleq"⟩, ⟨"<", "<", .rel, 50, "\\nless"⟩,
  ⟨"≥", "\\ge", .rel, 50, "\\ngeq"⟩, ⟨">", ">", .rel, 50, "\\ngtr"⟩,
  ⟨"=", "=", .rel, 50, ""⟩, ⟨"≠", "\\ne", .rel, 50, ""⟩,
  ⟨"∧", "\\mathbin{\\&}", .conn, 35, ""⟩, ⟨"∨", "\\mathbin{\\mathrm{or}}", .conn, 30, ""⟩]
def symL (s : String) : Option Sym := symbols.find? (·.lean == s)

/-- class ⇄ noun -/
def nouns : List (Name × String) := [
  (`SemilatticeSup, "join-semilattice"), (`SemilatticeInf, "meet-semilattice"),
  (`Lattice, "lattice"), (`DistribLattice, "distributive lattice"),
  (`Preorder, "preordered set"), (`PartialOrder, "partially ordered set"),
  (`LinearOrder, "linearly ordered set"),
  (`Max, "set with a join operation"), (`Min, "set with a meet operation")]
def nounOf (c : Name) : Option String := nouns.lookup c

/-- class of an operation ⇄ adjective -/
def adjectives : List (Name × String) := [
  (`Std.IdempotentOp, "idempotent"), (`Std.Commutative, "commutative"), (`Std.Associative, "associative")]

/-- fields of a class that are operations: field, class that has it, symbol if it has one -/
def opFields : List (String × Name × Option String) := [
  ("sup", `SemilatticeSup, none), ("inf", `SemilatticeInf, none),
  ("max", `Max, some "⊔"), ("min", `Min, some "⊓"), ("le", `LE, some "≤")]

/-- the class of a structure ⇄ the instance on the order dual -/
def dualInst : List (Name × Name) := [
  (`SemilatticeSup, `OrderDual.instSemilatticeSup), (`SemilatticeInf, `OrderDual.instSemilatticeInf)]

def letters : List String := ["L", "M", "N", "K"]
def leanLetters : List (String × String) := [("L", "α"), ("M", "β"), ("N", "γ"), ("K", "δ")]

/-- info: true -/
#guard_msgs in #eval
  let nd (l : List String) := l.eraseDups.length == l.length
  nd (symbols.map (·.lean)) && nd (symbols.flatMap fun s => [s.tex] ++ (if s.neg == "" then [] else [s.neg]))
    && nd (nouns.map (·.2)) && nd (adjectives.map (·.2))

/-! ## Middle form -/

/-- A formula. `sub` names the structure an operation comes from, as in `x ≤_A y`. -/
inductive Fm where
  | v (n : String)
  | ap (f : String) (args : List Fm)
  | bin (op : String) (sub : Option String) (l r : Fm)
  | nrel (op : String) (sub : Option String) (l r : Fm)
  | ite (p a b : Fm)
  deriving Inhabited, BEq

inductive At | f (m : Fm) | ex (vs : List String) (l : String) (m : Fm) deriving Inhabited, BEq
/-- One side of an "if and only if": parts joined by "and" or by "or". -/
structure Side where
  isOr : Bool := false
  parts : List At
  deriving Inhabited, BEq
/-- for all vs ∈ l, if hyps, then sides -/
structure Ax where
  vs : List String := []
  l : String := ""
  hyps : List Fm := []
  sides : List Side
  deriving Inhabited, BEq

/-- A carrier letter with a number of order duals. -/
structure Ty where
  l : String
  duals : Nat := 0
  deriving Inhabited, BEq

inductive Co where
  | prop (a : Ax)
  | isA (t : Ty) (cls : Name) (defs : List (Fm × Fm))
  | opIs (op : String) (l : String) (adj : Name)
  | structEq (a b : Ty) (cls : Name)
  deriving Inhabited, BEq

structure Carrier where
  l : String
  lean : String
  cls : Option Name := none
  inst : Option String := none
  explicit : Bool := false
  univ : String := "u"
  deriving Inhabited, BEq

inductive Bn where
  | el (n l : String) (impl : Bool)
  | str (n l : String) (cls : Name)
  | dec (n : String)
  | hy (n : String) (a : Ax)
  deriving Inhabited, BEq
def Bn.name : Bn → String | .el n .. | .str n .. | .dec n | .hy n _ => n
def Bn.rank : Bn → Nat | .str .. => 0 | .el .. => 1 | .dec _ => 2 | .hy .. => 3

structure St where
  cars : List Carrier := []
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
  | cls (parent : Name) (l lean : String) (univ : String) (fields : List Field)
  | alias2 (of fwd bwd : String)
  | raw (text : String)
  | heading (level : Nat) (text : String)
  deriving Inhabited, BEq

structure Item where
  /-- theorem, def, instance, class, alias, command, heading -/
  kind : String
  name : String := ""
  attr : String := ""
  doc : Option String := none
  body : Body
  /-- printed for the reader only -/
  dual : Option (String × St) := none
  /-- printed for the reader only: what the names of an alias say -/
  says : List (String × St) := []
  deriving Inhabited

/-! ## Free variables and defaults, shared by both directions -/

partial def Fm.vars : Fm → List String
  | .v n => [n] | .ap _ as => as.flatMap vars | .bin _ _ l r | .nrel _ _ l r => l.vars ++ r.vars
  | .ite p a b => p.vars ++ a.vars ++ b.vars
partial def Fm.ops : Fm → List String
  | .v _ => [] | .ap f as => f :: as.flatMap ops | .bin _ _ l r | .nrel _ _ l r => l.ops ++ r.ops
  | .ite p a b => p.ops ++ a.ops ++ b.ops
/-- structures named under an operation, as in `≤_A` -/
partial def Fm.subs : Fm → List String
  | .v _ => [] | .ap _ as => as.flatMap subs | .bin _ s l r | .nrel _ s l r => s.toList ++ l.subs ++ r.subs
  | .ite p a b => p.subs ++ a.subs ++ b.subs
def At.vars : At → List String | .f m => m.vars | .ex vs _ m => m.vars.filter (!vs.contains ·)
def Ax.vars (a : Ax) : List String :=
  (a.hyps.flatMap Fm.vars ++ a.sides.flatMap (·.parts.flatMap At.vars)).filter (!a.vs.contains ·)

def At.fm : At → Fm | .f m => m | .ex _ _ m => m
def Ax.fms (a : Ax) : List Fm := a.hyps ++ a.sides.flatMap (·.parts.map At.fm)
def Ax.letters (a : Ax) : List String :=
  (if a.vs.isEmpty then [] else [a.l]) ++ a.sides.flatMap (·.parts.filterMap fun | .ex _ l _ => some l | _ => none)

/-- Implicit by default: mentioned by a hypothesis, or the conclusion is not a bare equation. -/
def defaultImpl (hyps : List Ax) (co : Co) (x : String) : Bool :=
  hyps.any (·.vars.contains x) || !(match co with
    | .prop { hyps := [], sides := [{ parts := [.f (.bin "=" ..)], .. }], .. } => true
    | _ => false)
def St.hyps (s : St) : List Ax := s.bns.filterMap (fun | .hy _ a => some a | _ => none) ++ s.anon
def defaultOrder (bs : List Bn) : List Bn := (List.range 4).flatMap fun r => bs.filter (·.rank == r)
def defaultUniv (i : Nat) : String := ["u", "v", "w"].getD i "*"

/-! ## Middle form → LaTeX -/

def subTex : Option String → String | none => "" | some s => "_{" ++ s ++ "}"
partial def Fm.tex : Fm → String
  | .v n => n
  | .ap f as => s!"\\operatorname\{{f}}({",".intercalate (as.map tex)})"
  | .ite p a b => s!"\\leanite\{{p.tex}}\{{a.tex}}\{{b.tex}}"
  | .bin op sub l r =>
    let s := (symL op).get!
    let glue := if s.tex.startsWith "\\" && sub.isNone then " " else ""
    kid s l ++ s.tex ++ subTex sub ++ glue ++ kid s r
  | .nrel op sub l r =>
    let s := (symL op).get!
    kid s l ++ s.neg ++ subTex sub ++ (if sub.isNone then " " else "") ++ kid s r
where kid (s : Sym) (m : Fm) : String :=
  -- operations inside operations are always bracketed
  let bare := match m with
    | .v _ | .ap .. | .ite .. => true
    | .bin o .. | .nrel o .. => match s.cls, ((symL o).get!).cls with
      | .rel, .oper | .conn, .oper | .conn, .rel => true
      | _, _ => false
  if bare then m.tex else s!"({m.tex})"
def mt (s : String) : String := s!"${s}$"
def inTex (vs : List String) (l : String) : String := mt (",".intercalate vs ++ "\\in " ++ l)
def At.tex : At → String
  | .f m => mt m.tex | .ex vs l m => s!"there is {inTex vs l} with {mt m.tex}"
def Side.tex (s : Side) : String := (if s.isOr then " or " else " and ").intercalate (s.parts.map At.tex)
def sidesTex (l : List Side) : String := " if and only if ".intercalate (l.map Side.tex)
def Ax.tex (a : Ax) : String :=
  (if a.vs.isEmpty then "" else s!"for all {inTex a.vs a.l}, ") ++
  (if a.hyps.isEmpty then "" else s!"if {" and ".intercalate (a.hyps.map fun h => mt h.tex)}, then ") ++ sidesTex a.sides
def Ty.tex (t : Ty) : String :=
  if t.duals == 0 then t.l else t.l ++ "^{" ++ String.join (List.replicate t.duals "\\partial") ++ "}"

def Co.tex : Co → String
  | .prop a => a.tex
  | .isA t c ds => s!"{mt t.tex} is a {(nounOf c).get!}" ++ (if ds.isEmpty then "" else
      ", where " ++ " and ".intercalate (ds.map fun (l, r) =>
        mt (l.tex ++ (match l with | .bin op .. => if (symL op).get!.cls == .rel then ":\\Leftrightarrow " else ":=" | _ => ":=") ++ r.tex)))
  | .opIs op l adj => s!"the operation {mt (symL op).get!.tex} on {mt l} is {(adjectives.lookup adj).get!}"
  | .structEq a b c => s!"{mt (a.tex ++ "=" ++ b.tex)} as {(nounOf c).get!}s"

def St.sentence (s : St) : String := Id.run do
  let mut p : List String := []
  for c in s.cars do
    p := p ++ [match c.cls with | none => s!"{mt c.l} be a set" | some k => s!"{mt c.l} be a {(nounOf k).get!}"]
    let strs := s.bns.filterMap fun | .str n l k => if l == c.l then some (n, k) else none | _ => none
    unless strs.isEmpty do
      p := p ++ [s!"{mt (",".intercalate (strs.map (·.1)))} be {(nounOf strs.head!.2).get!} structures on {mt c.l}"]
    let es := s.bns.filterMap fun | .el n l _ => if l == c.l then some n else none | _ => none
    unless es.isEmpty do p := p ++ [inTex es c.l]
  for b in s.bns do if let .dec n := b then p := p ++ [s!"{mt n} be a decidable statement"]
  let mut t := if p.isEmpty then "" else "Let " ++ " and let ".intercalate p ++ ". "
  let hs := s.bns.filterMap (fun | .hy n a => some (a.tex ++ " \\leanhyp{" ++ n ++ "}") | _ => none) ++ s.anon.map Ax.tex
  t := t ++ (if hs.isEmpty then "Then " else "If " ++ " and ".intercalate hs ++ ", then ") ++ s.co.tex ++ "."
  return t

/-- What the sentence does not say; empty where the defaults are right. -/
def St.options (s : St) : List (String × String) := Id.run do
  let hyps := s.hyps
  let mut o : List (String × List String) := []
  let cs := s.cars.zipIdx
  o := o ++ [("carrier", cs.filterMap fun (c, _) => if leanLetters.lookup c.l == some c.lean then none else some s!"{c.l}={c.lean}")]
  o := o ++ [("universe", cs.filterMap fun (c, i) => if c.univ == defaultUniv i then none else some s!"{c.l}={c.univ}")]
  o := o ++ [("instance", s.cars.filterMap fun c => c.inst.map fun i => s!"{c.l}={i}")]
  let els := s.bns.filterMap fun | .el n _ i => some (n, i) | _ => none
  o := o ++ [("implicit", els.filterMap fun (n, i) => if i && !defaultImpl hyps s.co n then some n else none)]
  o := o ++ [("explicit", (s.cars.filterMap fun c => if c.explicit then some c.l else none) ++
    els.filterMap fun (n, i) => if !i && defaultImpl hyps s.co n then some n else none)]
  if defaultOrder s.bns != s.bns then o := o ++ [("order", s.bns.map (·.name))]
  return o.filterMap fun (k, v) => if v.isEmpty then none else some (k, ",".intercalate v)

/-- Text of a docstring as LaTeX; every step can be undone by `undoc`. -/
partial def docTex (s : String) : String := go s.toList where
  go : List Char → String
  | [] => ""
  | '`' :: r =>
    let w := r.takeWhile (· != '`')
    if w.length < r.length then "\\leancode{" ++ go w ++ "}" ++ go (r.drop (w.length + 1)) else "\\leantick{}" ++ go r
  | '*' :: r =>
    let w := r.takeWhile Char.isAlpha
    if !w.isEmpty && (r.drop w.length).head? == some '*' then "\\emph{" ++ String.ofList w ++ "}" ++ go (r.drop (w.length + 1))
    else "*" ++ go r
  | '\\' :: r => "\\textbackslash{}" ++ go r
  | '^' :: r => "\\textasciicircum{}" ++ go r
  | '~' :: r => "\\textasciitilde{}" ++ go r
  | c :: r => (if "_#&%${}".contains c then "\\" ++ c.toString else c.toString) ++ go r

def optTex (l : List (String × String)) : String :=
  "[" ++ ", ".intercalate (l.map fun (k, v) => s!"{k}=\{{v}}") ++ "]"

def Item.tex (i : Item) : String :=
  let doc (d : Option String) := match d with | some d => "\\leandoc{" ++ docTex d ++ "}\n" | none => ""
  let base := (if i.name == "" then [] else [("name", i.name)]) ++ (if i.attr == "" then [] else [("attr", i.attr)])
  match i.body with
  | .heading n t => (if n == 3 then "\\section{" else "\\subsection{") ++ docTex t ++ "}\n"
  | .raw t => "\\begin{leancommand}\n" ++ t ++ "\n\\end{leancommand}\n"
  | .alias2 o f b => "\\begin{leanalias}[" ++ s!"name=\{{f}}]\nThe two directions of \\leanref\{{o}} are \\leanname\{{f}} and, conversely, \\leanname\{{b}}.\n" ++
    String.join (i.says.map fun (n, d) => "\\leangenerated{\\leansays{" ++ n ++ "}{" ++ d.sentence ++ "}}\n") ++ "\\end{leanalias}\n"
  | .st s proof =>
    let env := match i.kind with | "def" => "leandefinition" | "instance" => "leaninstance" | _ => "leanlemma"
    "\\begin{" ++ env ++ "}" ++ optTex (base ++ s.options) ++ "\n" ++ doc i.doc ++ s.sentence ++ "\n" ++
    (match i.dual with | some (n, d) => "\\leangenerated{\\leandual{" ++ n ++ "}{" ++ d.sentence ++ "}}\n" | none => "") ++
    "\\end{" ++ env ++ "}\n\\begin{leanproof}\n" ++ proof ++ "\n\\end{leanproof}\n"
  | .cls par l lean univ fs =>
    let o := (if leanLetters.lookup l == some lean then [] else [("carrier", s!"{l}={lean}")]) ++
      (if univ == "u" then [] else [("universe", s!"{l}={univ}")]) ++
      (let p := fs.filterMap fun f => if f.prot then some f.name else none
       if p.isEmpty then [] else [("protected", ",".intercalate p)])
    "\\begin{leanclass}" ++ optTex (base ++ o) ++ "\n" ++ doc i.doc ++
    s!"A \\emph\{{(nounOf i.name.toName).get!}} is a {(nounOf par).get!} {mt l} with\n\\begin\{leanfields}\n" ++
    String.join (fs.map fun f => "\\leanfield{" ++ f.name ++ "} " ++ (match f.ax with
      | none => s!"a binary operation {mt s!"\\operatorname\{{f.name}}"} on {mt l}." | some a => a.tex ++ ".") ++ "\n" ++ doc f.doc) ++
    "\\end{leanfields}\n\\end{leanclass}\n"

/-! ## LaTeX → middle form -/

inductive Tok | w (s : String) | m (s : String) | p (c : Char) | c (cmd arg : String) deriving BEq, Repr, Inhabited
def Tok.show : Tok → String | .w s => s | .m s => s!"${s}$" | .p x => x.toString | .c k a => s!"\\{k}\{{a}}"

/-- A balanced group after its opening bracket `o` has been seen. -/
partial def closeGroup (o c : Char) (s : List Char) : Except String (String × List Char) := go 0 [] s where
  go (d : Nat) (acc : List Char) : List Char → Except String (String × List Char)
    | [] => throw s!"{o} is not closed"
    | '\\' :: x :: r => if x.isAlpha then go d ('\\' :: acc) (x :: r) else go d (x :: '\\' :: acc) r
    | y :: r => if y == c then (if d == 0 then .ok (String.ofList acc.reverse, r) else go (d-1) (y::acc) r)
                else go (if y == o then d+1 else d) (y::acc) r
def group (o c : Char) (s : List Char) : Except String (String × List Char) :=
  match s.dropWhile Char.isWhitespace with
  | x :: r => if x == o then closeGroup o c r else throw s!"expected {o}"
  | [] => throw s!"expected {o}"

partial def lexText : List Char → Except String (List Tok)
  | [] => .ok []
  | '$' :: cs => do
    let f := cs.takeWhile (· != '$')
    if (cs.drop f.length).isEmpty then throw "a formula is not closed"
    return .m (String.ofList f) :: (← lexText (cs.drop (f.length + 1)))
  | '\\' :: cs => do
    let w := String.ofList (cs.takeWhile Char.isAlpha)
    unless ["leanhyp","leandoc","leanfield","leanref","leanname","leangenerated","emph"].contains w do
      throw s!"the command \\{w} has no meaning here"
    let (a, r) ← group '{' '}' (cs.drop w.length)
    if w == "leangenerated" then lexText r else return .c w a :: (← lexText r)
  | c :: cs => do
    if c.isWhitespace then lexText cs
    else if c == ',' || c == '.' then return .p c :: (← lexText cs)
    else
      let w := (c :: cs).takeWhile fun x => !x.isWhitespace && x != ',' && x != '.' && x != '$' && x != '\\'
      return .w (String.ofList w) :: (← lexText ((c :: cs).drop w.length))

/-! ### Formulas -/

inductive MT | sym (tex : String) | id (s : String) | op (f : String) | sub (s : String) | grp (s : String) deriving BEq, Repr, Inhabited
partial def lexMath : List Char → Except String (List MT)
  | [] => .ok []
  | '\\' :: cs => do
    let w := String.ofList (cs.takeWhile Char.isAlpha)
    let r := cs.drop w.length
    match w with
    | "operatorname" => let (a, r) ← group '{' '}' r; return .op a :: (← lexMath r)
    | "mathbin" => let (a, r) ← group '{' '}' r; return .sym ("\\mathbin{" ++ a ++ "}") :: (← lexMath r)
    | "leanite" =>
      let (a, r) ← group '{' '}' r; let (b, r) ← group '{' '}' r; let (c, r) ← group '{' '}' r
      return .sym "\\leanite" :: .grp a :: .grp b :: .grp c :: (← lexMath r)
    | _ => return .sym ("\\" ++ w) :: (← lexMath r)
  | '_' :: '{' :: cs => do let (a, r) ← closeGroup '{' '}' cs; return .sub a :: (← lexMath r)
  | c :: cs =>
    if c.isWhitespace then lexMath cs
    else if c.isAlpha then do
      let w := cs.takeWhile fun x => x == '\'' || x.isDigit
      return .id (String.ofList (c :: w)) :: (← lexMath (cs.drop w.length))
    else return .sym c.toString :: (← lexMath cs)

mutual
partial def pForm (s : String) : Except String Fm := do
  let (m, r) ← pExp 0 (← lexMath s.toList)
  unless r.isEmpty do throw s!"cannot read the formula ${s}$"
  return m
partial def pPrim : List MT → Except String (Fm × List MT)
  | .id n :: r => .ok (.v n, r)
  | .op f :: .sym "(" :: r => do
    let rec args (r : List MT) (acc : List Fm) : Except String (List Fm × List MT) := do
      let (a, r) ← pExp 0 r
      match r with
      | .sym "," :: r => args r (acc ++ [a])
      | .sym ")" :: r => return (acc ++ [a], r)
      | _ => throw "a bracket is not closed"
    let (as, r) ← args r []
    return (.ap f as, r)
  | .sym "\\leanite" :: .grp p :: .grp a :: .grp b :: r => return (.ite (← pForm p) (← pForm a) (← pForm b), r)
  | .sym "(" :: r => do
    let (a, r) ← pExp 0 r
    match r with | .sym ")" :: r => return (a, r) | _ => throw "a bracket is not closed"
  | .sym s :: _ => throw s!"{s} is not in the symbol table here"
  | _ => throw "a formula is incomplete"
partial def pExp (min : Nat) (ts : List MT) : Except String (Fm × List MT) := do
  let (l, r) ← pPrim ts
  loop l r
where loop (l : Fm) (ts : List MT) : Except String (Fm × List MT) := do
  match ts with
  | .sym t :: r =>
    if t == ")" || t == "," then return (l, ts)
    let some s := symbols.find? (fun s => s.tex == t || (s.neg != "" && s.neg == t)) | throw s!"{t} is not in the symbol table"
    if s.prec < min then return (l, ts)
    let (sub, r) := match r with | .sub a :: r => (some a, r) | _ => (none, r)
    -- operations associate to the left, "and"/"or" to the right, relations do not chain
    let (x, r) ← pExp (if s.cls == .conn then s.prec else s.prec + 1) r
    let m := if s.tex == t then Fm.bin s.lean sub l x else .nrel s.lean sub l x
    if s.cls == .rel then
      if let .sym t' :: _ := r then
        if symbols.any fun s' => s'.cls == .rel && (s'.tex == t' || s'.neg == t') then throw "two relations in a row"
    loop m r
  | [] => return (l, [])
  | _ => throw "an operator is missing in a formula"
end

/-! ### Sentences -/

abbrev P := StateT (List Tok) (Except String)
def fail {α} (want : String) : P α := do
  let ctx := " ".intercalate (((← get).take 6).map Tok.show)
  throw s!"expected {want}, found: {if ctx.isEmpty then "the end" else ctx}"
def tryT (ts : List Tok) : P Bool := do
  if ts.isPrefixOf (← get) then set ((← get).drop ts.length); return true else return false
def need (ts : List Tok) (want : String) : P Unit := do unless ← tryT ts do fail want
def ws (s : String) : List Tok := (s.splitOn " ").map .w
def math (want : String) : P String := do
  match ← get with | .m s :: r => set r; return s | _ => fail want
def form (want : String) : P Fm := do let s ← math want; match pForm s with | .ok m => return m | .error e => throw e
def noun (suffix : String := "") : P Name := do
  -- the longest noun wins
  let toks ← get
  let some (c, n) := (nouns.filter fun (_, n) => (ws (n ++ suffix)).isPrefixOf toks).foldl
    (fun b x => match b with | some y => if (ws x.2).length > (ws y.2).length then some x else b | none => some x) none
    | fail "a noun of the table"
  discard <| tryT (ws (n ++ suffix)); return c
def csv (s : String) : List String :=
  (s.splitOn ",").filterMap fun x => let x := x.trimAscii.toString; if x.isEmpty then none else some x
def members (s : String) : Option (List String × String) :=
  match s.splitOn "\\in" with | [a, b] => some (csv a, b.trimAscii.toString) | _ => none

def atom : P At := do
  if ← tryT (ws "there is") then
    let s ← math "variables"
    let some (vs, l) := members s | throw s!"cannot read ${s}$ after \"there is\""
    need [.w "with"] "with"; return .ex vs l (← form "a formula")
  else return .f (← form "a formula")
partial def side : P Side := do
  let a ← atom
  let rec more (w : String) (acc : List At) : P (List At) := do
    if ← tryT [.w w] then more w (acc ++ [← atom]) else return acc
  if ← tryT [.w "or"] then return { isOr := true, parts := ← more "or" [a, ← atom] }
  if ← tryT [.w "and"] then return { parts := ← more "and" [a, ← atom] }
  return { parts := [a] }
def sides : P (List Side) := do
  let a ← side
  if ← tryT (ws "if and only if") then return [a, ← side] else return [a]
def quant : P (List String × String) := do
  if ← tryT (ws "for all") then
    let s ← math "variables"
    let some q := members s | throw s!"cannot read ${s}$ after \"for all\""
    need [.p ','] "a comma"; return q
  else return ([], "")
partial def fms (acc : List Fm) : P (List Fm) := do
  let a ← form "a hypothesis"
  if ← tryT [.w "and"] then fms (acc ++ [a]) else return acc ++ [a]
def axiomP : P Ax := do
  let (vs, l) ← quant
  let hyps ← if ← tryT [.w "if"] then do let h ← fms []; need [.p ',', .w "then"] "\", then\""; pure h else pure []
  return { vs, l, hyps, sides := ← sides }
/-- A hypothesis of a lemma. Here "and" separates hypotheses, so each side is one formula. -/
def hypP : P Ax := do
  let (vs, l) ← quant
  let a ← form "a hypothesis"
  let one (m : Fm) : Side := { parts := [.f m] }
  if ← tryT (ws "if and only if") then return { vs, l, sides := [one a, one (← form "a formula")] }
  return { vs, l, sides := [one a] }

def tyOf (s : String) : Except String Ty :=
  match s.splitOn "^" with
  | [l] => .ok { l := l.trimAscii.toString }
  | [l, d] =>
    let n := (d.splitOn "\\partial").length - 1
    if n > 0 && d == "{" ++ String.join (List.replicate n "\\partial") ++ "}" then .ok { l := l.trimAscii.toString, duals := n }
    else .error s!"cannot read the set {s}"
  | _ => .error s!"cannot read the set {s}"

partial def concl : P Co := do
  if ← tryT (ws "the operation") then
    let o ← math "an operation"
    let some s := symbols.find? (·.tex == o) | throw s!"{o} is not in the symbol table"
    need [.w "on"] "on"; let l ← math "a carrier"; need [.w "is"] "is"
    for (c, a) in adjectives do if ← tryT [.w a] then return .opIs s.lean l c
    fail "an adjective of the table"
  match ← get with
  | .m t :: .w "is" :: .w "a" :: r =>
    set r; let c ← noun
    let rec defs (acc : List (Fm × Fm)) : P (List (Fm × Fm)) := do
      let s ← math "a definition"
      let parts := if (s.splitOn ":\\Leftrightarrow").length == 2 then s.splitOn ":\\Leftrightarrow" else s.splitOn ":="
      let [a, b] := parts | throw s!"cannot read the definition ${s}$"
      let d := (← pForm a, ← pForm b)
      if ← tryT [.w "and"] then defs (acc ++ [d]) else return acc ++ [d]
    let ds ← if ← tryT [.p ',', .w "where"] then defs [] else pure []
    return .isA (← tyOf t) c ds
  | .m t :: .w "as" :: r =>
    set r; let c ← noun "s"
    let [a, b] := t.splitOn "=" | throw s!"cannot read ${t}$"
    return .structEq (← tyOf a) (← tyOf b) c
  | _ => return .prop (← axiomP)

partial def lets (s : St) : P St := do
  let f ← math "a formula after Let"
  let mut s := s
  if ← tryT [.w "be"] then
    if ← tryT (ws "a decidable statement") then s := { s with bns := s.bns ++ [.dec f] }
    else if ← tryT [.w "a"] then
      if s.cars.any (·.l == f) then throw s!"{f} is declared twice"
      let i := s.cars.length
      let c : Carrier := { l := f, lean := (leanLetters.lookup f).getD f, univ := defaultUniv i }
      let toks ← get
      let isNoun := nouns.any fun (_, n) => (ws n).isPrefixOf toks
      if isNoun then s := { s with cars := s.cars ++ [{ c with cls := some (← noun) }] }
      else do need [.w "set"] "a noun of the table"; s := { s with cars := s.cars ++ [c] }
    else
      let c ← noun " structures"
      need [.w "on"] "on"; let l ← math "a carrier"
      unless s.cars.any (·.l == l) do throw s!"{l} is not declared as a carrier"
      s := { s with bns := s.bns ++ (csv f).map fun n => .str n l c }
  else
    let some (vs, l) := members f | throw s!"cannot read the declaration ${f}$"
    unless s.cars.any (·.l == l) do throw s!"{l} is not declared as a carrier"
    s := { s with bns := s.bns ++ vs.map fun n => .el n l true }
  if ← tryT [.w "and", .w "let"] then lets s
  else if ← tryT [.p '.', .w "Let"] then lets s
  else need [.p '.'] "a full stop"; return s

def statement : P St := do
  let mut s : St := { co := default }
  if ← tryT [.w "Let"] then s ← lets s
  if ← tryT [.w "If"] then
    let rec hs (n : Nat) (b : List Bn) (an : List Ax) : P (List Bn × List Ax) := do
      let a ← hypP
      let (b, an) ← match ← get with
        | .c "leanhyp" h :: r =>
          set r; unless an.isEmpty do throw "a hypothesis with a name follows one without a name"
          pure (b ++ [Bn.hy h a], an)
        | _ => pure (b, an ++ [a])
      match n with
      | 0 => throw "too many hypotheses"
      | n+1 => if ← tryT [.w "and"] then hs n b an else return (b, an)
    let (b, an) ← hs 100 [] []
    s := { s with bns := s.bns ++ b, anon := an }
    need [.p ',', .w "then"] "\", then\""
  else need [.w "Then"] "If or Then"
  s := { s with co := ← concl }
  need [.p '.'] "a full stop"
  return s
def finish : P Unit := do unless (← get).isEmpty do fail "the end of the item"

/-- Every letter in a formula must have been declared. -/
def St.check (s : St) : Except String Unit := do
  let names := s.bns.map (·.name)
  let ls := s.cars.map (·.l)
  let ck (a : Ax) : Except String Unit := do
    for x in a.vars do unless names.contains x do throw s!"{x} is not declared"
    for l in a.letters do unless ls.contains l do throw s!"{l} is not declared as a carrier"
    for x in a.fms.flatMap Fm.subs do
      unless s.bns.any (fun | .str n .. => n == x | _ => false) do throw s!"{x} is not declared as a structure"
  for h in s.hyps do ck h
  match s.co with
  | .prop a => ck a
  | .isA t _ ds =>
    unless ls.contains t.l do throw s!"{t.l} is not declared as a carrier"
    for (l, r) in ds do for x in r.vars do unless l.vars.contains x || names.contains x do throw s!"{x} is not declared"
  | .opIs _ l _ => unless ls.contains l do throw s!"{l} is not declared as a carrier"
  | .structEq a b _ => for t in [a, b] do unless ls.contains t.l do throw s!"{t.l} is not declared as a carrier"

partial def optionList (s : List Char) : Except String (List (String × String)) := do
  let s := s.dropWhile fun c => c.isWhitespace || c == ','
  if s.isEmpty then return []
  let k := s.takeWhile (· != '=')
  let (v, r) ← group '{' '}' (s.drop (k.length + 1))
  return (String.ofList k, v) :: (← optionList r)
def pairs (s : String) : List (String × String) :=
  (csv s).filterMap fun x => match x.splitOn "=" with | [a, b] => some (a, b) | _ => none

/-- Apply the options to a statement read with the defaults. -/
def St.withOptions (s : St) (o : List (String × String)) : Except String St := do
  let g k := (o.lookup k).getD ""
  let expl := csv (g "explicit"); let impl := csv (g "implicit")
  let hyps := s.hyps
  let cars := s.cars.map fun c => { c with
    lean := ((pairs (g "carrier")).lookup c.l).getD c.lean
    univ := ((pairs (g "universe")).lookup c.l).getD c.univ
    inst := (pairs (g "instance")).lookup c.l
    explicit := expl.contains c.l }
  let bns := (defaultOrder s.bns).map fun
    | .el n l _ => Bn.el n l (impl.contains n || (defaultImpl hyps s.co n && !expl.contains n))
    | b => b
  let ord := csv (g "order")
  let bns ← if ord.isEmpty then pure bns else
    if ord.length != bns.length then throw "order= must name every variable and named hypothesis"
    else ord.mapM fun n => match bns.find? (·.name == n) with | some b => .ok b | none => .error s!"{n} in order= is not declared"
  return { s with cars, bns }

partial def undoc (s : String) : Except String String := go s.toList where
  go : List Char → Except String String
  | [] => .ok ""
  | '\\' :: c :: r => do
    if !c.isAlpha then return c.toString ++ (← go r)
    let w := String.ofList ((c :: r).takeWhile Char.isAlpha)
    let (a, r) ← group '{' '}' ((c :: r).drop w.length)
    let x ← match w with
      | "leancode" => return "`" ++ (← go a.toList) ++ "`" ++ (← go r)
      | "emph" => pure ("*" ++ a ++ "*") | "leantick" => pure "`"
      | "textbackslash" => pure "\\" | "textasciicircum" => pure "^" | "textasciitilde" => pure "~"
      | _ => throw s!"the command \\{w} has no meaning in a docstring"
    return x ++ (← go r)
  | c :: r => return c.toString ++ (← go r)

def takeDoc : P (Option String) := do
  match ← get with | .c "leandoc" d :: r => set r; return some (← undoc d) | _ => return none

partial def splitAt1 (s sep : String) : Option (String × String) :=
  match s.splitOn sep with | a :: b :: r => some (a, sep.intercalate (b :: r)) | _ => none

/-- Read the next item of the file. -/
def readItem (env : String) (src : String) : Except String (Item × String) := do
  let some (body, rest) := splitAt1 src ("\\end{" ++ env ++ "}") | throw s!"no \\end\{{env}}"
  if env == "leancommand" then
    let b := body.toList.dropWhile (· == '\n') |>.reverse.dropWhile (· == '\n') |>.reverse
    return ({ kind := "command", body := .raw (String.ofList b) }, rest)
  let (opts, text) ← group '[' ']' body.toList
  let o ← optionList opts.toList
  for (k, _) in o do unless ["name","attr","carrier","universe","instance","implicit","explicit","order","protected"].contains k do
    throw s!"unknown option {k}"
  let g k := (o.lookup k).getD ""
  if env == "leanclass" then
    let some (head, fs) := splitAt1 (String.ofList text) "\\begin{leanfields}" | throw "no list of fields"
    let some (fs, _) := splitAt1 fs "\\end{leanfields}" | throw "the list of fields is not closed"
    let ((doc, par, l), _) ← (do
      let doc ← takeDoc
      need [.w "A"] "A"
      let .c "emph" n :: r ← get | fail "the new noun"
      set r; unless nounOf (g "name").toName == some n do throw s!"{n} is not the noun of {g "name"}"
      need [.w "is", .w "a"] "is a"; let p ← noun; let l ← math "a letter"; need [.w "with"] "with"; finish
      return (doc, p, l) : P _).run (← lexText head.toList)
    let prot := csv (g "protected")
    let rec fields (n : Nat) (acc : List Field) : P (List Field) := do
      match n, ← get with
      | n+1, .c "leanfield" f :: r =>
        set r
        let ax ← if ← tryT (ws "a binary operation") then do
            let m ← math "the operation"; unless m == s!"\\operatorname\{{f}}" do throw s!"${m}$ is not the operation {f}"
            need [.w "on", .m l] s!"on ${l}$"; pure none
          else pure (some (← axiomP))
        need [.p '.'] "a full stop"
        let doc ← takeDoc
        fields n (acc ++ [{ name := f, doc, prot := prot.contains f, ax }])
      | _, _ => finish; return acc
    let (fl, _) ← (fields 200 []).run (← lexText fs.toList)
    let ops := (fl.filter (·.ax.isNone)).map (·.name)
    for f in fl do if let some a := f.ax then
      for x in a.vars do throw s!"{x} is not declared in the axiom {f.name}"
      for x in a.letters do unless x == l do throw s!"{x} is not declared as a carrier in the axiom {f.name}"
      for x in a.fms.flatMap Fm.ops do unless ops.contains x do throw s!"the operation {x} in the axiom {f.name} is not declared"
    let lean := ((pairs (g "carrier")).lookup l).getD ((leanLetters.lookup l).getD l)
    let univ := ((pairs (g "universe")).lookup l).getD "u"
    return ({ kind := "class", name := g "name", attr := g "attr", doc, body := .cls par l lean univ fl }, rest)
  let toks ← lexText text
  if env == "leanalias" then
    let ((a, b, c), _) ← (do
      need (ws "The two directions of") "The two directions of"
      let .c "leanref" a :: r ← get | fail "\\leanref"
      set r; need [.w "are"] "are"
      let .c "leanname" b :: r ← get | fail "\\leanname"
      set r; need [.w "and", .p ',', .w "conversely", .p ','] "and, conversely,"
      let .c "leanname" c :: r ← get | fail "\\leanname"
      set r; need [.p '.'] "a full stop"; finish; return (a, b, c) : P _).run toks
    return ({ kind := "alias", name := b, body := .alias2 a b c }, rest)
  let ((doc, st), _) ← (do let d ← takeDoc; let s ← statement; finish; return (d, s) : P _).run toks
  let st ← st.withOptions o
  st.check
  let some (pre, r) := splitAt1 rest "\\begin{leanproof}\n" | throw "no proof"
  unless pre.trimAscii.isEmpty do throw s!"no proof after {g "name"}"
  let some (proof, rest) := splitAt1 r "\n\\end{leanproof}" | throw "the proof is not closed"
  let kind := match env with | "leandefinition" => "def" | "leaninstance" => "instance" | _ => "theorem"
  return ({ kind, name := g "name", attr := g "attr", doc, body := .st st proof }, rest)

partial def readFile (s : String) : Except String (List Item) := go s where
  envs := ["leanlemma", "leandefinition", "leaninstance", "leanclass", "leanalias", "leancommand"]
  go (s : String) : Except String (List Item) := do
    let cs := s.toList.dropWhile Char.isWhitespace
    let s := String.ofList cs
    if s.isEmpty || s.startsWith "\\end{document}" then return []
    for (k, n) in [("\\section", 3), ("\\subsection", 4)] do
      if s.startsWith (k ++ "{") then
        let (t, r) ← group '{' '}' (cs.drop k.length)
        return { kind := "heading", body := .heading n (← undoc t) } :: (← go (String.ofList r))
    for e in envs do
      let b := "\\begin{" ++ e ++ "}"
      if s.startsWith b then
        let (i, r) ← match readItem e (String.ofList (cs.drop b.length)) with
          | .ok x => pure x
          | .error m => throw s!"{((String.ofList (cs.take 70)).splitOn "\n").head!}: {m}"
        return i :: (← go r)
    throw s!"cannot read: {((String.ofList (cs.take 80)).splitOn "\n").head!}"

/-! ## Middle form → Lean source -/

structure LeanCtx where
  car : String → String
  /-- the carrier whose operations a dual inherits: written `(α := α)` -/
  ofCar : Option String := none
  /-- inside a class, its own fields are plain names -/
  own : List String := []

partial def Fm.lean (c : LeanCtx) (m : Fm) (min : Nat := 0) : String :=
  let par (p : Nat) (s : String) := if p < min then s!"({s})" else s
  match m with
  | .v n => n
  | .ap f as =>
    let head := if c.own.contains f then f else match opFields.lookup f with
      | some (k, _) => s!"{k}.{f}" ++ (match c.ofCar with | some a => s!" (α := {a})" | none => "") | none => f
    par 1024 (" ".intercalate (head :: as.map (·.lean c 1025)))
  | .ite p a b => par 1024 s!"ite {p.lean c 1025} {a.lean c 1025} {b.lean c 1025}"
  | .bin op none l r =>
    let s := (symL op).get!
    let (pl, pr) := match s.cls with | .oper => (s.prec, s.prec + 1) | .rel => (51, 51) | .conn => (s.prec + 1, s.prec)
    par s.prec s!"{l.lean c pl} {op} {r.lean c pr}"
  | .bin op (some a) l r => s!"(haveI := {a}; {(Fm.bin op none l r).lean c})"
  | .nrel op none l r => par 40 s!"¬{l.lean c 51} {op} {r.lean c 51}"
  | .nrel op (some a) l r => s!"(haveI := {a}; {(Fm.nrel op none l r).lean c})"

def Side.lean (c : LeanCtx) (last : Bool) (s : Side) : String :=
  let one := s.parts.length == 1
  let p := if one then 0 else if s.isOr then 31 else 36
  (if s.isOr then " ∨ " else " ∧ ").intercalate (s.parts.map fun
    | .f m => m.lean c p
    | .ex vs _ m => let t := s!"∃ {" ".intercalate vs}, {m.lean c}"; if one && last then t else s!"({t})")
/-- `arg`: the statement stands to the left of an arrow or after one. -/
def Ax.lean (c : LeanCtx) (a : Ax) (arg : Bool := false) : String :=
  let q := if a.vs.isEmpty then "" else s!"∀ {" ".intercalate a.vs} : {c.car a.l}, "
  let h := String.join (a.hyps.map fun h => h.lean c 26 ++ " → ")
  let n := a.sides.length
  let s := " ↔ ".intercalate (a.sides.zipIdx.map fun (s, i) => s.lean c (i + 1 == n))
  let s := if n > 1 && !a.hyps.isEmpty then s!"({s})" else s
  if arg && (n > 1 || !a.vs.isEmpty || !a.hyps.isEmpty) then s!"({q}{h}{s})" else q ++ h ++ s

def univLean (u : String) : String := if u == "*" then "Type*" else s!"Type {u}"

def St.binders (s : St) : String := Id.run do
  let car l := ((s.cars.find? (·.l == l)).map (·.lean)).getD l
  let c : LeanCtx := { car }
  let mut out : List String := []
  for k in s.cars do
    out := out ++ [if k.explicit then s!"({k.lean} : {univLean k.univ})" else s!"\{{k.lean} : {univLean k.univ}}"]
    if let some cl := k.cls then out := out ++ [match k.inst with | some i => s!"[{i} : {cl} {k.lean}]" | none => s!"[{cl} {k.lean}]"]
  let mut bs := s.bns
  while !bs.isEmpty do
    match bs with
    | .el n l i :: _ =>
      let run := bs.takeWhile fun | .el _ l' i' => l' == l && i' == i | _ => false
      let ns := " ".intercalate (run.map (·.name))
      out := out ++ [if i then s!"\{{ns} : {car l}}" else s!"({ns} : {car l})"]
      bs := bs.drop run.length
      let _ := n
    | .str _ l k :: _ =>
      let run := bs.takeWhile fun | .str _ l' k' => l' == l && k' == k | _ => false
      out := out ++ [s!"\{{" ".intercalate (run.map (·.name))} : {k} {car l}}"]
      bs := bs.drop run.length
    | .dec n :: r => out := out ++ [s!"({n} : Prop) [Decidable {n}]"]; bs := r
    | .hy n a :: r => out := out ++ [s!"({n} : {a.lean c})"]; bs := r
    | [] => pure ()
  -- a binder that would pass column 90 goes to a new line
  let mut txt := ""; let mut col := 30
  for b in out do
    if col + b.length > 90 then txt := txt ++ "\n    " ++ b; col := 4 + b.length
    else txt := txt ++ " " ++ b; col := col + 1 + b.length
  return txt

def Item.lean (i : Item) : String :=
  let doc (ind : String) : Option String → String | some d => s!"{ind}/--{d}-/\n" | none => ""
  let attr := if i.attr == "" then "" else s!"@[{i.attr}]\n"
  match i.body with
  | .heading n t => "/-!\n" ++ String.ofList (List.replicate n '#') ++ " " ++ t ++ "\n-/\n"
  | .raw t => t ++ "\n"
  | .alias2 o f b => s!"alias ⟨{f}, {b}⟩ := {o}\n"
  | .cls par l lean univ fs =>
    let c : LeanCtx := { car := fun x => if x == l then lean else x, own := fs.map (·.name) }
    doc "" i.doc ++ attr ++ s!"class {i.name} ({lean} : {univLean univ}) extends {par} {lean} where\n" ++
    String.join (fs.map fun f => doc "  " f.doc ++ "  " ++ (if f.prot then "protected " else "") ++ f.name ++ " : " ++
      (match f.ax with | none => s!"{lean} → {lean} → {lean}" | some a => a.lean c) ++ "\n")
  | .st s proof =>
    let car l := ((s.cars.find? (·.l == l)).map (·.lean)).getD l
    let tyLean (t : Ty) := (List.replicate t.duals ()).foldl (fun a _ => a ++ "ᵒᵈ") (car t.l)
    let c : LeanCtx := { car }
    let nm := if i.name == "" then "" else " " ++ i.name
    let head := doc "" i.doc ++ attr ++ i.kind ++ nm ++ s.binders ++ " :\n    " ++ String.join (s.anon.map fun a => a.lean c true ++ " → ")
    match s.co with
    | .prop a => head ++ a.lean c (!s.anon.isEmpty && a.sides.length > 1) ++ " " ++ proof ++ "\n"
    | .opIs op l adj => head ++ s!"{adj} (α := {car l}) (· {op} ·) {proof}\n"
    | .structEq a b k =>
      let st (t : Ty) : String := match t.duals with
        | 0 => ((s.cars.find? (·.l == t.l)).bind (·.inst)).getD "inferInstance"
        | n+1 => s!"{(dualInst.lookup k).get!} {tyLean { t with duals := n }}"
      head ++ s!"{st a} = {st b} {proof}\n"
    | .isA t k ds =>
      let c := { c with ofCar := if t.duals > 0 then some (car t.l) else none }
      let field (d : Fm × Fm) : String := match d.1 with
        | .bin op _ l r => (((opFields.find? (·.2.2 == some op)).map (·.1)).getD op) ++ s!" {l.lean c} {r.lean c}"
        | .ap f as => " ".intercalate (f :: as.map (·.lean c 1025))
        | m => m.lean c
      head ++ s!"{k} {tyLean t} where\n" ++ String.join (ds.map fun d => s!"  {field d} := {d.2.lean c}\n") ++
        (if proof.trimAscii.isEmpty then "" else proof ++ "\n")

end TwoWay
