import Voc
/-! # The middle form: terms and declarations, and how they are printed -/
open Lean
namespace TwoWay

/-- kinds of binding: for all (statement), product of sets, there is, function, subset `{x : X // p x}` -/
inductive Q | all | pi | ex | lam | set deriving Inhabited, BEq, Repr

mutual
inductive Tm where
  | v (n : String)
  | num (n : String)
  | hole
  /-- `_` in Lean; the reader sees what Lean put there -/
  | filled (t : Tm)
  /-- a missing last argument, `t(·)` -/
  | slot
  /-- a row of the vocabulary, with explicit universes if the source has them -/
  | voc (m us : String) (extra : Option Tm) (args : List Tm)
  /-- another constant, as the source writes it -/
  | op (n : String)
  | app (f : Tm) (args : List Tm)
  /-- `P.le`, where Lean takes `P` as an argument that is not written: printed `le_P` -/
  | dot (t : Tm) (field : String)
  /-- `θ.toCongruence` for a `θ` with more structure: printed as `θ` -/
  | up (t : Tm) (field : String)
  /-- an argument that Lean adds and the source must leave out: inside the rules for `GenF`, the lattice `B` -/
  | auto (t : Tm)
  /-- the place `·` of a function, and the brackets `(· ∈ l)` that belong to it -/
  | cdot
  | sect (t : Tm)
  /-- `x i` for tuples and families, printed `x_i` -/
  | sub (f i : Tm)
  | bin (o : String) (l r : Tm)
  | not (t : Tm)
  | quant (q : Q) (bs : List Bd) (b : Tm)
  | tup (ts : List Tm)
  | pair (ts : List Tm)
  | asc (e t : Tm)
  | letI (v b : Tm)
  /-- `Type u`, `Prop`, … -/
  | sort (s : String)
  /-- a proof inside a term: Lean code, shown as a check mark -/
  | prf (s : String)
  /-- Lean code without words -/
  | code (s : String)
  deriving Inhabited, BEq, Repr
/-- bound variables of one set. `kind`: "" explicit, "i" implicit, "s" strict, "c" instance, "m" for `∃ x ∈ L`. -/
inductive Bd where
  | mk (names : List String) (kind : String) (ty : Option Tm)
  deriving Inhabited, BEq, Repr
end
def Bd.names : Bd → List String | .mk n _ _ => n
def Bd.kind : Bd → String | .mk _ k _ => k
def Bd.ty : Bd → Option Tm | .mk _ _ t => t

/-- What a binder says. -/
inductive Role
  /-- an element or a structure -/
  | el
  /-- an assumption -/
  | hyp
  deriving Inhabited, BEq, Repr
structure Bn where
  bd : Bd
  role : Role := .el
  deriving Inhabited, BEq, Repr

structure Fld where
  name : String
  /-- names bound on the left, for `act f a := …` -/
  args : List String := []
  prop : Bool := false
  val : Tm
  doc : Option String := none
  deriving Inhabited, BEq, Repr
structure Rule where
  name : String
  bns : List Bn := []
  /-- the statement or set after the colon -/
  ty : Option Tm := none
  /-- for the reader only -/
  shows : Option Tm := none
  doc : Option String := none
  deriving Inhabited, BEq, Repr

inductive Body where
  /-- a statement with its proof -/
  | thm (bns : List Bn) (co : Tm) (proof : String)
  /-- a definition: left side, set, value -/
  | df (bns : List Bn) (lhs : Tm) (ty : Option Tm) (isProp : Bool) (val : Tm)
  | eqs (bns : List Bn) (lhs : Tm) (ty : Option Tm) (es : List (List Tm × Tm × Tm))
  | wher (bns : List Bn) (lhs : Tm) (ty : Option Tm) (fs : List Fld) (rest : String)
  | raw (bns : List Bn) (lhs : Tm) (ty : Option Tm) (code : String)
  | struct (bns : List Bn) (lhs : Tm) (ext : List Tm) (isProp : Bool) (fs : List Fld)
  | ind (bns : List Bn) (lhs : Tm) (ty : Option Tm) (rs : List Rule)
  | setting (bns : List Bn)
  /-- Lean commands that are not printed -/
  | cmd (text : String)
  | scope (what name : String)
  | header (text : String)
  | remark (style text : String)
  | code (why text : String)
  deriving Inhabited, BEq, Repr
structure Item where
  /-- theorem, def, abbrev, instance, structure, class, inductive -/
  kind : String := ""
  name : String := ""
  attr : String := ""
  /-- the classes after `deriving` -/
  deriv : String := ""
  priv : Bool := false
  doc : Option String := none
  body : Body
  sketch : String := ""
  /-- the Lean source, for Markdown -/
  src : String := ""
  /-- models that the settings above have introduced, with the letters they are printed with -/
  algs : List (String × String) := []
  /-- the variables of the settings above, with their types -/
  sets : List (String × Tm) := []
  deriving Inhabited, Repr, BEq
def Item.core (i : Item) : Item := { i with sketch := "", src := "", algs := [], sets := [] }

/-- A row with more arguments than it takes: a member of a class or theory, else a value. -/
def applied (h : Tm) (as : List Tm) : Tm := match h, as with
  | h, [] => h
  | .voc m .., [a] => if setRows.contains m && a != .slot then .voc "isIn" "" none [h, a] else .app h as
  | .voc m .., [n, l, r] => if theoryRows.contains m && !as.contains .slot then .voc "Axm" "" none [h, n, l, r] else .app h as
  | _, _ => .app h as

/-! ## Printing. `md`: standard LaTeX without our macros, for Markdown. -/

structure Style where
  md : Bool := false
  /-- models in scope: the Lean name and the letter that is printed in bold -/
  algs : List (String × String) := []
  /-- variables of the settings with their types -/
  sets : List (String × Tm) := []
  /-- structures that the page has to name: two of them on one set occur together -/
  named : List String := []
  /-- show the maps that the page hides otherwise, such as `Subvariety.obj` -/
  full : Bool := false
  /-- mark the words that stand for a constant, for the linked document -/
  links : Bool := false
abbrev P := ReaderM Style

/-- The letter for a variable of this type, if it is a model or a family of models: the letter of its set.
`""` if the set has no letter of its own. -/
partial def algSet : Tm → Option String
  | .voc "Mod" _ _ [_, c] => some (match c with | .v n | .sub (.v n) _ | .app (.v n) _ => n | _ => "")
  | .quant .pi _ b => algSet b
  | _ => none
/-- letters that the table already prints in bold -/
def boldTaken : List String := ["F", "P"]
/-- These names now mean something else. -/
def Style.drop (s : Style) (ns : List String) : Style := { s with algs := s.algs.filter fun (n, _) => !ns.contains n }
/-- A model on `A` gets the letter `A`, and a second one on the same set `A'`. Where the set has no letter,
the model keeps its Lean name. -/
def Style.bind (s : Style) (bs : List Bd) : Style := bs.foldl (init := s) fun s b => b.names.foldl (init := s) fun s n => Id.run do
  let s := s.drop [n]
  let some l := b.ty.bind algSet | return s
  let mut l := if l == "" || boldTaken.contains l then n else l
  while s.algs.any (·.2 == l) do l := l ++ "'"
  return { s with algs := s.algs ++ [(n, l)] }

/-- text inside a macro argument -/
def esc (s : String) : String := String.join (s.toList.map fun c => match c with
  | '\\' => "\\textbackslash{}" | '{' => "\\{" | '}' => "\\}" | '_' => "\\_" | '%' => "\\%" | '#' => "\\#" | '&' => "\\&"
  | '$' => "\\$" | '^' => "\\textasciicircum{}" | '~' => "\\textasciitilde{}" | c => c.toString)

def subDigits (s : List Char) : String := String.ofList (s.map fun c => Char.ofNat (c.toNat - '₀'.toNat + 48))
def isSub (c : Char) : Bool := '₀' ≤ c && c ≤ '₉'
def varTex (n : String) : String :=
  if n == "_" then "\\_" else
  let cs := n.toList
  let base := String.ofList (cs.filter fun c => !isSub c && c != '\'')
  let b := match greek.lookup base with | some g => g | none => if base.length == 1 then base else s!"\\mathit\{{esc base}}"
  b ++ String.ofList (cs.filter (· == '\'')) ++ (let d := cs.filter isSub; if d.isEmpty then "" else "_{" ++ subDigits d ++ "}")
/-- a variable, in bold if it is a model -/
def nameTex (n : String) : P String := do
  let some l := (← read).algs.lookup n | return varTex n
  if (← read).md then return (if (varTex l).startsWith "\\" then "\\boldsymbol{" else "\\mathbf{") ++ varTex l ++ "}"
  return "\\alg{" ++ varTex l ++ "}{" ++ esc n ++ "}"
/-- a structure read as a simpler one is the same structure -/
def Tm.bare : Tm → Tm | .voc "resToPom" _ _ [t] | .up t _ | .filled t | .auto t => t.bare | t => t
/-- is the last argument of this row missing? -/
def fnForm (r : Row) (as : List Tm) : Bool := r.fn != "" && as.getLast? == some .slot
partial def Tm.mentions (n : String) : Tm → Bool
  | .v m => m == n
  | .voc _ _ e as => as.any (Tm.mentions n) || (e.map (Tm.mentions n)).getD false
  | .tup as | .pair as => as.any (Tm.mentions n) | .app f as => f.mentions n || as.any (Tm.mentions n)
  | .sub a b | .bin _ a b | .asc a b | .letI a b => a.mentions n || b.mentions n
  | .not a | .dot a _ | .up a _ | .sect a | .filled a | .auto a => a.mentions n
  | .quant _ bs b => bs.any (·.names.contains n) || b.mentions n | .code _ => true | _ => false
/-- Does the page name the structure `#1`? A variable is named only if another structure on the same set occurs
in the item; anything built from variables is always named. -/
def needsIndex (st : Style) (r : Row) (as : List Tm) : Bool :=
  if r.idx == "" then false
  -- a residuated frame has the relation N
  else if r.m == "polInc" then as.head? matches some (.up _ _)
  -- the preorder of a congruence has a sign of its own
  else if r.m == "preLe" then as.head? matches some (.voc "conToPre" ..)
  else if ownRule.readAs.contains r.m then false
  -- the variables x, y, z of the term conditions are named already
  else if r.m == "genVar" then match as with | [.voc x "" _ []] => (rowM x).any (·.tex.startsWith "\\mathsf") | _ => false
  -- `t(x,y,z)`, not `t((x,y,z))`
  else if r.m == "condVal" then match as with | [_, .voc t "" _ xs, _] => (t == "triple" || t == "quadruple") && some xs.length == (rowM t).map (·.arity) | _ => false
  else if r.m == "strLift" then !(as.head? matches some (.v _))
  else if bigs.any (·.1 == r.m) then (as.headD .hole).mentions "i"
  else match (as.headD .hole).bare with | .v n => st.named.contains n | .hole => false | _ => true
def lastPart (s : String) : String := ((s.splitOn ".").getLastD s)

/-- `∀ x, x ∈ a → p` as `∀ x ∈ a, p`; the binder has kind `b` and carries the statement `x ∈ a` -/
def Tm.bounded : Tm → Tm
  | t@(.quant .all [.mk [x] "" ty] (.bin "⇒" m@(.voc r "" _ as) b)) => match rowM r with
    | some r => if (r.fn != "" || r.m == "isIn") && (r.tex.splitOn "\\in").length > 1 && as.getLast? == some (.v x) && !(as.dropLast.any (Tm.mentions x)) then .quant .all [.mk [x] "b" (some (match ty with | some ty => .asc m ty | none => m))] b else t
    | none => t
  | t => t
/-- the other way -/
def allOf (gs : List Bd) (b : Tm) : Tm := match gs with
  | [.mk [x] "b" (some (.asc m ty))] => .quant .all [.mk [x] "" (some ty)] (.bin "⇒" m b)
  | [.mk [x] "b" (some m)] => .quant .all [.mk [x] "" none] (.bin "⇒" m b) | _ => .quant .all gs b

partial def Tm.prec : Tm → Nat
  | .dot t "val" => t.prec
  | .quant .set .. => 100
  | .v _ | .num _ | .hole | .slot | .cdot | .sect _ | .dot .. | .op _ | .tup _ | .pair _ | .code _ | .prf _ | .sort _ | .app .. | .sub .. => 100
  | .voc m _ _ as => match rowM m with
    | some r => if fnForm r as then (if r.fn == "#1" then (as.head?.map Tm.prec').getD 100 else if r.fn.contains '#' then 90 else 100)
      else if r.tex == "#1" then (as.head?.map Tm.prec').getD 100 else r.prec
    | none => 100
  | .bin "→" (.voc "Below" ..) _ => 95
  | .bin o .. => ((opL o).map (·.prec)).getD 0
  | .not _ => 40
  | .filled t | .auto t | .up t _ => Tm.prec' t
  | .quant .. | .letI .. => 0
  | .asc e _ => e.prec
where Tm.prec' (t : Tm) : Nat := t.prec

/-- put arguments into a LaTeX template -/
def fill (tex : String) (extra : String) (args : Array String) : String := Id.run do
  let mut out := ""; let mut cs := tex.toList
  while !cs.isEmpty do
    match cs with
    | '#' :: d :: r =>
      let i := d.toNat - 48
      out := out ++ (if i == 0 then extra else args.getD (i-1) "?"); cs := r
    | c :: r => out := out.push c; cs := r
    | [] => pure ()
  return out

mutual
partial def Tm.tex (t : Tm) : P String := do
  let md := (← read).md
  match t.bounded with
  | .v n => nameTex n
  | .num n => return n
  | .hole => return if md then "\\_" else "\\leanblank{}"
  | .filled t => if md then t.tex else return "\\leanblank{" ++ (← t.tex) ++ "}"
  | .auto t => if md then t.tex else return "\\leanauto{" ++ (← t.tex) ++ "}"
  | .slot => return if md then "\\cdot" else "\\leanslot{}"
  -- the inclusion of a subset is not shown
  | .dot t "val" => if md then t.tex else return "\\leanval{" ++ (← t.tex) ++ "}"
  | .dot t f => do let t ← t.tex; return if let some s := fieldSigns.lookup f then (if md then "{" ++ s ++ "_{" ++ t ++ "}}" else "\\leansign{" ++ f ++ "}{" ++ t ++ "}") else if md then "\\mathrm{" ++ esc f ++ "}_{" ++ t ++ "}" else "\\leandot{" ++ t ++ "}{" ++ esc f ++ "}"
  | .up t f => do
    let s ← if md then t.tex else pure ("\\leanup{" ++ (← t.tex) ++ "}{" ++ esc f ++ "}")
    return if (← read).full then (if md then "\\mathrm{" ++ esc f ++ "}(" ++ s ++ ")" else "\\leannamed{" ++ esc f ++ "}{" ++ s ++ "}") else s
  | .cdot => return if md then "\\cdot" else "\\leancdot{}"
  | .sect t => do let t ← t.tex; return if md then "(" ++ t ++ ")" else "\\leansect{" ++ t ++ "}"
  | .op n => return if md then s!"\\mathrm\{{esc (lastPart n)}}" else s!"\\leanop\{{esc n}}"
  | .sort s => return if md then (if s == "Prop" then "\\mathrm{Prop}" else "\\mathrm{Set}") else s!"\\leansort\{{esc s}}"
  | .prf s => return if md then "\\checkmark" else s!"\\leanprf\{{esc s}}"
  | .code s => return if md then "\\_".intercalate ((s.splitOn "_").map fun p => if p == "" then "" else s!"\\texttt\{{esc p}}") else s!"\\leanterm\{{esc s}}"
  | .voc m us ex as =>
    let some r := rowM m | return "?"
    if us == "" then if let some s ← bigTex m as then return s
    if us == "" then match m, as with
      -- `{i | p(i)} ∈ U`
      | "inFilter", [u, .quant .lam [bd] p] =>
        let u ← u.at 51
        return ← withReader (·.bind [bd]) do
          let (g, p) := (← bd.tex, ← p.tex)
          return if md then "\\{" ++ g ++ "\\mid " ++ p ++ "\\}\\in " ++ u else "\\inFilterSet{" ++ u ++ "}{" ++ g ++ "}{" ++ p ++ "}"
      -- the fact `x ≤ y`
      | "factRel", [.voc "pomRelLe" "" _ [], .voc "consT" "" _ [x, .voc "consT" "" _ [y, .voc "nilT" "" _ []]]] =>
        let (x, y) := (← x.at 51, ← y.at 51)
        return if md then x ++ "\\le " ++ y else "\\factLe{" ++ x ++ "}{" ++ y ++ "}"
      | _, _ => pure ()
    let isFn := fnForm r as
    let isAt := !isFn && needsIndex (← read) r as
    let (m, tpl) := if isFn then (m ++ "Fn", r.fn) else if isAt then (m ++ "At", r.idx) else (m, r.tex)
    let mut i := 0; let mut out : Array String := #[]
    for a in as do
      i := i + 1
      out := out.push (← if r.tight.contains i then a.at 95 else if r.prec < 100 && r.prec ≥ 40 then a.at (r.prec+1) else a.tex)
    let e ← match ex with | some e => e.tex | none => pure "\\cdot"
    -- a map that the page hides otherwise
    let show' (s : String) : P String := do
      if !(← read).full || !r.bare || r.fn != "" then return s
      let n := esc (lastPart r.const.toString)
      return if md then "\\mathrm{" ++ n ++ "}(" ++ s ++ ")" else "\\leannamed{" ++ n ++ "}{" ++ s ++ "}"
    if md then return ← show' (fill tpl e out)
    show' <| "\\" ++ m ++ (if r.extra == "" then "" else s!"[{e}]") ++ (if out.isEmpty && r.extra == "" then "{}" else String.join (out.toList.map fun a => "{" ++ a ++ "}")) ++
      (if us == "" then "" else s!"\\univ\{{esc us}}")
  | .app f as => return (← f.at 95) ++ "(" ++ ", ".intercalate (← as.mapM Tm.tex) ++ ")"
  | .sub f i =>
    let b ← f.at 100
    let b := if (b.splitOn "_{").length > 1 then "(" ++ b ++ ")" else b
    return b ++ "_{" ++ (← i.tex) ++ "}"
  | .bin "→" (.voc "Below" _ _ [n]) b => return (← b.at 96) ++ "^{" ++ (← n.tex) ++ "}"
  | .bin o l r =>
    let some p := opL o | return "?"
    return (← l.at (p.prec + 1)) ++ p.tex ++ " " ++ (← r.at (if p.right then p.prec else p.prec + 1))
  | .not t => return "\\lnot " ++ (← t.at 95)
  | .asc e ty => if md then e.tex else return s!"\\leanas\{{← e.tex}}\{{← ty.tex}}"
  | .letI v b => return s!"\\text\{with }{← v.tex}\\text\{: }{← b.tex}"
  | .tup ts => return "\\langle " ++ ", ".intercalate (← ts.mapM Tm.tex) ++ "\\rangle"
  | .pair ts => return "(" ++ ", ".intercalate (← ts.mapM Tm.tex) ++ ")"
  | .quant q bs b => withReader (·.bind bs) do
    let gs ← bs.mapM Bd.tex
    match q with
    | .lam =>
      let g := ", ".intercalate gs
      let typed := bs.any (·.ty.isSome) || bs.length > 1 || bs.any (·.names.length != 1)
      return (if typed then s!"({g})" else g) ++ "\\mapsto " ++ (← b.tex)
    | .all => return "\\forall " ++ ", ".intercalate gs ++ "\\colon " ++ (← b.tex)
    | .ex => return "\\exists " ++ ", ".intercalate gs ++ "\\colon " ++ (← b.tex)
    | .set => return "\\{" ++ ", ".intercalate gs ++ "\\mid " ++ (← b.tex) ++ "\\}"
    | .pi => return "\\textstyle\\prod_{" ++ ", ".intercalate gs ++ "}" ++ (← b.at 60)
/-- `⋁ᵢ aᵢ`, and `⋁ {f(x) | p(x)}` for a family on a subset -/
partial def bigTex (m : String) (as : List Tm) : P (Option String) := do
  let some sign := bigs.lookup m | return none
  let [.quant .lam [bd] b] := as | return none
  let .mk [x] "" ty := bd | return none
  let md := (← read).md
  if let some (.quant .set [.mk [y] "" none] p) := ty then if x == y then return ← withReader (·.bind [bd]) do
    let (x, p, b) := (← nameTex x, ← p.tex, ← b.tex)
    return some (if md then "\\textstyle" ++ sign ++ "\\{" ++ b ++ "\\mid " ++ p ++ "\\}" else "\\" ++ m ++ "Set{" ++ x ++ "}{" ++ p ++ "}{" ++ b ++ "}")
  withReader (·.bind [bd]) do
    let (g, b) := (← bd.tex, ← b.at 70)
    return some (if md then "\\textstyle" ++ sign ++ "_{" ++ g ++ "}" ++ b else "\\" ++ m ++ "Fam{" ++ g ++ "}{" ++ b ++ "}")
partial def Tm.at (t : Tm) (p : Nat) : P String := do
  let s ← t.tex
  return if t.prec < p then "(" ++ s ++ ")" else s
partial def Bd.tex (b : Bd) : P String := do
  let ns ← b.namesTex
  if b.kind == "b" then if let some m := b.ty then
    let (m, ty) ← match m with
      | .asc m ty => do pure (← m.tex, "[" ++ (← ty.tex) ++ "]")
      | m => do pure (← m.tex, "")
    return if (← read).md then m else "\\leanbd" ++ ty ++ "{" ++ m ++ "}"
  match b.ty with
  | none => return ns
  | some t => return ns ++ (if b.kind == "m" then "\\leanmem " else "\\in ") ++ (← t.at 21)
partial def Bd.namesTex (b : Bd) : P String := do
  let ns := ",".intercalate (← b.names.mapM nameTex)
  if (← read).md then return ns
  return match b.kind with | "i" => s!"\\impl\{{ns}}" | "s" => s!"\\strict\{{ns}}" | _ => ns
end
/-- `md` prints membership as ordinary ∈ -/
def mdFix (s : String) : String := ((s.replace "\\leanmem " "\\in ").replace "\\leanand " "\\text{ and }").replace "\\leanor " "\\text{ or }"
/-- A formula between plain dollar signs, for Markdown. Many viewers read Markdown before mathematics, so
whatever Markdown would take for its own gets another spelling: `[σ](ρ)` would be a link, `}_{i}` could start
emphasis, `\\{` would lose its backslash, `<n` could start a tag, and `|` divides table cells. -/
partial def mdMath (s : String) : String := "$" ++ (go none (mdFix s).trimAscii.toString.toList).trimAscii.toString ++ "$" where
  word (w : String) (r : List Char) : String := w ++ (if (r.head?.map Char.isWhitespace).getD false then "" else " ") ++ go (some ' ') r
  go (prev : Option Char) : List Char → String
  | [] => ""
  | '\\' :: '{' :: r => word "\\lbrace" r | '\\' :: '}' :: r => word "\\rbrace" r
  | '\\' :: ',' :: r => word "\\thinspace" r
  | '\\' :: '_' :: r => "\\underline{\\hspace{0.5em}}" ++ go (some '}') r
  | '\\' :: c :: r => String.ofList ['\\', c] ++ go (some c) r
  | '[' :: r => word "\\lbrack" r | ']' :: r => word "\\rbrack" r
  | '|' :: r => word "\\vert" r | '*' :: r => word "\\ast" r
  | '<' :: r => word "<" r
  | '_' :: r => if (prev.map Char.isAlphanum).getD false then "_" ++ go (some '_') r else " _ " ++ go (some ' ') r
  | c :: r => c.toString ++ go (some c) r
def math (t : Tm) : P String := do
  let s ← t.tex
  return if (← read).md then mdMath s else "$" ++ s ++ "$"
def mstr (s : String) : P String := do return if (← read).md then mdMath s else "$" ++ s ++ "$"

/-- For the linked document: the longest piece of text of a phrase, marked with the row that it stands for. -/
def linkWords (tpl : String) : String := Id.run do
  let some r := rows.find? fun r => [r.say, r.sg, r.pl, r.inst].contains tpl | return tpl
  let ps := (tpl.splitOn "$").zipIdx
  let core (s : String) : String := Id.run do
    let mut s := s.trimAscii.toString
    for w in ["is ", "be ", "a ", "an ", "has ", "the ", "every ", "of ", "in ", "from ", "there is a "] do if s.startsWith w then s := (s.drop w.length).toString
    return s
  let best := ps.foldl (fun b (s, k) => if k % 2 == 0 && (core s).length > b.length then core s else b) ""
  if best.length < 3 then return tpl
  let mut out : List String := []; let mut done := false
  for (s, k) in ps do
    if k % 2 == 0 && !done && core s == best then
      match s.splitOn best with
      | a :: rest => out := out ++ [a ++ "\\leanword{" ++ r.m ++ "}{" ++ best ++ "}" ++ best.intercalate rest]; done := true
      | [] => out := out ++ [s]
    else out := out ++ [s]
  return "$".intercalate out

/-- fill a phrase: `$#1$` and text around it -/
def phrase (tpl : String) (as : List Tm) : P String := do
  let args ← as.mapM Tm.tex
  let tpl := if (← read).links then linkWords tpl else tpl
  let mut out := ""; let mut cs := tpl.toList
  while !cs.isEmpty do
    match cs with
    | '$' :: r =>
      -- one formula of the phrase, with its arguments filled in
      let f := r.takeWhile (· != '$')
      let mut t := ""; let mut g := f
      while !g.isEmpty do
        match g with
        | '#' :: d :: h => t := t ++ args.getD (d.toNat - 49) "?"; g := h
        | c :: h => t := t.push c; g := h
        | [] => pure ()
      -- `$\m{#1}{#2}$` names a row
      if (← read).md && f.head? == some '\\' then
        let n := String.ofList ((f.drop 1).takeWhile Char.isAlpha)
        if let some r := rowOf n then
          let ds := f.filter Char.isDigit
          t := fill (if n == r.m ++ "Fn" then r.fn else r.tex) "" (ds.map fun d => args.getD (d.toNat - 49) "?").toArray
      out := out ++ (← mstr t); cs := r.drop (f.length + 1)
    | c :: r => out := out.push c; cs := r
    | [] => pure ()
  return out

/-! ### Statements in words -/

/-- no "if", "and", "for all" that a reader could attach to the wrong part -/
def Tm.simple : Tm → Bool
  | .bin "⇒" .. | .bin "↔" .. | .bin "∧" .. | .bin "∨" .. | .quant .. | .letI .. => false | _ => true
partial def Tm.noArrow (t : Tm) : Bool := match t.bounded with
  | .bin "⇒" .. | .bin "↔" .. | .bin "∧" .. | .bin "∨" .. | .letI .. => false
  | .quant .all _ b | .quant .ex _ b => b.noArrow | .quant .. => false | _ => true
def atomS (t : Tm) : P String := do
  if let .voc m "" _ as := t then
    if let some r := rowM m then if r.say != "" && as.length == r.arity && !as.contains .slot then return ← phrase r.say as
  math t
partial def splitImp : Tm → List Tm × Tm | .bin "⇒" a b => let (h, c) := splitImp b; (a :: h, c) | t => ([], t)
partial def splitAnd : Tm → List Tm | .bin "∧" a b => a :: splitAnd b | t => [t]
mutual
partial def stmt (t : Tm) : P String := do
  match t.bounded with
  | .quant .all bs b => withReader (·.bind bs) do
    let gs ← bs.mapM fun g => do mstr (← g.tex)
    let g := if gs.length ≤ 1 then gs.headD "" else ", all ".intercalate gs.dropLast ++ " and all " ++ gs.getLastD ""
    return "for all " ++ g ++ ", " ++ (← stmt b)
  | .quant .ex bs b => withReader (·.bind bs) do return "there is " ++ " and ".intercalate (← bs.mapM fun g => do mstr (← g.tex)) ++ " such that " ++ (← stmt b)
  | .bin "⇒" .. => let (hs, c) := splitImp t; return "if " ++ (← conj hs) ++ ", then " ++ (← stmt c)
  | .bin "↔" a b => return (← if a.simple then atomS a else math a) ++ " if and only if " ++ (← if b.noArrow then stmt b else math b)
  | .bin "∧" .. => conj (splitAnd t)
  | .letI v b => return "with the structure " ++ (← math v) ++ ", " ++ (← stmt b)
  | _ => atomS t
partial def conj (ts : List Tm) : P String := do
  let n := ts.length
  return " and ".intercalate (← ts.zipIdx.mapM fun (t, i) => if t.simple then atomS t else if i + 1 == n && t.noArrow then stmt t else math t)
end

def cap (s : String) : String := match s.toList with | c :: r => String.ofList (c.toUpper :: r) | [] => ""
def hypMark (n : String) : P String := do return if (← read).md then "" else s!" \\leanhyp\{{esc n}}"
def univMark (u : String) : P String := do return if (← read).md then "" else s!"\\univ\{{esc u}}"

/-- one part of a "let" -/
def letPart (b : Bn) : P String := do
  let one := b.bd.names.length == 1
  let ns ← b.bd.namesTex
  let some t := b.bd.ty | return (← mstr ns) ++ " be given"
  if b.bd.kind == "c" then
    let mark ← if b.bd.names.isEmpty then pure "" else hypMark (b.bd.names.headD "")
    let (qs, t) := match t with | .quant _ bs b => (bs, b) | _ => ([], t)
    return ← withReader (·.bind qs) do
    if let .voc m "" _ as := t then if let some r := rowM m then if r.inst != "" && as.length == r.arity then
      let q ← qs.mapM fun g => do mstr (← g.tex)
      let tail := if qs.isEmpty then "" else " for every " ++ " and ".intercalate q
      return (← phrase r.inst as) ++ tail ++ mark
    return (← math (if qs.isEmpty then t else .quant .pi qs t)) ++ " be given by an instance" ++ mark
  let be (s : String) : P String := do return (← mstr ns) ++ " be " ++ s
  if let .sort s := t then if s != "Prop" then return ← be ((if one then "a set" else "sets") ++ (← univMark s))
  if let .bin "→" i r := t then
    if let .sort s := r then
      if s == "Prop" then if let .voc "quasiIds" "" _ [x] := i then return ← be ((if one then "a set" else "sets") ++ " of quasi-identities over " ++ (← math x))
      if s == "Prop" then return ← be ((if one then "a property" else "properties") ++ " of elements of " ++ (← math i))
      -- `S`, but not `Atom : Nat → Type u`, which is a family
      if i == .voc "Nats" "" none [] && b.bd.names.all (·.length ≤ 3) then return ← be ((if one then "a signature" else "signatures") ++ (← univMark s))
      if i.simple then return ← be ((if one then "a family" else "families") ++ " of sets indexed by " ++ (← math i) ++ (← univMark s))
    if let .bin "→" b (.sort "Prop") := r then if i == b then return ← be ((if one then "a relation" else "relations") ++ " on " ++ (← math i))
    let tuple := match i with | .voc "Below" .. => true | _ => false
    unless tuple do return ← mstr (ns ++ "\\colon " ++ (← t.tex))
  if let .voc m us _ as := t then if let some r := rowM m then if as.length == r.arity then
    if r.sg != "" then return ← be ((← phrase (if one then r.sg else r.pl) as) ++ (← if us == "" then pure "" else univMark us))
    if r.mapSg != "" && us == "" then
      return (← mstr (ns ++ "\\colon " ++ (← as[0]!.at 26) ++ "\\to " ++ (← as[1]!.at 25))) ++ " be " ++ (if one then r.mapSg else r.mapPl)
  mstr (ns ++ "\\in " ++ (← t.at 21))

/-- `[LE X] [CompleteOrder X]` is one phrase -/
partial def letParts : List Bn → P (List String)
  | a :: b :: r => do
    if let (.mk [] "c" (some (.voc "relLE" "" _ [x])), .mk [] "c" (some (.voc "complOrd" "" _ [y]))) := (a.bd, b.bd) then
      if x == y && a.role != .hyp && b.role != .hyp then return ((← mstr "\\le") ++ " be a complete lattice order on " ++ (← math x)) :: (← letParts r)
    return (← letPart a) :: (← letParts (b :: r))
  | [a] => return [← letPart a]
  | [] => return []
/-- "Let …. Assume that …." -/
partial def lets : List Bn → P String
  | [] => return ""
  | b :: bs => do
    if b.role == .hyp then
      let n := b.bd.names.headD "_"
      let mark ← if b.bd.kind == "" then hypMark n else if (← read).md then pure "" else pure s!" \\leanhypi\{{b.bd.kind}}\{{esc n}}"
      return "Assume that " ++ (← stmt (b.bd.ty.getD .hole)) ++ mark ++ ". " ++ (← lets bs)
    let run := (b :: bs).takeWhile (·.role != .hyp)
    let ps ← letParts run
    let l := match ps with | [a] => a | [a, b] => s!"{a} and let {b}" | _ => ", let ".intercalate ps.dropLast ++ " and let " ++ ps.getLastD ""
    return "Let " ++ l ++ ". " ++ (← lets ((b :: bs).drop run.length))

/-- the kind of thing: "a model of T on A" -/
def kindPhrase (t : Tm) : P (Option String) := do
  if let .voc m "" _ as := t then if let some r := rowM m then if as.length == r.arity then
    if r.sg != "" then return some (← phrase r.sg as)
  return none
def isMap (t : Tm) : Option (Row × Tm × Tm) := match t with
  | .voc m "" _ [a, b] => (rowM m).bind fun r => if r.mapSg != "" then some (r, a, b) else none | _ => none

/-- The left side of a definition. A notation that shows only its argument would read "Define P as …", so the
name of the constant stays there. -/
def lhsNamed (lhs : Tm) : Option String := match lhs with
  | .voc m "" _ _ => (rowM m).bind fun r => if namedHere.contains m then some (lastPart r.const.toString) else none
  | _ => none
where namedHere : List String := ["asFact", "algSig", "algStr", "ordRed", "asDown", "strOps", "envelopeOf", "asTermEl",
    "eqsAsQuasi", "rawCon", "conTheory", "subQTheory", "extMods", "subQGen", "relVarGen", "radCg", "quasiAgree", "zigzagCon",
    "sameCon", "isoOf", "sameHom", "classHom", "freeAlgebra", "invPush", "condVal", "theoryPart", "varCons", "closGen", "termVar", "termApp", "univTheoryOf", "univClassOf"]
-- each of these names has a row
#guard lhsNamed.namedHere.all fun m => (rowM m).isSome
/-- the left side with the name of the constant -/
def namedTex (lhs : Tm) (n : String) : P String := do
    let t ← lhs.tex
    -- where the notation shows more than its argument, the page has the argument
    let o ← match lhs with
      | .voc m _ _ [a] => if ((rowM m).map (·.bare)).getD true then pure "" else a.tex
      | .voc _ _ _ as => do pure (", ".intercalate (← as.mapM Tm.tex))
      | _ => pure ""
    return if (← read).md then "\\mathrm{" ++ esc n ++ "}(" ++ (if o == "" then t else o) ++ ")" else "\\leannamed" ++ (if o == "" then "" else "[" ++ o ++ "]") ++ "{" ++ esc n ++ "}{" ++ t ++ "}"
/-- what a defined statement means; an implication as a formula, because "if if" is hard to read -/
def meaning (val : Tm) : P String := do
  let s ← stmt val
  if s.startsWith "if " then math val else return s
/-- "Define LHS, a model of T on A," ; the reader needs the set, not the left side -/
def defHead (lhs : Tm) (ty : Option Tm) : P String := do
  if let some n := lhsNamed lhs then
    let l ← namedTex lhs n
    match ty with
    | none => return "Define " ++ (← mstr l)
    | some t => return "Define " ++ (← match ← kindPhrase t with
      | some p => do pure ((← mstr l) ++ ", " ++ p ++ ",")
      | none => do mstr (l ++ "\\in " ++ (← t.at 21)))
  match ty with
  | none => return "Define " ++ (← math lhs)
  | some (.sort "Prop") => return "Define the statement " ++ (← math lhs)
  | some (.sort s) => return "Define the set " ++ (← math lhs) ++ (← univMark s)
  | some t =>
    if let some (r, a, b) := isMap t then
      return "Define " ++ r.mapSg ++ " " ++ (← mstr ((← lhs.at 21) ++ "\\colon " ++ (← a.at 26) ++ "\\to " ++ (← b.at 25)))
    match ← kindPhrase t with
    | some p => return "Define " ++ (← math lhs) ++ ", " ++ p ++ ","
    | none =>
      let fn := match t with | .bin "→" (.voc "Below" ..) _ => false | .bin "→" .. => true | _ => false
      return "Define " ++ (← mstr ((← lhs.at 21) ++ (if fn then "\\colon " else "\\in ") ++ (← t.at 21)))

/-- Text of a comment as LaTeX; `undoc` undoes every step. -/
partial def docTex (s : String) : String := go s.toList where
  go : List Char → String
  | [] => ""
  | '`' :: r =>
    let w := r.takeWhile (· != '`')
    if w.length < r.length then "\\leancode{" ++ esc (String.ofList w) ++ "}" ++ go (r.drop (w.length + 1)) else "\\leantick{}" ++ go r
  | '*' :: r =>
    let w := r.takeWhile Char.isAlpha
    if !w.isEmpty && (r.drop w.length).head? == some '*' then "\\emph{" ++ String.ofList w ++ "}" ++ go (r.drop (w.length + 1)) else "*" ++ go r
  | '#' :: r =>
    let h := r.takeWhile (· == '#'); let t := (r.drop h.length).takeWhile (· != '\n')
    if t.head? == some ' ' && t.length > 1 then "\\leanhead{" ++ toString (h.length + 1) ++ "}{" ++ go (t.drop 1) ++ "}" ++ go (r.drop (h.length + t.length))
    else "\\#" ++ go r
  | c :: r => esc c.toString ++ go r

def optTex (l : List (String × String)) : String :=
  if l.isEmpty then "" else "[" ++ ", ".intercalate (l.map fun (k, v) => s!"{k}=\{{v}}") ++ "]"

def Body.env (i : Item) : String := match i.body with
  | .thm .. => if i.kind == "instance" then "leaninstance" else "leanlemma"
  | .df .. | .eqs .. | .wher .. | .raw .. => if i.kind == "instance" then "leaninstance" else "leandefinition"
  | .struct .. => "leanclass" | .ind .. => "leaninductive" | .setting _ => "leansetting"
  | .cmd _ => "leancommand" | .header _ => "leanheader" | .remark .. => "leanremark" | .code .. => "leannosentence" | .scope .. => ""

def Body.bns : Body → List Bn
  | .thm b .. | .df b .. | .eqs b .. | .wher b .. | .raw b .. | .struct b .. | .ind b .. | .setting b => b | _ => []
/-- the variables of a pattern -/
partial def Tm.patVars : Tm → List String
  | .v n => [n] | .voc _ _ _ as | .tup as | .pair as | .app _ as => as.flatMap Tm.patVars | .bin _ a b => a.patVars ++ b.patVars | _ => []

/-! The structures that an item speaks of. -/
mutual
partial def Tm.all (t : Tm) : List Tm := t :: match t with
  | .voc _ _ _ as | .tup as | .pair as => as.flatMap Tm.all | .app f as => f.all ++ as.flatMap Tm.all
  | .sub a b | .bin _ a b | .asc a b | .letI a b => a.all ++ b.all
  | .not a | .dot a _ | .up a _ | .sect a | .filled a | .auto a => a.all
  | .quant _ bs b => bs.flatMap Bd.all ++ b.all | _ => []
partial def Bd.all (b : Bd) : List Tm := (b.ty.map Tm.all).getD []
end
partial def Tm.binders (t : Tm) : List Bd := t.all.flatMap fun | .quant _ bs _ => bs | _ => []
def Item.terms (i : Item) : List Tm :=
  let o (t : Option Tm) := t.toList
  i.body.bns.flatMap (fun b => o b.bd.ty) ++ match i.body with
  | .thm _ c _ => [c] | .df _ l t _ v => l :: v :: o t | .eqs _ l t es => l :: o t ++ es.flatMap fun (_, a, b) => [a, b]
  | .wher _ l t fs _ => l :: o t ++ fs.map (·.val) | .raw _ l t _ => l :: o t | .struct _ l e _ fs => l :: e ++ fs.map (·.val)
  | .ind _ l t rs => l :: o t ++ rs.flatMap fun r => r.bns.flatMap (fun b => o b.bd.ty) ++ o r.ty ++ o r.shows | _ => []
/-- the variables of an item whose structure the page has to name -/
def Item.named (i : Item) : List String := Id.run do
  let ts := i.terms
  let bds := i.body.bns.map (·.bd) ++ ts.flatMap Tm.binders
  let types := (bds.flatMap fun b => b.names.filterMap fun n => b.ty.map fun t => (n, t)).reverse ++ i.sets
  -- the set that a structure lives on: the last argument of its type
  let setOf (n : String) : Option Tm := match types.lookup n with
    | some (.voc _ _ _ as) | some (.app _ as) => as.getLast? | _ => none
  let all := ts.flatMap Tm.all
  let objs := (all.filterMap fun
    | .voc m _ _ as => do let r ← rowM m; if r.idx == "" || ownRule.contains r.m || bigs.any (·.1 == m) then none else match (← as.head?).bare with | .v n => some n | _ => none
    | _ => none).eraseDups
  -- the sets with an order, meet or join of Lean's own
  let own := all.flatMap fun
    | .bin o a b => if ["≤", "⊓", "⊔"].contains o then [a, b].filterMap fun | .v n => some (types.lookup n) | _ => none else []
    | _ => []
  return objs.filter fun n =>
    let same (m : String) := setOf m == setOf n || setOf m == none || setOf n == none
    objs.any (fun m => m != n && same m) || own.any (fun t => t == none || t == setOf n)

/-- With its maps hidden, would the page say nothing: `W = U` from `W = U`, or `x = x`? -/
def saysNothing (bns : List Bn) (co : Tm) : P Bool := withReader (fun s => { s with md := true, full := false }) do
  let vis (t : Tm) : P String := do return String.ofList ((← t.tex).toList.filter fun c => !c.isWhitespace && c != '{' && c != '}')
  let same (t : Tm) : P Bool := do match t with
    | .bin o a b => if ["=", "↔", "≤"].contains o then return (← vis a) == (← vis b) else return false
    | _ => return false
  let c ← vis co
  let hyp ← bns.anyM fun b => do match b.role, b.bd.ty with | .hyp, some t => return (← vis t) == c | _, _ => return false
  return hyp || (← co.all.anyM same)

/-- the sentence of an item, and its list of fields or rules: (name, doc, text) -/
def Item.words (i : Item) : P (String × List (String × Option String × String)) :=
  withReader (fun s => { s with algs := i.algs, named := i.named }.bind (i.body.bns.map Bn.bd)) do
  let fldEq (f : Fld) : P String := withReader (·.drop f.args) do
    let l := if f.args.isEmpty then Tm.op f.name else .app (.op f.name) (f.args.map .v)
    -- the operations of an algebra with their signs
    if let .wher _ lhs (some (.voc ty _ _ _)) _ _ := i.body then if signedTypes.contains ty then
      let q ← lhs.tex
      let as ← f.args.mapM fun a => (Tm.v a).tex
      let md := (← read).md
      let v ← f.val.tex
      match fieldSigns.lookup f.name, as with
      | some s, [] => return "$" ++ (if md then "{" ++ s ++ "_{" ++ q ++ "}}" else "\\leanfldsign{" ++ f.name ++ "}{" ++ q ++ "}") ++ ":=" ++ v ++ "$"
      | some s, [a, b] => return "$" ++ (if md then a ++ s ++ "_{" ++ q ++ "}" ++ b else "\\leanfld{" ++ f.name ++ "}{" ++ q ++ "}{" ++ a ++ "}{" ++ b ++ "}") ++ ":=" ++ v ++ "$"
      | _, [a, b, c] => if f.name == "R" && ty == "Frames" then
          return "$" ++ (if md then c ++ "\\in " ++ a ++ "\\circ_{" ++ q ++ "}" ++ b else "\\leanfldR{" ++ q ++ "}{" ++ a ++ "}{" ++ b ++ "}{" ++ c ++ "}") ++ ":=" ++ v ++ "$"
      | _, _ => pure ()
    return "$" ++ (← l.tex) ++ ":=" ++ (← f.val.tex) ++ "$"
  let fix (s : String) : P String := do return if (← read).md then mdMath ((s.drop 1).dropEnd 1).toString else s
  match i.body with
  | .thm bns co _ => do
    let full ← saysNothing bns co
    withReader (fun s => { s with full }) do
    let c ← stmt co
    return ((← lets bns) ++ (if bns.isEmpty then cap c else "Then " ++ c) ++ ".", [])
  | .df bns lhs ty isProp val =>
    if isProp then
      if let .voc m "" _ as := lhs then if let some r := rowM m then if r.say != "" && as.length == r.arity && !as.contains .slot then
        return ((← lets bns) ++ "We say that " ++ (← phrase r.say as) ++ " if " ++ (if (← read).md then "" else "\\leanprop{}") ++ (← meaning val) ++ ".", [])
      return ((← lets bns) ++ "We write " ++ (← math lhs) ++ " if " ++ (← meaning val) ++ ".", [])
    -- a definition of a statement in words
    if let (.voc m "" _ as, none) := (lhs, ty) then if let some r := rowM m then if r.say != "" && as.length == r.arity && !as.contains .slot then
      return ((← lets bns) ++ "We say that " ++ (← phrase r.say as) ++ " if " ++ (← meaning val) ++ ".", [])
    -- a definition of a statement that is written with a sign, such as `A ∈ 𝕊(K)`
    if let (.voc m "" _ as, none) := (lhs, ty) then if let some r := rowM m then if r.prec == 50 && as.length == r.arity && !as.contains .slot then
      let l ← match m, as with
        | "isIn", [h, a] => match lhsNamed h with
          | some n => do pure ("\\isIn{" ++ (← namedTex h n) ++ "}{" ++ (← a.tex) ++ "}")
          | none => lhs.tex
        | _, _ => lhs.tex
      let l ← if (← read).md && l.startsWith "\\isIn" then match as with
        | [h, a] => do pure ((← a.tex) ++ "\\in " ++ (← namedTex h ((lhsNamed h).getD "")))
        | _ => pure l else pure l
      return ((← lets bns) ++ "We say that " ++ (← mstr l) ++ " if " ++ (← meaning val) ++ ".", [])
    -- "P/d as P/d, read as a pomonoid"
    if let .voc m "" _ as := val then if ownRule.readAs.contains m then
      let as ← as.mapM Tm.tex
      let v := if (← read).md then fill ((rowM m).map (·.idx) |>.getD "#1") "" as.toArray else "\\" ++ m ++ "At" ++ String.join (as.map fun a => "{" ++ a ++ "}")
      return ((← lets bns) ++ (← defHead lhs ty) ++ " as " ++ (← mstr v) ++ ".", [])
    return ((← lets bns) ++ (← defHead lhs ty) ++ " as " ++ (← math val) ++ ".", [])
  | .eqs bns lhs ty es =>
    return ((← lets bns) ++ (← defHead lhs ty) ++ " by the equations:", ← es.mapM fun (ps, l, r) => withReader (·.drop (ps.flatMap Tm.patVars)) do return ("", none, ← fix ("$" ++ (← l.tex) ++ ":=" ++ (← r.tex) ++ "$")))
  | .wher bns lhs ty fs _ =>
    return ((← lets bns) ++ (← defHead lhs ty) ++ " by setting:", ← fs.mapM fun f => do return ("", f.doc, ← fix (← fldEq f)))
  | .raw bns lhs ty _ => return ((← lets bns) ++ (← defHead lhs ty) ++ " in the Lean code.", [])
  | .struct bns lhs ext isProp fs =>
    let e ← ext.mapM fun t => do match ← kindPhrase t with | some p => pure p | none => math t
    let said ← match isProp, lhs with
      | true, .voc m "" _ as => match rowM m with
        | some r => if r.say != "" && as.length == r.arity && !as.contains .slot then some <$> phrase r.say as else pure none
        | none => pure none
      | _, _ => pure none
    let l ← match said with | some s => pure ("We say that " ++ s) | none => do pure ((if isProp then "We write " else "An element of ") ++ (← math lhs))
    return ((← lets bns) ++ l ++ (if isProp then " if the following holds:" else " consists of " ++ String.join (e.map (· ++ " and "))
        ++ "the following:"),
      ← fs.mapM fun f => do return (f.name, f.doc, ← if f.prop then cap <$> stmt f.val else do match isMap f.val, ← kindPhrase f.val with
        | _, some p => pure (cap p) | _, none => math f.val))
  | .ind bns lhs ty rs =>
    return ((← lets bns) ++ (← defHead lhs ty) ++ " by the rules:", ← rs.mapM fun r => withReader (·.bind (r.bns.map Bn.bd)) do
      let l ← lets r.bns
      let md := (← read).md
      let c ← match r.ty with | some t => stmt t | none => pure ""
      let sh ← match r.shows with
        | some t => do let m ← math t; pure (if md then s!"This gives {m}" else s!"\\leangives\{{m}}")
        | none => pure ""
      return (r.name, r.doc, match r.ty with
        | some _ => l ++ (if r.bns.isEmpty then cap c else "Then " ++ c)
        | none => l ++ sh))
  | .setting bns => return ((← lets bns), [])
  | _ => return ("", [])

def leanproof (s : String) : String := if s == "" then "" else "\\begin{leanproof}\n" ++ s ++ "\n\\end{leanproof}\n"
def Item.tex (i : Item) (links := false) : String :=
  let env := Body.env i
  let opts := (if i.name == "" then [] else [("name", i.name)]) ++ (if i.kind == "" then [] else [("kind", i.kind)]) ++
    (if i.priv then [("private", "yes")] else []) ++ (if i.attr == "" then [] else [("attr", i.attr)]) ++ (if i.deriv == "" then [] else [("deriving", i.deriv)])
  let doc (d : Option String) := match d with | some d => "\\leandoc{" ++ docTex d ++ "}\n" | none => ""
  let wrap (o b : String) := "\\begin{" ++ env ++ "}" ++ o ++ "\n" ++ b ++ "\n\\end{" ++ env ++ "}\n"
  match i.body with
  | .cmd t | .header t => wrap "" t
  | .scope w n => "\\lean" ++ w ++ "{" ++ esc n ++ "}\n"
  | .remark st t => wrap s!"[style=\{{st}}]" (docTex t)
  | .code why t => wrap (optTex opts) (doc i.doc ++ "\\leanwhy{" ++ esc why ++ "}") ++ "\\begin{leansource}\n" ++ t ++ "\n\\end{leansource}\n"
  | b =>
    let (s, fs) := (i.words).run { links }
    let item (f : String × Option String × String) := (if f.1 == "" then "\\leanline " else "\\leanfield{" ++ esc f.1 ++ "} ") ++ f.2.2 ++ ".\n" ++ doc f.2.1
    let l := if fs.isEmpty then "" else "\n\\begin{leanfields}\n" ++ String.join (fs.map item) ++ "\\end{leanfields}"
    let pr := match b with | .thm _ _ p => p | .wher _ _ _ _ r => r | .raw _ _ _ c => c | _ => ""
    wrap (optTex opts) (doc i.doc ++ s.trimAscii.toString ++ l ++ (if i.sketch == "" then "" else "\n\\leansketch{" ++ i.sketch ++ "}")) ++ leanproof pr

/-! The part of a symbol that a linked document makes clickable: `\mathbb{S}` in `\mathbb{S}(#1)`. -/
def relSigns : List String := ["models", "in", "le", "approx", "vdash", "subseteq", "sim", "equiv", "leftrightarrow", "triangleleft", "ne"]
def binSigns : List String := ["cap", "cup", "vee", "wedge", "times", "otimes", "setminus", "backslash", "circ", "cdot"]
def bigSigns : List String := ["bigcap", "bigcup", "bigvee", "bigwedge", "prod", "sum"]
def layout : List String := ["textstyle", "displaystyle", "left", "right", "mathrel", "mathbin", "mathop", "mid", "colon", "ldots", "dots", "bar", "hat", "overline",
  "mapsto", "to", "quad", "big", "leanslot", "boldsymbol", "langle", "rangle", "lfloor", "rfloor", "leancdot", "limits", "nolimits", "leansign", "leandot", "widehat", "tilde",
  "leanop", "color", "footnotesize", "raisebox"]
/-- before, kind, core, after -/
partial def coreOf (t : String) : Option (String × String × String × String) := go [] t.toList where
  mk (seen core rest : List Char) (k : String) := some (String.ofList seen, k, String.ofList core, String.ofList rest)
  group : List Char → Nat → List Char → Option (List Char × List Char)
    | '{' :: r, d, a => group r (d+1) (a ++ ['{'])
    | '}' :: r, 1, a => some (a ++ ['}'], r)
    | '}' :: r, d, a => group r (d-1) (a ++ ['}'])
    | c :: r, d, a => group r d (a ++ [c])
    | [], _, _ => none
  go (seen : List Char) : List Char → Option (String × String × String × String)
    | [] => none
    | '\\' :: r =>
      let w := r.takeWhile Char.isAlpha; let rest := r.drop w.length; let n := String.ofList w
      if w.isEmpty then go (seen ++ '\\' :: r.take 1) (r.drop 1)
      else if ["mathbb", "mathrm", "mathbf", "mathcal", "mathsf", "text", "mathfrak"].contains n then
        match group rest 0 [] with
        | some (g, rest') => if g.contains '#' then go (seen ++ '\\' :: w ++ ['{']) (rest.drop 1) else mk seen ('\\' :: w ++ g) rest' "ord"
        | none => none
      else if layout.contains n then go (seen ++ '\\' :: w) rest
      else mk seen ('\\' :: w) rest (if relSigns.contains n then "rel" else if binSigns.contains n then "bin" else if bigSigns.contains n then "op" else "ord")
    | '#' :: d :: r => go (seen ++ ['#', d]) r
    | c :: r => if c.isAlpha && (r.head? == some '_' || r.head? == some '^') then mk seen [c] r "ord" else go (seen ++ [c]) r

/-- the macros, as a LaTeX style file -/
def wordsSty : String :=
  "% Made from Voc.lean. Change the table there, not this file.\n\\ProvidesPackage{words}\n\\providecommand{\\leansym}[3]{#3}\n" ++ String.join (rows.map fun r =>
    let n := r.arity
    let shift (k : Nat) (s : String) := String.ofList <| Id.run do
      let mut out : List Char := []; let mut cs := s.toList
      while !cs.isEmpty do
        match cs with
        | '#' :: d :: t => out := out ++ ['#', Char.ofNat (d.toNat + k)]; cs := t
        | c :: t => out := out ++ [c]; cs := t
        | [] => pure ()
      return out
    let new (m t : String) :=
      let t := match coreOf t with | some (a, k, c, z) => a ++ "\\leansym{" ++ r.m ++ "}{" ++ k ++ "}{" ++ c ++ "}" ++ z | none => match t.splitOn "/" with
        | a :: z@(_ :: _) => a ++ "\\leansym{" ++ r.m ++ "}{ord}{/}" ++ "/".intercalate z
        | _ => t
      if r.extra != "" then s!"\\newcommand\{\\{m}}[{n+1}][\\cdot]\{{shift 1 t}}\n"
      else if n == 0 then s!"\\newcommand\{\\{m}}[1]\{{t}}\n" else s!"\\newcommand\{\\{m}}[{n}]\{{t}}\n"
    new r.m r.tex ++ (if r.idx == "" then "" else new (r.m ++ "At") r.idx) ++ (if r.fn == "" then "" else new (r.m ++ "Fn") r.fn)) ++
  "\\newcommand{\\inFilterSet}[3]{\\{#2\\mid #3\\}\\in #1}\n\\newcommand{\\factLe}[2]{#1\\le #2}\n" ++
  String.join (bigs.map fun (m, sign) =>
    s!"\\newcommand\{\\{m}Fam}[2]\{\\textstyle{sign}_\{#1}#2}\n\\newcommand\{\\{m}Set}[3]\{\\textstyle{sign}\\\{#3\\mid #2\\}}\n")
end TwoWay
