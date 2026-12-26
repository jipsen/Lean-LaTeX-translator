import Form
/-! # LaTeX → middle form -/
open Lean

namespace TwoWay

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
  | '%' :: cs => lexText (cs.dropWhile (· != '\n'))
  | '\\' :: cs => do
    let w := String.ofList (cs.takeWhile Char.isAlpha)
    unless ["leanhyp","leandoc","leanfield","leanref","leanname","leangenerated","emph","leanwhy"].contains w do
      throw s!"the command \\{w} has no meaning here"
    let (a, r) ← group '{' '}' (cs.drop w.length)
    if w == "leangenerated" then lexText r else return .c w a :: (← lexText r)
  | c :: cs => do
    if c.isWhitespace then lexText cs
    else if c == ',' || c == '.' then return .p c :: (← lexText cs)
    else
      let w := (c :: cs).takeWhile fun x => !x.isWhitespace && x != ',' && x != '.' && x != '$' && x != '\\'
      return .w (String.ofList w) :: (← lexText ((c :: cs).drop w.length))

/-! ## Formulas -/

inductive MT | sym (tex : String) | id (s : String) | op (f : String) | sub (s : String) | sup (s : String) | grp (s : String)
  deriving BEq, Repr, Inhabited
def subDigits (ds : String) : String := String.ofList (ds.toList.map fun c => Char.ofNat (c.toNat - 48 + '₀'.toNat))
partial def lexMath : List Char → Except String (List MT)
  | [] => .ok []
  | '\\' :: c :: cs => do
    if !c.isAlpha then
      if ",;! ".contains c then return ← lexMath cs
      return .sym ("\\" ++ c.toString) :: (← lexMath cs)
    let w := String.ofList ((c :: cs).takeWhile Char.isAlpha)
    let r := (c :: cs).drop w.length
    if let some (g, _) := greek.find? (·.2 == "\\" ++ w) then return ← ident g r
    match w with
    | "operatorname" =>
      let (a, r) ← group '{' '}' r
      -- a name of several letters may carry digits as a subscript
      match ← digits r with | some (d, r) => return .op (a ++ subDigits d) :: (← lexMath r) | none => return .op a :: (← lexMath r)
    | "mathbin" | "mathbb" | "mathrm" => let (a, r) ← group '{' '}' r; return .sym (s!"\\{w}\{{a}}") :: (← lexMath r)
    | "leanite" =>
      let (a, r) ← group '{' '}' r; let (b, r) ← group '{' '}' r; let (c, r) ← group '{' '}' r
      return .sym "\\leanite" :: .grp a :: .grp b :: .grp c :: (← lexMath r)
    | "left" | "right" => lexMath r
    | _ => return .sym ("\\" ++ w) :: (← lexMath r)
  | '_' :: cs => do let (a, r) ← script cs; return .sub a :: (← lexMath r)
  | '^' :: cs => do let (a, r) ← script cs; return .sup a :: (← lexMath r)
  | c :: cs =>
    if c.isWhitespace then lexMath cs
    else if c.isAlpha then ident c.toString cs
    else return .sym c.toString :: (← lexMath cs)
where
  script (cs : List Char) : Except String (String × List Char) :=
    match cs with
    | '{' :: r => closeGroup '{' '}' r
    | '\\' :: r => let w := r.takeWhile Char.isAlpha; .ok ("\\" ++ String.ofList w, r.drop w.length)
    | x :: r => .ok (x.toString, r)
    | [] => throw "an index is missing"
  digits (cs : List Char) : Except String (Option (String × List Char)) := do
    match cs with
    | '_' :: r => let (a, r) ← script r; return if !a.isEmpty && a.all Char.isDigit then some (a, r) else none
    | _ => return none
  ident (n : String) (cs : List Char) : Except String (List MT) := do
    let w := cs.takeWhile (· == '\'')
    let r := cs.drop w.length
    let n := n ++ String.ofList w
    match ← digits r with
    | some (d, r) => return .id (n ++ subDigits d) :: (← lexMath r)
    | none => return .id n :: (← lexMath r)

def indexOf (s : String) : Except String (String × String) := do
  match ← lexMath s.toList with
  | [.id i, .sym "\\in", .id l] => return (i, l)
  | _ => throw s!"cannot read the index {s}"

mutual
partial def pForm (s : String) : Except String Fm := do
  let (m, r) ← pTop (← lexMath s.toList)
  unless r.isEmpty do throw s!"cannot read the formula ${s}$"
  return m
partial def pTop : List MT → Except String (Fm × List MT)
  | .id x :: .sym "\\mapsto" :: r => do let (b, r) ← pTop r; return (.lam x b, r)
  | r => pExp 0 r
partial def pArgs (r : List MT) (acc : List Fm) : Except String (List Fm × List MT) := do
  let (a, r) ← pTop r
  match r with
  | .sym "," :: r => pArgs r (acc ++ [a])
  | .sym ")" :: r => return (acc ++ [a], r)
  | _ => throw "a bracket is not closed"
/-- `f(x)(y)` -/
partial def pPost (m : Fm) : List MT → Except String (Fm × List MT)
  | .sym "(" :: r => do let (as, r) ← pArgs r []; pPost (.app m as) r
  | r => return (m, r)
partial def pPrim : List MT → Except String (Fm × List MT)
  | .id n :: r => pPost (.v n) r
  | .op f :: .sym "(" :: r => do let (as, r) ← pArgs r []; pPost (.ap f as) r
  | .op f :: r => return (.v f, r)
  | .sym "\\pi" :: .sub k :: .sym "(" :: r => do
    let (as, r) ← pArgs r []
    match k, as with
    | "1", [_] => return (.ap "fst" as, r) | "2", [_] => return (.ap "snd" as, r)
    | _, _ => throw s!"\\pi_{k} is not a projection of a pair"
  | .sym "\\leanite" :: .grp p :: .grp a :: .grp b :: r => return (.ite (← pForm p) (← pForm a) (← pForm b), r)
  | .sym "(" :: r => do
    let (as, r) ← pArgs r []
    match as, r with
    | [a], .sub i :: r => let (i, l) ← indexOf i; pPost (.fam i l a) r
    | [a], .sym "(" :: _ => pPost a r
    | [a], r => return (a, r)
    | [a, b], r => return (.pair a b, r)
    | _, _ => throw "a list of more than two parts"
  | .sym s :: r => do
    if let some (_, n, _) := constants.find? (·.1 == s) then return (.con n, r)
    if (symbols.any fun x => x.tex == s || x.also.contains s) && (r.isEmpty || r.head? == some (.sym ")")) then
      return (.opn ((symbols.find? fun x => x.tex == s || x.also.contains s).get!.lean), r)
    throw s!"{s} is not in the symbol table here"
  | _ => throw "a formula is incomplete"
partial def pExp (min : Nat) (ts : List MT) : Except String (Fm × List MT) := do
  let (l, r) ← pPrim ts
  loop l r
where loop (l : Fm) (ts : List MT) : Except String (Fm × List MT) := do
  match ts with
  | .sym t :: r =>
    if [")", ",", "\\}", "\\mid"].contains t then return (l, ts)
    let some s := symbols.find? (fun s => s.tex == t || s.also.contains t || (s.neg != "" && s.neg == t)) | throw s!"{t} is not in the symbol table"
    if s.prec < min then return (l, ts)
    let (sub, r) := match r with | .sub a :: r => (some a, r) | _ => (none, r)
    -- operations associate to the left, "and"/"or" to the right, relations do not chain
    let (x, r) ← pExp (if s.cls == .conn then s.prec else s.prec + 1) r
    let m := if s.call then Fm.ap s.lean [l, x] else if s.neg != "" && s.neg == t then Fm.nrel s.lean sub l x else .bin s.lean sub l x
    if s.cls == .rel then
      if let .sym t' :: _ := r then
        if symbols.any fun s' => s'.cls == .rel && (s'.tex == t' || s'.neg == t' || s'.also.contains t') then throw "two relations in a row"
    loop m r
  | [] => return (l, [])
  | _ => throw "an operator is missing in a formula"
end

/-! ## Sets -/

mutual
partial def pSet (ts : List MT) : Except String (Tp × List MT) := do
  let (a, r) ← pSet1 ts
  match r with
  | .sym "\\times" :: r => let (b, r) ← pSet1 r; return (.prod a b, r)
  | _ => return (a, r)
partial def pSet1 (ts : List MT) : Except String (Tp × List MT) := do
  let (a, r) ← pSet0 ts
  match r with
  | .sup d :: r =>
    let n := (d.splitOn "\\partial").length - 1
    unless n > 0 && (d.splitOn "\\partial").all (·.trimAscii.isEmpty) do throw s!"cannot read the exponent {d} of a set"
    return ((List.replicate n ()).foldl (fun t _ => .dual t) a, r)
  | _ => return (a, r)
partial def pSet0 : List MT → Except String (Tp × List MT)
  | .id l :: .sub i :: r => do
    let [.id i] ← lexMath i.toList | throw s!"cannot read the index {i}"
    return (.mem l i, r)
  | .id l :: r => return (.car l, r)
  | .sym "(" :: r => do
    let (t, r) ← pSet r
    match r with | .sym ")" :: r => return (t, r) | _ => throw "a bracket is not closed"
  | .sym "\\prod" :: .sub i :: r => do
    let (i, idx) ← indexOf i
    let (.mem l j, r) ← pSet0 r | throw "expected a member of a family after the product sign"
    unless i == j do throw s!"the product runs over {i}, but its member has the index {j}"
    return (.pi i idx l, r)
  | .op "ULift" :: .sub u :: .sym "(" :: r => do
    let (t, r) ← pSet r
    match r with | .sym ")" :: r => return (.ulift u t, r) | _ => throw "a bracket is not closed"
  | .sym "\\{" :: .id x :: .sym "\\in" :: r => do
    let (t, r) ← pSet r
    let .sym "\\mid" :: r := r | throw "expected \\mid in a set"
    let (p, r) ← pExp 0 r
    match r with | .sym "\\}" :: r => return (.sub x t p, r) | _ => throw "\\{ is not closed"
  | .sym "\\{" :: r => do
    let (t, r) ← pSet r
    match r with | .sym "\\mid" :: .id p :: .sym "\\}" :: r => return (.subP t p, r) | _ => throw "cannot read the set in \\{ \\}"
  | .sym s :: r => match sets.find? (·.1 == s) with
    | some (_, n, _) => return (.const n, r) | none => throw s!"{s} is not a set of the table"
  | _ => throw "cannot read a set"
end
def tyOf (s : String) : Except String Tp := do
  let (t, r) ← pSet (← lexMath s.toList)
  unless r.isEmpty do throw s!"cannot read the set ${s}$"
  return t

/-! ## Sentences -/

/-- What is known while a statement is read. -/
structure PS where
  toks : List Tok
  /-- letters for subsets -/
  subsets : List String := []
  partsOf : List (String × Tp) := []
abbrev P := StateT PS (Except String)
def toks : P (List Tok) := return (← get).toks
def setT (t : List Tok) : P Unit := modify fun s => { s with toks := t }
def fail {α} (want : String) : P α := do
  let ctx := " ".intercalate (((← toks).take 6).map Tok.show)
  throw s!"expected {want}, found: {if ctx.isEmpty then "the end" else ctx}"
def tryT (ts : List Tok) : P Bool := do
  if ts.isPrefixOf (← toks) then setT ((← toks).drop ts.length); return true else return false
def ws (s : String) : List Tok := match lexText s.toList with | .ok t => t | .error _ => [.w s]
def need (s : String) : P Unit := do unless ← tryT (ws s) do fail s!"\"{s}\""
def math (want : String) : P String := do
  match ← toks with | .m s :: r => setT r; return s | _ => fail want
def form (want : String) : P Fm := do let s ← math want; match pForm s with | .ok m => return m | .error e => throw e
/-- One of the phrases of a table; the longest wins. -/
def phrase {α} (t : List (α × String)) (suffix : String := "") : P (Option α) := do
  let ts ← toks
  let hit := (t.filter fun (_, n) => (ws (n ++ suffix)).isPrefixOf ts).foldl
    (fun b x => match b with | some y => if (ws x.2).length > (ws y.2).length then some x else b | none => some x) none
  if let some (_, n) := hit then discard <| tryT (ws (n ++ suffix))
  return hit.map (·.1)
def noun (suffix : String := "") : P Name := do
  match ← phrase nouns suffix with | some c => return c | none => fail "a noun of the table"
/-- "lattice", "set", "set with a join operation and a meet operation" -/
partial def classes (plural : Bool := false) : P (List Name) := do
  if let some c ← phrase nouns (if plural then "s" else "") then return [c]
  unless ← tryT [.w (if plural then "sets" else "set")] do fail "a noun of the table"
  unless ← tryT [.w "with"] do return []
  let some c ← phrase equipment | fail "an operation or a relation"
  let rec more (acc : List Name) : P (List Name) := do
    let save ← get
    if ← tryT [.p ','] then
      if let some c ← phrase equipment then return ← more (acc ++ [c])
      set save
    if ← tryT [.w "and"] then
      if let some c ← phrase equipment then return ← more (acc ++ [c])
      set save
    return acc
  more [c]
def csv (s : String) : List String :=
  (s.splitOn ",").filterMap fun x => let x := x.trimAscii.toString; if x.isEmpty then none else some x
/-- "x,y" as variables -/
def varsOf (s : String) : Except String (List String) := (csv s).mapM fun x => do
  match ← lexMath x.toList with | [.id n] | [.op n] => return n | _ => throw s!"cannot read the variable {x}"
def qu : P Qu := do
  let s ← math "variables"
  match splitTop s "\\in" with
  | some (a, b) =>
    let vs ← varsOf a
    if let some x := (← get).subsets.find? (fun n => varTex n == b.trimAscii.toString) then return { vs, dom := .ss x }
    return { vs, dom := .ty (← tyOf b) }
  | none => throw s!"cannot read ${s}$: expected variables, \\in and a set"
where splitTop (s sep : String) : Option (String × String) :=
  match s.splitOn sep with | a :: b :: r => some (a, sep.intercalate (b :: r)) | _ => none

partial def fms (acc : List Fm) : P (List Fm) := do
  let a ← form "a hypothesis"
  if ← tryT [.w "and"] then fms (acc ++ [a]) else return acc ++ [a]
def atom : P At := do
  if ← tryT (ws "there is") then
    let q ← qu; need "with"; return .ex q (← form "a formula")
  if ← tryT (ws "for all") then
    let q ← qu; need ","
    let hs ← if ← tryT [.w "if"] then do let h ← fms []; need ", then"; pure h else pure []
    return .all q hs (← form "a formula") ""
  let m ← form "a formula"
  if ← tryT [.w "is"] then
    let tab := fnAdjectives.map fun (c, a, on) => ((c, on), if on then a ++ " on" else a)
    let some (c, on) ← phrase tab | fail "an adjective of the table"
    if !on then return .adj m c none
    match pForm (← math "a subset") with
    | .ok (.v s) => return .adj m c (some s)
    | _ => throw "expected a letter for a subset"
  return .f m
partial def side : P Side := do
  let a ← atom
  let rec more (w : String) (acc : List At) : P (List At) := do
    if ← tryT [.w w] then more w (acc ++ [← atom]) else return acc
  if ← tryT [.w "or"] then return { isOr := true, parts := ← more "or" [a, ← atom] }
  if ← tryT [.w "and"] then return { parts := ← more "and" [a, ← atom] }
  return { parts := [a] }
/-- `list`: inside a list of hypotheses, where "and" separates them and each side is one part. -/
def axiomP (list : Bool := false) : P Ax := do
  let q ← if ← tryT (ws "for all") then do let q ← qu; need ","; pure (some q) else pure none
  let hyps ← if ← tryT [.w "if"] then do let h ← fms []; need ", then"; pure h else pure []
  let sd : P Side := if list then return { parts := [← atom] } else side
  let a ← sd
  let sides ← if ← tryT (ws "if and only if") then pure [a, ← sd] else pure [a]
  return { q, hyps, sides }

partial def concl : P Co := do
  if ← tryT (ws "the operation") then
    let o ← math "an operation"
    let some s := symbols.find? (fun s => s.tex == o || s.also.contains o) | throw s!"{o} is not in the symbol table"
    need "on"; let l ← math "a carrier"; need "is"
    let some c ← phrase adjectives | fail "an adjective of the table"
    return .opIs s.lean l c
  match ← toks with
  | .m t :: .w "is" :: .w "a" :: r =>
    setT r
    let [c] ← classes | fail "one noun of the table"
    let rec defs (acc : List (Fm × Fm)) : P (List (Fm × Fm)) := do
      let s ← math "a definition"
      let parts := if (s.splitOn ":\\Leftrightarrow").length == 2 then s.splitOn ":\\Leftrightarrow" else s.splitOn ":="
      let [a, b] := parts | throw s!"cannot read the definition ${s}$"
      let d := (← pForm a, ← pForm b)
      if ← tryT [.w "and"] then defs (acc ++ [d]) else return acc ++ [d]
    let ds ← if ← tryT (ws ", where") then defs [] else pure []
    return .isA (← tyOf t) c ds
  | .m t :: .w "as" :: r =>
    setT r; let c ← noun "s"
    let [a, b] := t.splitOn "=" | throw s!"cannot read ${t}$"
    return .structEq (← tyOf a) (← tyOf b) c
  | _ => return .prop (← axiomP)

/-- "$(L_i)_{i\in I}$" -/
def famOf (s : String) : Except String (Option (String × String)) := do
  match ← lexMath s.toList with
  | [.sym "(", .id l, .sub i, .sym ")", .sub j] =>
    let (k, idx) ← indexOf j
    unless varTex k == i do throw s!"the family runs over {k}, but its member has the index {i}"
    return some (l, idx)
  | _ => return none

partial def lets (s : St) : P St := do
  let f ← math "a formula after Let"
  let mut s := s
  let add (ns : List String) (t : Tp) : St := { s with bns := s.bns ++ ns.map fun n => { name := n, k := .el t } }
  let carrier (l : String) (idx : Option String) (cs : List Name) : P St := do
    if s.bns.any (·.name == l) then throw s!"{l} is declared twice"
    let i := s.cars.length
    let b : Bn := { name := l, k := .car ((leanLetters.lookup l).getD l) (defaultUniv i) idx }
    let bs : List Bn := cs.map fun c => { name := s!"{l}.{c}", k := .cls l c none }
    return { s with bns := s.bns ++ b :: bs }
  let cond (c : Name) (l rel : String) : Bn := { name := (if l == "" then rel else l) ++ s!".{c}", k := .cond c l rel }
  let condTab := conditions.map fun (c, r, a) => ((c, r), a)
  if let [a, b] := f.splitOn "\\colon" then
    let ns ← varsOf a
    let [x, y] := b.splitOn "\\to" | throw s!"cannot read the map ${f}$"
    let (x, y) := (← tyOf x, ← tyOf y)
    if ← tryT [.w "be"] then
      let one := ns.length == 1
      if ← tryT (ws (if one then "a bijection" else "bijections")) then s := add ns (.equiv x y)
      else
        if one then need "a"
        match ← phrase homs (if one then "" else "s") with
        | some c => s := add ns (.hom c x y) | none => fail "a kind of map"
    else s := add ns (.fn x y)
  else if let [a, b] := f.splitOn "\\subseteq" then
    let ns ← varsOf a
    s := add ns (.set (← tyOf b))
    modify fun st => { st with subsets := st.subsets ++ ns }
  else if ← tryT [.w "on"] then
    let some r := symbols.find? (fun s => s.tex == f || s.also.contains f) | throw s!"{f} is not in the symbol table"
    let l ← math "a carrier"; need "be"
    let ts ← toks
    let some (c, rel) ← phrase (condTab.filter (·.1.2 == r.lean)) | fail s!"a condition on {r.lean}"
    let _ := ts
    s := { s with bns := s.bns ++ [cond c l rel] }
  else if ← tryT [.w "be"] then
    if let some (l, idx) ← famOf f then
      need "a family of"; return ← next (← carrier l (some idx) (← classes true))
    let one := !(f.contains ',')
    if ← tryT (ws (if one then "a decidable statement" else "decidable statements")) then
      s := { s with bns := s.bns ++ (← varsOf f).map fun n => { name := n, impl := false, k := .dec } }
    else if ← tryT (ws (if one then "a property of elements of" else "properties of elements of")) then
      s := add (← varsOf f) (.pred 1 (← tyOf (← math "a set")))
    else if ← tryT (ws (if one then "a relation on" else "relations on")) then
      s := add (← varsOf f) (.pred 2 (← tyOf (← math "a set")))
    else if ← tryT (ws (if one then "a binary operation on" else "binary operations on")) then
      s := add (← varsOf f) (.binop (← tyOf (← math "a set")))
    else if let some (c, _) ← phrase (condTab.filter (·.1.2 == "")) then
      let [n] ← varsOf f | throw "a condition on one relation at a time"
      s := { s with bns := s.bns ++ [cond c "" n] }
    else
      let save ← get
      if one then discard <| tryT [.w "a"]
      if let some c ← phrase parts (if one then " of" else "s of") then
        let ns ← varsOf f; let t ← tyOf (← math "a set")
        s := add ns (.part c t)
        modify fun st => { st with subsets := st.subsets ++ ns, partsOf := st.partsOf ++ ns.map (·, t) }
      else
        set save
        if ← tryT [.w "a"] then
          let [l] ← varsOf f | throw s!"one set at a time, not {f}"
          s ← carrier l none (← classes)
        else
          let c ← noun " structures"
          need "on"; let l ← math "a carrier"
          s := add (← varsOf f) (.str c l)
  else
    let some (a, b) := (match f.splitOn "\\in" with | a :: r => if r.isEmpty then none else some (a, "\\in".intercalate r) | _ => none)
      | throw s!"cannot read the declaration ${f}$"
    let b := b.trimAscii.toString
    if let some x := (← get).subsets.find? (fun n => varTex n == b) then
      throw s!"${f}$ has two readings: an element of the whole set with the hypothesis ${a.trimAscii}\\in {b}$, or an element of {b} taken as a set of its own. For the first write \"let ${a.trimAscii}\\in L$\", with the whole set in place of L, and \"If ${a.trimAscii}\\in {b}$\"; for the second write \"let ${a.trimAscii}\\in \\\{x\\in L\\mid x\\in {b}\\}$\" ({x} is a subset)"
    s := add (← varsOf a) (← tyOf b)
  next s
where next (s : St) : P St := do
  if ← tryT [.w "and", .w "let"] then lets s
  else if ← tryT [.p ',', .w "let"] then lets s
  else if ← tryT [.p '.', .w "Let"] then lets s
  else need "."; return s

def statement : P St := do
  let mut s : St := { co := default }
  if ← tryT [.w "Let"] then s ← lets s
  if ← tryT [.w "If"] then
    let rec hs (n : Nat) (b : List Bn) (an : List Ax) : P (List Bn × List Ax) := do
      let a ← axiomP true
      let (b, an) ← match ← toks with
        | .c "leanhyp" h :: r =>
          setT r; unless an.isEmpty do throw "a hypothesis with a name follows one without a name"
          pure (b ++ [({ name := h, impl := false, k := .hy a } : Bn)], an)
        | _ => pure (b, an ++ [a])
      match n with
      | 0 => throw "too many hypotheses"
      | n+1 => if ← tryT [.w "and"] then hs n b an else return (b, an)
    let (b, an) ← hs 100 [] []
    s := { s with bns := s.bns ++ b, anon := an }
    need ", then"
  else if !s.bns.isEmpty then need "Then"
  else discard <| tryT [.w "Then"]
  s := { s with co := ← concl }
  need "."
  return s
def finish : P Unit := do unless (← toks).isEmpty do fail "the end of the item"

/-- Every letter in a formula must have been declared. -/
def St.check (s : St) : Except String Unit := do
  let names := s.bns.filterMap fun b => if b.rank ≤ 2 then none else some b.name
  let ls := s.cars.map (·.1)
  let strs := s.bns.filterMap fun b => match b.k with | .el (.str ..) => some b.name | _ => none
  let known (f : String) : Bool := names.contains f || ["fst", "snd"].contains f || functions.any (·.1 == f) || opFields.any (·.1 == f)
  let ckF (m : Fm) : Except String Unit := do
    for x in m.subs do unless strs.contains x do throw s!"{x} is not declared as a structure"
    for x in m.fns do unless known x do throw s!"{x} is not a function of the table"
    for x in m.idxs do unless ls.contains x do throw s!"{x} is not declared as a set"
  let ckL (l : List String) : Except String Unit := do
    for x in l do unless ls.contains x || names.contains x do throw s!"{x} is not declared as a set"
  let ck (a : Ax) : Except String Unit := do
    for x in a.vars do unless names.contains x do throw s!"{x} is not declared"
    ckL a.lets
    for m in a.fms do ckF m
  for h in s.hyps do ck h
  for b in s.bns do match b.k with
    | .el t => ckL t.lets; for x in t.vars do unless names.contains x do throw s!"{x} is not declared"
    | .cond _ l rel => if l == "" then unless names.contains rel do throw s!"{rel} is not declared" else ckL [l]
    | .car _ _ (some i) => ckL [i]
    | _ => pure ()
  match s.co with
  | .prop a => ck a
  | .isA t _ ds =>
    ckL t.lets
    for x in t.vars do unless names.contains x do throw s!"{x} is not declared"
    for (l, r) in ds do
      for x in r.vars do unless l.vars.contains x || names.contains x do throw s!"{x} is not declared"
      ckF r
  | .opIs _ l _ => ckL [l]
  | .structEq a b _ => ckL (a.lets ++ b.lets)

partial def optionList (s : List Char) : Except String (List (String × String)) := do
  let s := s.dropWhile fun c => c.isWhitespace || c == ','
  if s.isEmpty then return []
  let k := s.takeWhile (· != '=')
  let (v, r) ← group '{' '}' (s.drop (k.length + 1))
  return (String.ofList k, v) :: (← optionList r)
def pairs (s : String) : List (String × String) :=
  (csv s).filterMap fun x => match x.splitOn "=" with | [a, b] => some (a, b) | _ => none
def At.setBk (b : BK) : At → At | .all q h m _ => .all q h m b | a => a

/-- Apply the options to a statement read with the defaults. -/
def St.withOptions (s : St) (o : List (String × String)) : Except String St := do
  let g k := (o.lookup k).getD ""
  let expl := csv (g "explicit"); let impl := csv (g "implicit"); let bound := pairs (g "bound")
  for (_, v) in bound do unless v == "strict" || v == "implicit" do throw s!"bound= knows strict and implicit, not {v}"
  let hyps := s.hyps
  let insts := pairs (g "instance")
  let ord := csv (g "order")
  let bns := (defaultOrder s.bns).map fun b => match b.k with
    | .car a u i =>
      let a := ((pairs (g "carrier")).lookup b.name).getD a
      let u := if g "universe" == "*" then "*" else ((pairs (g "universe")).lookup b.name).getD u
      { b with impl := !expl.contains b.name, k := .car a u i }
    | .cls l c _ => { b with k := .cls l c (insts.lookup l) }
    | .el _ => { b with impl := impl.contains b.name || (defaultImpl hyps s.co b.name && !expl.contains b.name) }
    | .hy a => { b with k := .hy { a with bk := (bound.lookup b.name).getD "" } }
    | _ => b
  let co := match s.co, bound.lookup "then" with
    | .prop a, some k => if a.q.isSome then Co.prop { a with bk := k } else
        .prop { a with sides := a.sides.map fun sd => { sd with parts := sd.parts.map (At.setBk k) } }
    | c, _ => c
  let bns ← if ord.isEmpty then pure bns else
    if ord.length != bns.length then throw "order= must name every part of the statement that Lean binds"
    else ord.mapM fun n => match bns.find? (·.name == n) with | some b => .ok b | none => .error s!"{n} in order= is not declared"
  return { s with bns, co }

partial def undoc (s : String) : Except String String := go s.toList where
  go : List Char → Except String String
  | [] => .ok ""
  | '$' :: r => do
    let w := r.takeWhile (· != '$')
    if w.length == r.length then throw "a formula is not closed in a remark"
    return "$" ++ String.ofList w ++ "$" ++ (← go (r.drop (w.length + 1)))
  | '\\' :: c :: r => do
    if !c.isAlpha then return c.toString ++ (← go r)
    let w := String.ofList ((c :: r).takeWhile Char.isAlpha)
    let (a, r) ← group '{' '}' ((c :: r).drop w.length)
    let x ← match w with
      | "leancode" => return "`" ++ (← go a.toList) ++ "`" ++ (← go r)
      | "leanhead" =>
        let (t, r) ← group '{' '}' r
        return String.ofList (List.replicate (a.toNat?.getD 1) '#') ++ " " ++ (← go t.toList) ++ (← go r)
      | "emph" => pure ("*" ++ a ++ "*") | "leantick" => pure "`" | "leanitem" => pure "* "
      | "textbackslash" => pure "\\" | "textasciicircum" => pure "^" | "textasciitilde" => pure "~"
      | _ => throw s!"the command \\{w} has no meaning in a remark or docstring"
    return x ++ (← go r)
  | c :: r => return c.toString ++ (← go r)

def takeDoc : P (Option String) := do
  match ← toks with | .c "leandoc" d :: r => setT r; return some (← undoc d) | _ => return none
def splitAt1 (s sep : String) : Option (String × String) :=
  match s.splitOn sep with | a :: b :: r => some (a, sep.intercalate (b :: r)) | _ => none
def run {α} (p : P α) (ts : List Tok) : Except String α := do return (← p.run { toks := ts }).1
def trimLines (s : String) : String :=
  String.ofList (s.toList.dropWhile (· == '\n') |>.reverse.dropWhile (· == '\n') |>.reverse)
def optionNames : List String := ["name", "kind", "priority", "protected", "attr", "fields", "carrier", "universe",
  "instance", "implicit", "explicit", "bound", "order", "style"]

/-- the Lean part that follows an item -/
def following (env rest : String) : Except String (String × String) := do
  let some (pre, r) := splitAt1 rest ("\\begin{" ++ env ++ "}\n") | throw s!"no {env}"
  unless pre.trimAscii.isEmpty do throw s!"{env} must follow the item at once"
  let some x := splitAt1 r ("\n\\end{" ++ env ++ "}") | throw s!"{env} is not closed"
  return x

/-- Read the next item of the file. -/
def readItem (env : String) (src : String) : Except String (Item × String) := do
  let some (body, rest) := splitAt1 src ("\\end{" ++ env ++ "}") | throw s!"no \\end\{{env}}"
  if env == "leancommand" then return ({ kind := "command", body := .raw (trimLines body) }, rest)
  if env == "leanheader" then return ({ kind := "header", body := .header (trimLines body) }, rest)
  let (opts, text) ← if (body.toList.dropWhile Char.isWhitespace).head? == some '[' then group '[' ']' body.toList else pure ("", body.toList)
  let o ← optionList opts.toList
  for (k, _) in o do unless optionNames.contains k do throw s!"unknown option {k}"
  let g k := (o.lookup k).getD ""
  if env == "leanremark" then
    let st := if g "style" == "" then "block" else g "style"
    unless ["block", "line", "module"].contains st do throw s!"unknown style {st}"
    return ({ kind := "remark", body := .remark st (← undoc (trimLines (String.ofList text))) }, rest)
  let base : Item := { kind := "", name := g "name", attr := g "attr", prot := g "protected" == "yes", abbr := g "kind" == "abbrev", prio := g "priority", body := .raw "" }
  if env == "leannosentence" then
    let why ← run (do match ← toks with | .c "leanwhy" w :: r => setT r; finish; return (← undoc w) | _ => fail "\\leanwhy") (← lexText text)
    let (src, rest) ← following "leansource" rest
    return ({ base with kind := "code", body := .code why src }, rest)
  if env == "leanclass" then
    let (head, fs) ← match splitAt1 (String.ofList text) "\\begin{leanfields}" with
      | some (h, fs) => match splitAt1 fs "\\end{leanfields}" with
        | some (fs, _) => pure (h, some fs) | none => throw "the list of fields is not closed"
      | none => pure (String.ofList text, none)
    let (doc, ps, l) ← run (do
      let doc ← takeDoc
      need "A"
      let .c "emph" n :: r ← toks | fail "the new noun"
      setT r; unless nouns.lookup (g "name").toName == some n do throw s!"{n} is not the noun of {g "name"}"
      need "is a"; let p ← noun; let l ← math "a letter"
      let ps ← if ← tryT (ws "that is also a") then do
          let q ← noun
          let rec more (acc : List Name) (n : Nat) : P (List Name) := do
            match n with | 0 => return acc | n+1 => if ← tryT (ws "and a") then more (acc ++ [← noun]) n else return acc
          pure (← more [p, q] 10)
        else pure [p]
      if fs.isNone then need "."
      else
        discard <| tryT [.p ',']
        need "with"
      finish; return (doc, ps, l)) (← lexText head.toList)
    let prot := csv (g "fields")
    let rec fields (n : Nat) (acc : List Field) : P (List Field) := do
      match n, ← toks with
      | n+1, .c "leanfield" f :: r =>
        setT r
        let ax ← if ← tryT (ws "a binary operation") then do
            let m ← math "the operation"; unless m == opTex f do throw s!"${m}$ is not the operation {f}"
            unless ← tryT [.w "on", .m l] do fail s!"on ${l}$"
            pure none
          else pure (some (← axiomP))
        need "."
        let doc ← takeDoc
        fields n (acc ++ [{ name := f, doc, prot := prot.contains f, ax }])
      | _, _ => finish; return acc
    let fl ← run (fields 200 []) (← lexText (fs.getD "").toList)
    let ops := (fl.filter (·.ax.isNone)).map (·.name)
    for f in fl do if let some a := f.ax then
      for x in a.vars do throw s!"{x} is not declared in the axiom {f.name}"
      for x in a.lets do unless x == l do throw s!"{x} is not declared as a carrier in the axiom {f.name}"
      for x in a.fms.flatMap Fm.fns do unless ops.contains x do throw s!"the operation {x} in the axiom {f.name} is not declared"
    let lean := ((pairs (g "carrier")).lookup l).getD ((leanLetters.lookup l).getD l)
    let univ := ((pairs (g "universe")).lookup l).getD "u"
    return ({ base with kind := "class", doc, body := .cls ps l lean univ fl }, rest)
  let ts ← lexText text
  if env == "leanalias" then
    let ref : P String := do
      match ← toks with | .c "leanref" a :: r => setT r; return a | _ => fail "\\leanref"
    let nm : P String := do
      match ← toks with | .c "leanname" a :: r => setT r; return a | _ => fail "\\leanname"
    let p : P (String × String × String) := do
      let mut x := ("", "", "")
      if ← tryT (ws "The converse direction of") then
        let a ← ref; need "is"; x := (a, "", ← nm)
      else if ← tryT (ws "The forward direction of") then
        let a ← ref; need "is"; x := (a, ← nm, "")
      else
        need "The two directions of"
        let a ← ref; need "are"; let b ← nm; need "and, conversely,"; x := (a, b, ← nm)
      need "."; finish; return x
    let (a, b, c) ← run p ts
    return ({ base with kind := "alias", name := if b == "" then c else b, body := .alias2 a b c }, rest)
  let (doc, st) ← run (do let d ← takeDoc; let s ← statement; finish; return (d, s)) ts
  let st ← st.withOptions o
  st.check
  let (proof, rest) ← following "leanproof" rest
  let kind := match env with | "leandefinition" => "def" | "leaninstance" => "instance" | _ => "theorem"
  return ({ base with kind, doc, body := .st st proof }, rest)

partial def readFile (s : String) : Except String (List Item) := go s where
  envs := ["leanlemma", "leandefinition", "leaninstance", "leanclass", "leanalias", "leancommand", "leanheader", "leanremark", "leannosentence"]
  go (s : String) : Except String (List Item) := do
    let cs := s.toList.dropWhile Char.isWhitespace
    let s := String.ofList cs
    if s.isEmpty || s.startsWith "\\end{document}" then return []
    if let some (_, r) := (if s.startsWith "\\begin{leanstamps}" then splitAt1 s "\\end{leanstamps}" else none) then return ← go r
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
    throw s!"cannot read: {((String.ofList (cs.take 80)).splitOn "\n").head!}\n   Text of your own goes between \\begin\{leanremark} and \\end\{leanremark}."

end TwoWay
