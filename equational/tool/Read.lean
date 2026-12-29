import Mid
/-! # LaTeX → middle form -/
open Lean
namespace TwoWay

abbrev R := StateT (List Char) (Except String)
def rest : R String := do return String.ofList ((← get).take 60)
def failR (m : String) : R α := do throw s!"{m} at: {← rest}"
def orR (l : List (R α)) (m : String) : R α := do
  let s ← get
  for a in l do
    match a.run s with | .ok (x, s') => set s'; return x | .error _ => pure ()
  failR m
def optR (a : R α) : R (Option α) := do
  let s ← get
  match a.run s with | .ok (x, s') => set s'; return some x | .error _ => return none
def ws : R Unit := modify (·.dropWhile Char.isWhitespace)
/-- a literal text; any space matches any run of spaces -/
partial def lit (t : String) : R Unit := do
  let rec go : List Char → List Char → Option (List Char)
    | [], s => some s
    | ' ' :: t, s => if (s.head?.map Char.isWhitespace).getD false then go t (s.dropWhile Char.isWhitespace) else none
    | c :: t, d :: s => if c == d then go t s else none
    | _, [] => none
  match go t.toList (← get) with | some s => set s | none => failR s!"expected \"{t}\""
def tryLit (t : String) : R Bool := do return (← optR (lit t)).isSome
def peek (t : String) : R Bool := do let s ← get; let b ← tryLit t; set s; return b

/-- the text of a braced argument, without the braces -/
partial def braced : R String := do
  lit "{"
  let rec go (d : Nat) (acc : List Char) : List Char → Option (List Char × List Char)
    | '\\' :: c :: r => go d (c :: '\\' :: acc) r
    | '{' :: r => go (d+1) ('{' :: acc) r
    | '}' :: r => if d == 0 then some (acc.reverse, r) else go (d-1) ('}' :: acc) r
    | c :: r => go d (c :: acc) r | [] => none
  let some (a, r) := go 0 [] (← get) | failR "a brace is not closed"
  set r; return String.ofList a
partial def unesc (s : String) : String := String.ofList (go s.toList) where
  go (l : List Char) : List Char :=
    let sub (t : String) (c : Char) := if t.toList.isPrefixOf l then some (c :: go (l.drop t.length)) else none
    match sub "\\textbackslash{}" '\\' <|> sub "\\textasciicircum{}" '^' <|> sub "\\textasciitilde{}" '~' with
    | some r => r
    | none => match l with | '\\' :: c :: r => c :: go r | c :: r => c :: go r | [] => []
def verb : R String := unesc <$> braced
def command? : R (Option String) := do
  match ← get with
  | '\\' :: r => let n := r.takeWhile Char.isAlpha; if n.isEmpty then return none else return some (String.ofList n)
  | _ => return none

def num : R String := do
  let d := (← get).takeWhile Char.isDigit
  if d.isEmpty then failR "a number"
  modify (·.drop d.length); return String.ofList d
/-- a variable -/
def var : R String := do
  -- `\alg{A}{a}`: the reader of the page sees a bold A, Lean the name a
  if (← command?) == some "alg" then
    lit "\\alg"
    let _ ← braced
    return ← verb
  let base ← (do
    match ← get with
    | '\\' :: '_' :: r => set r; return "_"
    | c :: r => if c.isAlpha then set r; return c.toString
    | _ => pure ()
    match ← command? with
    | some "mathit" => lit "\\mathit"; verb
    | some n => match greek.find? (·.2 == "\\" ++ n) with
      | some (g, _) => modify (·.drop (n.length + 1)); return g | none => failR "a variable"
    | none => failR "a variable" : R String)
  let ps := (← get).takeWhile (· == '\'')
  modify (·.drop ps.length)
  let sub ← optR (do lit "_{"; let d ← num; lit "}"; return String.ofList (d.toList.map fun c => Char.ofNat (c.toNat - 48 + '₀'.toNat)))
  -- in `h₁'` the prime may stand on either side; the format writes it before the index
  return base ++ (sub.getD "") ++ String.ofList ps

def sepBy (p : R α) (s : String) : R (List α) := do
  let mut out := [← p]
  repeat
    match ← optR (do ws; lit s; ws; p) with
    | some x => out := out ++ [x]
    | none => break
  return out
def names : R (List String × String) := do
  let bare : R (List String) := do
    let mut out := [← var]
    repeat
      match ← optR (do lit ","; var) with | some x => out := out ++ [x] | none => break
    return out
  orR [do lit "\\impl{"; let n ← bare; lit "}"; return (n, "i"), do lit "\\strict{"; let n ← bare; lit "}"; return (n, "s"), do return (← bare, "")] "names"

/-- an infix symbol, longest first -/
def infixes : List (String × Op) :=
  ((ops.flatMap fun o => (o.tex :: o.also).map (·, o)).toArray.qsort fun a b => a.1.length > b.1.length).toList
def infixR (p : Nat) : R Op := do
  ws
  let s ← get
  for (t, o) in infixes do
    if t.toList.isPrefixOf s then
      let r := s.drop t.length
      -- `\in` is not the start of `\infty`
      if t.startsWith "\\" && !t.endsWith "}" && (r.head?.map Char.isAlpha).getD false then continue
      if o.prec < p then failR "a weaker symbol"
      set r; return o
  failR "a symbol"

mutual
partial def expr (p : Nat := 0) : R Tm := do
  ws
  let mut l ← prefixE
  repeat
    match ← optR (do let o ← infixR p; return (o, ← expr (if o.right then o.prec else o.prec + 1))) with
    | some (o, r) => l := .bin o.lean l r
    | none => break
  return l
partial def group : R Bd := do
  ws
  if ← peek "\\leanbd" then
    lit "\\leanbd"
    let ty ← optR (do lit "["; let t ← expr; ws; lit "]"; return t)
    lit "{"; let m ← expr; ws; lit "}"
    let .voc _ _ _ as := m | failR "a set in \\leanbd"
    let some (.v x) := as.getLast? | failR "a variable in \\leanbd"
    return .mk [x] "b" (some (match ty with | some ty => .asc m ty | none => m))
  let (n, k) ← names
  ws
  if ← tryLit "\\leanmem" then return .mk n "m" (some (← expr 21))
  if (← peek "\\in ") || (← peek "\\in\\") then lit "\\in"; return .mk n k (some (← expr 21))
  return .mk n k none
partial def groups : R (List Bd) := do
  let mut out := [← group]
  repeat
    match ← optR (do ws; lit ","; ws; group) with | some x => out := out ++ [x] | none => break
  return out
partial def prefixE : R Tm := do
  match ← command? with
  | some "forall" => lit "\\forall"; let g ← groups; ws; lit "\\colon"; return allOf g (← expr)
  | some "exists" => lit "\\exists"; let g ← groups; ws; lit "\\colon"; return .quant .ex g (← expr)
  | some "lnot" => lit "\\lnot"; return .not (← expr 95)
  | some "neg" => lit "\\neg"; return .not (← expr 95)
  | some "text" => lit "\\text{with }"; let v ← expr; lit "\\text{: }"; return .letI v (← expr)
  | some "textstyle" => lit "\\textstyle\\prod_{"; let g ← groups; lit "}"; return .quant .pi g (← expr 60)
  | some "prod" => lit "\\prod_{"; let g ← groups; lit "}"; return .quant .pi g (← expr 60)
  | _ => pure ()
  let lam : R Tm := do
    let g ← orR [do lit "("; let g ← groups; ws; lit ")"; ws; lit "\\mapsto"; return g, do let g ← group; ws; lit "\\mapsto"; return [g]] "a map"
    return .quant .lam g (← expr)
  if let some t ← optR lam then return t
  postfixE (← atom)
partial def postfixE (t : Tm) : R Tm := do
  match ← optR (do lit "("; let as ← sepBy (expr) ","; ws; lit ")"; return as) with
  | some as => return ← postfixE (.app t as)
  | none => pure ()
  match ← optR (do lit "_{"; let i ← expr; ws; lit "}"; return i) with
  | some i => return ← postfixE (.sub t i)
  | none => pure ()
  match ← optR (do lit "^{"; let i ← expr; ws; lit "}"; return i) with
  | some i => postfixE (.bin "→" (.voc "Below" "" none [i]) t)
  | none => return t
partial def atom : R Tm := do
  ws
  match ← get with
  | '(' :: _ =>
    lit "("; let as ← sepBy expr ","; ws; lit ")"
    return match as with | [a] => a | _ => .pair as
  | '\\' :: '{' :: _ =>
    lit "\\{"; let g ← groups; ws; lit "\\mid"; let b ← expr; ws; lit "\\}"; return .quant .set g b
  | c :: _ => if c.isDigit then return .num (← num)
  | [] => failR "the formula ends"
  match ← command? with
  | some "leanblank" =>
    if ← tryLit "\\leanblank{}" then return .hole
    lit "\\leanblank{"; let t ← expr; lit "}"; return .filled t
  | some "leandot" => lit "\\leandot{"; let t ← expr; ws; lit "}"; return .dot t (← verb)
  | some "leansign" => lit "\\leansign"; let f ← braced; lit "{"; let t ← expr; ws; lit "}"; return .dot t f
  -- the left side of a definition: the name, or the sign of a field with the algebra as index
  | some "leannamed" => lit "\\leannamed"; let _ ← optR (do lit "["; let t ← sepBy expr ","; ws; lit "]"; return t); let _ ← braced; lit "{"; let t ← expr; ws; lit "}"; return t
  | some "leanfldsign" => lit "\\leanfldsign"; let f ← braced; lit "{"; let _ ← expr; ws; lit "}"; return .op f
  | some "leanfld" => lit "\\leanfld"; let f ← braced; lit "{"; let _ ← expr; ws; lit "}{"; let a ← expr; ws; lit "}{"; let b ← expr; ws; lit "}"; return .app (.op f) [a, b]
  | some "leanfldR" => lit "\\leanfldR{"; let _ ← expr; ws; lit "}{"; let a ← expr; ws; lit "}{"; let b ← expr; ws; lit "}{"; let c ← expr; ws; lit "}"; return .app (.op "R") [a, b, c]
  | some "inFilterSet" => lit "\\inFilterSet{"; let u ← expr; ws; lit "}{"; let g ← group; ws; lit "}{"; let p ← expr; ws; lit "}"; return .voc "inFilter" "" none [u, .quant .lam [g] p]
  | some "factLe" =>
    lit "\\factLe{"; let x ← expr; ws; lit "}{"; let y ← expr; ws; lit "}"
    return .voc "factRel" "" none [.voc "pomRelLe" "" none [], .voc "consT" "" none [x, .voc "consT" "" none [y, .voc "nilT" "" none []]]]
  | some "leanval" => lit "\\leanval{"; let t ← expr; ws; lit "}"; return .dot t "val"
  | some "leanauto" => lit "\\leanauto{"; let t ← expr; ws; lit "}"; return .auto t
  | some "leanup" => lit "\\leanup{"; let t ← expr; ws; lit "}"; return .up t (← verb)
  | some "leancdot" => lit "\\leancdot{}"; return .cdot
  | some "leansect" => lit "\\leansect{"; let t ← expr; ws; lit "}"; return .sect t
  | some "leanslot" => lit "\\leanslot{}"; return .slot
  | some "leanop" => lit "\\leanop"; return .op (← verb)
  | some "leansort" => lit "\\leansort"; return .sort (← verb)
  | some "leanprf" => lit "\\leanprf"; return .prf (← verb)
  | some "leanterm" => lit "\\leanterm"; return .code (← verb)
  | some "leanas" => lit "\\leanas{"; let e ← expr; lit "}{"; let t ← expr; lit "}"; return .asc e t
  | some "langle" =>
    lit "\\langle"; ws
    if ← tryLit "\\rangle" then return .tup []
    let as ← sepBy expr ","; ws; lit "\\rangle"; return .tup as
  | some n =>
    for (m, _) in bigs do
      if n == m ++ "Fam" then
        lit ("\\" ++ n ++ "{"); let g ← group; ws; lit "}{"; let b ← expr; ws; lit "}"
        return .voc m "" none [.quant .lam [g] b]
      if n == m ++ "Set" then
        lit ("\\" ++ n ++ "{"); let x ← var; ws; lit "}{"; let p ← expr; ws; lit "}{"; let b ← expr; ws; lit "}"
        return .voc m "" none [.quant .lam [.mk [x] "" (some (.quant .set [.mk [x] "" none] p))] b]
    if let some r := rowOf n then
      modify (·.drop (n.length + 1))
      let ex ← if r.extra == "" then pure none else optR (do
        lit "["; let e ← orR [some <$> (do let e ← expr; lit "]"; return e), do lit "\\cdot]"; return none] "an optional argument"; return e)
      let mut as : List Tm := []
      if r.arity == 0 then let _ ← optR (lit "{}")
      -- the form of December 26 for a map without its argument, `\Incl{}`
      if r.arity == 1 && r.fn != "" then if ← tryLit "{}" then return .voc r.m "" none [.slot]
      for _ in List.range r.arity do lit "{"; let a ← expr; ws; lit "}"; as := as ++ [a]
      let us ← optR (do lit "\\univ"; verb)
      return .voc r.m (us.getD "") (ex.getD none) as
    return .v (← var)
  | none => return .v (← var)
end
def mathR : R Tm := do lit "$"; let e ← expr; ws; lit "$"; return e

/-- match a phrase of the table; every formula in it is one argument -/
partial def phraseR (tpl : String) (n : Nat) : R (List Tm) := do
  let mut args : Array (Option Tm) := Array.replicate n none
  let mut cs := tpl.toList
  while !cs.isEmpty do
    match cs with
    | '$' :: '#' :: d :: '$' :: r => let e ← mathR; args := args.set! (d.toNat - 49) (some e); cs := r
    -- `$\m{#1}{#2}$` is a term with this row
    | '$' :: '\\' :: r =>
      let f := r.takeWhile (· != '$')
      -- a sign without arguments
      if !f.any Char.isDigit then
        lit ("$\\" ++ String.ofList f ++ "$"); cs := r.drop (f.length + 1); continue
      let .voc m _ _ as ← mathR | failR "a notation in the phrase"
      unless some m == (rowOf (String.ofList (f.takeWhile Char.isAlpha))).map (·.m) do failR "another notation in the phrase"
      for (d, a) in (f.filter Char.isDigit).zip as do args := args.set! (d.toNat - 49) (some a)
      cs := r.drop (f.length + 1)
    | c :: r => lit c.toString; cs := r
    | [] => pure ()
  args.toList.mapM fun | some a => pure a | none => failR "an argument is missing in the phrase"
def rowPhrase (f : Row → String) (follow : R Unit := pure ()) : R Tm := do
  -- a longer phrase first: "is closed under … in a" before "is closed under …"
  let rs := ((rows.filter (f · != "")).toArray.qsort fun a b => (f a).length > (f b).length).toList
  orR (rs.map fun r => do
    let as ← phraseR (f r) r.arity
    let us ← optR (do lit "\\univ"; verb)
    follow
    return Tm.voc r.m (us.getD "") none as) "a phrase"
def atomR : R Tm := orR [rowPhrase (·.say), mathR] "a statement"
/-- a sentence may start with a capital letter -/
def uncap : R Unit := modify fun | c :: r => (if c.isUpper then c.toLower else c) :: r | [] => []

mutual
partial def stmtR : R Tm := do
  if ← tryLit "for all " then
    let g : R Bd := do lit "$"; let g ← group; ws; lit "$"; return g
    let mut gs := [← g]
    repeat
      match ← optR (do orR [lit ", all ", lit " and all "] "and"; g) with | some x => gs := gs ++ [x] | none => break
    lit ", "
    return allOf gs (← stmtR)
  if ← peek "there is $" then
    lit "there is "
    let g : R Bd := do lit "$"; let g ← group; ws; lit "$"; return g
    let mut gs := [← g]
    repeat
      match ← optR (do lit " and "; g) with | some x => gs := gs ++ [x] | none => break
    lit " such that "
    return .quant .ex gs (← stmtR)
  if ← tryLit "if " then
    let hs ← conjR
    lit ", then "
    return hs.foldr (fun h c => .bin "⇒" h c) (← stmtR)
  if ← tryLit "with the structure " then
    let v ← mathR; lit ", "; return .letI v (← stmtR)
  let a ← atomR
  if ← tryLit " if and only if " then return .bin "↔" a (← stmtR)
  if ← tryLit " and " then return .bin "∧" a (← stmtR)
  return a
/-- hypotheses joined by "and" -/
partial def conjR : R (List Tm) := do
  let one : R Tm := do if (← peek "for all ") || (← peek "there is $") then stmtR else atomR
  let mut out := [← one]
  while ← tryLit " and " do out := out ++ [← one]
  return out
end

def sepR : R Unit := do
  if (← peek ", let ") || (← peek " and let ") || (← peek ".") || (← peek " for every ") || (← peek " \\leanhyp{") then return ()
  failR "the end of a \"let\""
def letPartR : R Bn := do
  let inst : R Bn := do
    let t ← rowPhrase (·.inst) sepR
    let qs ← if ← tryLit " for every " then do
        let g : R Bd := do lit "$"; let g ← group; ws; lit "$"; return g
        let mut gs := [← g]
        repeat
          match ← optR (do lit " and "; g) with | some x => gs := gs ++ [x] | none => break
        pure gs
      else pure []
    let n ← optR (do lit " \\leanhyp"; verb)
    return { bd := .mk n.toList "c" (some (if qs.isEmpty then t else .quant .pi qs t)) }
  let inst2 : R Bn := do
    let t ← mathR; lit " be given by an instance"
    let n ← optR (do lit " \\leanhyp"; verb)
    return { bd := .mk n.toList "c" (some t) }
  let ty : R Bn := do
    lit "$"
    let (ns, k) ← names
    let mk (t : Option Tm) : Bn := { bd := .mk ns k t }
    let us : R String := do return (← optR (do lit "\\univ"; verb)).getD "Type _"
    ws
    if ← tryLit "\\colon" then
      let t ← expr; ws; lit "$"
      if let some r ← optR (orR ((rows.filter (·.mapSg != "")).map fun r => do
          orR [lit (" be " ++ r.mapSg), lit (" be " ++ r.mapPl)] "a map"; sepR; return r) "a map") then
        let .bin "→" a b := t | failR "a map needs an arrow"
        return mk (some (.voc r.m "" none [a, b]))
      return mk (some t)
    if ← tryLit "\\in" then let t ← expr 21; ws; lit "$"; return mk (some t)
    lit "$ be "
    let any (l : List String) : R Unit := orR (l.map lit) "a kind of thing"
    orR [
      do lit "given"; sepR; return mk none,
      do any ["a set", "sets"]; let u ← us; sepR; return mk (some (.sort u)),
      do any ["a signature", "signatures"]; let u ← us; sepR; return mk (some (.bin "→" (.voc "Nats" "" none []) (.sort u))),
      do any ["a family of sets indexed by ", "families of sets indexed by "]; let i ← mathR; let u ← us; sepR; return mk (some (.bin "→" i (.sort u))),
      do any ["a set of quasi-identities over ", "sets of quasi-identities over "]; let i ← mathR; sepR; return mk (some (.bin "→" (.voc "quasiIds" "" none [i]) (.sort "Prop"))),
      do any ["a property of elements of ", "properties of elements of "]; let i ← mathR; sepR; return mk (some (.bin "→" i (.sort "Prop"))),
      do any ["a relation on ", "relations on "]; let i ← mathR; sepR; return mk (some (.bin "→" i (.bin "→" i (.sort "Prop")))),
      do let t ← rowPhrase (·.sg) sepR; return mk (some t),
      do let t ← rowPhrase (·.pl) sepR; return mk (some t)] "a kind of thing"
  orR [inst, ty, inst2] "a \"let\""

def letPartsR : R (List Bn) := orR [
  do
    lit "$\\le$ be a complete lattice order on "; let x ← mathR; sepR
    return [{ bd := .mk [] "c" (some (.voc "relLE" "" none [x])) }, { bd := .mk [] "c" (some (.voc "complOrd" "" none [x])) }],
  do return [← letPartR]] "a \"let\""
partial def letsR : R (List Bn) := do
  ws
  if ← tryLit "Let " then
    let mut out ← letPartsR
    while (← tryLit ", let ") || (← tryLit " and let ") do out := out ++ (← letPartsR)
    lit "."
    return out ++ (← letsR)
  if ← tryLit "Assume that " then
    let t ← stmtR
    let (k, n) ← orR [do lit " \\leanhyp"; return ("", ← verb), do lit " \\leanhypi"; let k ← braced; return (k, ← verb), pure ("", "_")] "a name"
    lit "."
    return { bd := .mk [n] k (some t), role := .hyp } :: (← letsR)
  return []

/-- the left side and the set of a definition -/
def defHeadR : R (Tm × Option Tm) := do
  let us : R String := do return (← optR (do lit "\\univ"; verb)).getD "Type _"
  if ← tryLit "Define the set " then
    let l ← mathR; return (l, some (.sort (← us)))
  if ← tryLit "Define the statement " then return (← mathR, some (.sort "Prop"))
  lit "Define "
  if let some r ← optR (orR ((rows.filter (·.mapSg != "")).map fun r => do lit r.mapSg; lit " $"; return r) "a map") then
    let l ← expr 21; ws; lit "\\colon"
    let t ← expr
    let .bin "→" a b := t | failR "a map needs an arrow"
    ws; lit "$"
    return (l, some (.voc r.m "" none [a, b]))
  lit "$"
  let l ← expr 51; ws
  if (← tryLit "\\in") || (← tryLit "\\colon") then let t ← expr 21; ws; lit "$"; return (l, some t)
  -- a left side such as `p ≈ q` binds weaker than `∈`
  lit "$"
  match ← optR (do lit ", "; let t ← rowPhrase (·.sg); lit ","; return t) with
  | some t => return (l, some t) | none => return (l, none)

/-! ## Documents -/

partial def undoc (s : String) : String := go s.toList where
  go (l : List Char) : String := match l with
  | [] => ""
  | '\\' :: r =>
    let n := String.ofList (r.takeWhile Char.isAlpha)
    let cut (k : Nat) : String × List Char := match (braced.run (l.drop k)) with | .ok (a, s) => (a, s) | .error _ => ("", l.drop k)
    match n with
    | "" => match r with | c :: r => c.toString ++ go r | [] => ""
    | "leancode" => let (a, s) := cut 9; "`" ++ unesc a ++ "`" ++ go s
    | "emph" => let (a, s) := cut 5; "*" ++ undoc a ++ "*" ++ go s
    | "leantick" => let (_, s) := cut 9; "`" ++ go s
    | "leanhead" =>
      let (k, s) := cut 9
      match braced.run s with
      | .ok (t, s) => String.ofList (List.replicate ((k.toNat?).getD 1) '#') ++ " " ++ undoc t ++ go s | .error _ => go s
    | "textbackslash" => "\\" ++ go (l.drop 16) | "textasciicircum" => "^" ++ go (l.drop 18) | "textasciitilde" => "~" ++ go (l.drop 17)
    | n => "\\" ++ n ++ go (l.drop (n.length + 1))
  | c :: r => c.toString ++ go r

def options : R (List (String × String)) := do
  if !(← tryLit "[") then return []
  let l ← sepBy (do
    let k := (← get).takeWhile Char.isAlpha
    modify (·.drop k.length); lit "="; return (String.ofList k, ← braced)) ","
  lit "]"; return l
/-- text up to `\end{env}` -/
def untilEnd (env : String) : R String := do
  let s := String.ofList (← get)
  let e := "\\end{" ++ env ++ "}"
  match s.splitOn e with
  | a :: b :: r => set (e.intercalate (b :: r)).toList; return a
  | _ => failR s!"no {e}"
def docR : R (Option String) := do ws; optR (do lit "\\leandoc"; undoc <$> braced)
/-- the fields of a list: name, text parser, comment -/
partial def fieldsR (p : R α) : R (List (String × α × Option String)) := do
  ws; lit "\\begin{leanfields}"; ws
  let mut out : List (String × α × Option String) := []
  while !(← peek "\\end{leanfields}") do
    let n ← orR [do lit "\\leanline"; return "", do lit "\\leanfield"; verb] "a field"
    ws; let x ← p; lit "."; let d ← docR; ws
    out := out ++ [(n, x, d)]
  lit "\\end{leanfields}"
  return out
def eqR : R (Tm × Tm) := do lit "$"; let l ← expr; ws; lit ":="; let r ← expr; ws; lit "$"; return (l, r)
partial def slotsOf : Tm → Tm → List Tm
  | .slot, p => [p]
  | .voc _ _ _ as, .voc _ _ _ bs => (as.zip bs).flatMap fun (a, b) => slotsOf a b
  | .app f as, .app g bs => slotsOf f g ++ (as.zip bs).flatMap fun (a, b) => slotsOf a b
  | _, _ => []

/-- the words of a declaration -/
def bodyR (kind : String) : R (Body × Option (List Unit)) := do
  let bs ← letsR
  ws
  let done (b : Body) := (return (b, none) : R (Body × Option (List Unit)))
  if ← peek "Define " then
    let (l, t) ← defHeadR
    if ← tryLit " as " then let v ← mathR; lit "."; return ← done (.df bs l t false v)
    if ← tryLit " in the Lean code." then return ← done (.raw bs l t "")
    if ← tryLit " by the equations:" then
      let es ← fieldsR eqR
      return ← done (.eqs bs l t (es.map fun (_, (a, b), _) => (slotsOf l a, a, b)))
    if ← tryLit " by setting:" then
      let fs ← fieldsR eqR
      let fs ← fs.mapM fun (_, (a, b), d) => match a with
        | .op n => pure ({ name := n, val := b, doc := d } : Fld)
        | .app (.op n) as => do return { name := n, args := ← as.mapM (fun | .v x => pure x | .hole => pure "_" | _ => failR "a variable on the left"), val := b, doc := d }
        | _ => failR "the left side of a field"
      return ← done (.wher bs l t fs "")
    lit " by the rules:"
    let rs ← fieldsR do
      let bs ← letsR
      ws
      if ← tryLit "\\leangives{" then let t ← mathR; lit "}"; return (bs, none, some t)
      if !(← tryLit "Then ") then uncap
      return (bs, some (← stmtR), none)
    return ← done (.ind bs l t (rs.map fun (n, (b, t, s), d) => { name := n, bns := b, ty := t, shows := s, doc := d }))
  if ← tryLit "We write " then
    let l ← mathR
    lit " if "
    if ← tryLit "the following holds:" then
      let fs ← fieldsR (do uncap; stmtR)
      return ← done (.struct bs l [] true (fs.map fun (n, t, d) => { name := n, val := t, doc := d }))
    let t ← stmtR; lit "."
    return ← done (.df bs l (some (.sort "Prop")) true t)
  if ← tryLit "We say that " then
    let l ← orR [rowPhrase (·.say) (do lit " if "), do let l ← mathR; lit " if "; return l] "a statement to define"
    if ← tryLit "the following holds:" then
      let fs ← fieldsR (do uncap; stmtR)
      return ← done (.struct bs l [] true (fs.map fun (n, t, d) => { name := n, val := t, doc := d }))
    -- the source says `: Prop`
    if ← tryLit "\\leanprop{}" then
      let t ← stmtR; lit "."
      return ← done (.df bs l (some (.sort "Prop")) true t)
    let t ← stmtR; lit "."
    return ← done (.df bs l none false t)
  if ← tryLit "An element of " then
    let l ← mathR
    lit " consists of "
    let mut ext : List Tm := []
    while !(← peek "the following:") do ext := ext ++ [← orR [rowPhrase (·.sg), mathR] "a structure"]; lit " and "
    lit "the following:"
    let fs ← fieldsR (do uncap; orR [do let t ← rowPhrase (·.sg); (if ← peek "." then pure t else failR "."), stmtR] "a field")
    return ← done (.struct bs l ext false (fs.map fun (n, t, d) => { name := n, val := t, doc := d }))
  let _ := kind
  if !(← tryLit "Then ") then uncap
  let t ← stmtR; lit "."
  done (.thm bs t "")

def itemR : R (Option Item) := do
  ws
  if (← get).isEmpty || (← peek "\\end{document}") then return none
  for w in ["namespace", "section", "end"] do
    if ← tryLit ("\\lean" ++ w ++ "{") then
      modify ('{' :: ·); return some { body := .scope w (← verb) }
  lit "\\begin{"
  let env := String.ofList ((← get).takeWhile (· != '}'))
  modify (·.drop (env.length + 1))
  let o ← options
  let get' (k : String) := (o.lookup k).getD ""
  let trimNl (s : String) : String := ((if s.startsWith "\n" then s.drop 1 else s.drop 0).toString |> fun s => if s.endsWith "\n" then (s.dropEnd 1).toString else s)
  let proof : R String := do
    match ← optR (do ws; lit "\\begin{leanproof}"; untilEnd "leanproof") with | some s => return trimNl s | none => return ""
  match env with
  | "leancommand" => return some { body := .cmd (trimNl (← untilEnd env)) }
  | "leanheader" => return some { body := .header (trimNl (← untilEnd env)) }
  | "leanremark" => return some { body := .remark (get' "style") (undoc (trimNl (← untilEnd env))) }
  | "leansetting" => let bs ← letsR; ws; lit "\\end{leansetting}"; return some { body := .setting bs }
  | "leannosentence" =>
    let base : Item := { kind := get' "kind", name := get' "name", attr := get' "attr", priv := get' "private" == "yes", body := .code "" "" }
    let doc ← docR
    ws; lit "\\leanwhy"; let why ← verb; ws; lit "\\end{leannosentence}"; ws
    lit "\\begin{leansource}"
    return some { base with doc, body := .code why (trimNl (← untilEnd "leansource")) }
  | _ =>
    let doc ← docR
    let (b, _) ← bodyR (get' "kind")
    ws
    let sk ← optR (do lit "\\leansketch"; braced)
    ws; lit ("\\end{" ++ env ++ "}")
    let pr ← proof
    let b := match b with
      | .thm bs t _ => .thm bs t pr | .raw bs l t _ => .raw bs l t pr | .wher bs l t fs _ => .wher bs l t fs pr | b => b
    return some { kind := get' "kind", name := get' "name", attr := get' "attr", deriv := get' "deriving", priv := get' "private" == "yes", doc, body := b, sketch := sk.getD "" }

/-- the marks of a linked document say nothing to Lean -/
def dropMarks (s : String) : String := match s.splitOn "\\leanword{" with
  | [] => s
  | a :: r => a ++ String.join (r.map fun p =>
    let p := "}{".intercalate ((p.splitOn "}{").drop 1)
    "}".intercalate ((p.splitOn "}").headD "" :: []) ++ "}".intercalate ((p.splitOn "}").drop 1))
partial def readTex (s : String) : Except String (List Item) := do
  let s := dropMarks s
  let body := match s.splitOn "\\begin{document}" with | _ :: b :: _ => b | _ => s
  let body := (body.splitOn "\\maketitle").getLastD body
  let rec go (l : List Char) (acc : List Item) : Except String (List Item) := do
    match ← itemR.run l with
    | (none, _) => return acc.reverse
    | (some i, r) => go r (i :: acc)
  go body.toList []
end TwoWay
