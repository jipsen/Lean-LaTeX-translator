import Read
/-! # Middle form → Lean source -/
open Lean

namespace TwoWay

structure LeanCtx where
  car : String → String := id
  /-- the carrier whose operations a dual inherits: written `(α := α)` -/
  ofCar : Option String := none
  /-- inside a class its own fields, elsewhere operations named in the statement: plain names -/
  own : List String := []

def par (min p : Nat) (s : String) := if p < min then s!"({s})" else s
partial def Fm.lean (c : LeanCtx) (m : Fm) (min : Nat := 0) : String :=
  let par := par min
  match m with
  | .v n | .con n => n
  | .opn op => ((symL op).map (·.fn)).getD op
  | .ap "fst" [a] => a.lean c 1025 ++ ".1" | .ap "snd" [a] => a.lean c 1025 ++ ".2"
  | .ap "swap" [a] => a.lean c 1025 ++ ".swap"
  | .ap f as =>
    let head := if c.own.contains f then f
      else if let some (n, _) := functions.lookup f then n.toString
      else match opFields.lookup f with
      | some (k, _) => s!"{k}.{f}" ++ (match c.ofCar with | some a => s!" (α := {a})" | none => "") | none => f
    par 1024 (" ".intercalate (head :: as.map (·.lean c 1025)))
  | .app f as => par 1024 (" ".intercalate (f.lean c 1024 :: as.map (·.lean c 1025)))
  | .pair a b => s!"({a.lean c}, {b.lean c})"
  | .lam x b | .fam x _ b => par 1 s!"fun {x} => {b.lean c}"
  | .ite p a b => par 1024 s!"ite {p.lean c 1025} {a.lean c 1025} {b.lean c 1025}"
  | .bin op none l r =>
    let s := (symL op).get!
    let (pl, pr) := match s.cls with | .oper => (s.prec, s.prec + 1) | .rel => (51, 51) | .conn => (s.prec + 1, s.prec)
    par s.prec s!"{l.lean c pl} {op} {r.lean c pr}"
  | .bin op (some a) l r => s!"(haveI := {a}; {(Fm.bin op none l r).lean c})"
  | .nrel op none l r => par 40 (if op == "∈" then s!"{l.lean c 51} ∉ {r.lean c 51}" else s!"¬{l.lean c 51} {op} {r.lean c 51}")
  | .nrel op (some a) l r => s!"(haveI := {a}; {(Fm.nrel op none l r).lean c})"

partial def Tp.lean (c : LeanCtx) (t : Tp) (min : Nat := 0) : String :=
  let par := par min
  match t with
  | .car l => c.car l
  | .mem l i => par 1024 s!"{c.car l} {i}"
  | .dual t => t.lean c 1024 ++ "ᵒᵈ"
  | .prod a b => par 35 s!"{a.lean c 36} × {b.lean c 35}"
  | .pi i _ l => par 25 s!"∀ {i}, {c.car l} {i}"
  | .const n => n
  | .sub x t p => "{ " ++ s!"{x} : {t.lean c} // {p.lean c}" ++ " }"
  | .subP _ p => par 1024 s!"Subtype {p}"
  | .ulift u t => par 1024 ("ULift.{" ++ u ++ "} " ++ t.lean c 1025)
  | .fn a b => par 25 s!"{a.lean c 26} → {b.lean c 25}"
  | .equiv a b => par 25 s!"{a.lean c 26} ≃ {b.lean c 26}"
  | .hom k a b => par 1024 s!"{k} {a.lean c 1025} {b.lean c 1025}"
  | .pred n t => par 25 (String.join (List.replicate n (t.lean c 26 ++ " → ")) ++ "Prop")
  | .binop t => let a := t.lean c 26; par 25 s!"{a} → {a} → {a}"
  | .set t => par 1024 s!"Set {t.lean c 1025}"
  | .part k t => par 1024 s!"{k} {t.lean c 1025}"
  | .str k l => par 1024 s!"{k} {c.car l}"

def Qu.lean (c : LeanCtx) (q : Qu) (bk : BK) : String := match q.dom with
  | .ty t =>
    let b := s!"{" ".intercalate q.vs} : {t.lean c}"
    (match bk with | "strict" => s!"∀ ⦃{b}⦄, " | "implicit" => "∀ {" ++ b ++ "}, " | _ => s!"∀ {b}, ")
  | .ss s => String.join (q.vs.map fun v => s!"∀ {v} ∈ {s}, ")
def hypsLean (c : LeanCtx) (hs : List Fm) : String := String.join (hs.map fun h => h.lean c 26 ++ " → ")
def Side.lean (c : LeanCtx) (last : Bool) (s : Side) : String :=
  let one := s.parts.length == 1
  let p := if one then 0 else if s.isOr then 31 else 36
  let wrap (t : String) := if one && last then t else s!"({t})"
  (if s.isOr then " ∨ " else " ∧ ").intercalate (s.parts.map fun
    | .f m => m.lean c p
    | .adj m a on => s!"{a} {m.lean c 1025}" ++ (match on with | some s => " " ++ s | none => "")
    | .ex q m => wrap (match q.dom with
      | .ty t => s!"∃ {" ".intercalate q.vs} : {t.lean c}, {m.lean c}"
      | .ss s => String.join (q.vs.map fun v => s!"∃ {v} ∈ {s}, ") ++ m.lean c)
    | .all q hs m bk => wrap (q.lean c bk ++ hypsLean c hs ++ m.lean c))
/-- `arg`: the statement stands to the left of an arrow or after one. -/
def Ax.lean (c : LeanCtx) (a : Ax) (arg : Bool := false) : String :=
  let q := match a.q with | none => "" | some q => q.lean c a.bk
  let h := hypsLean c a.hyps
  let n := a.sides.length
  let s := " ↔ ".intercalate (a.sides.zipIdx.map fun (s, i) => s.lean c (i + 1 == n))
  let s := if n > 1 && !a.hyps.isEmpty then s!"({s})" else s
  if arg && (n > 1 || a.q.isSome || !a.hyps.isEmpty) then s!"({q}{h}{s})" else q ++ h ++ s

def univLean (u : String) : String := if u == "*" then "Type*" else s!"Type {u}"

def St.ctx (s : St) : LeanCtx :=
  { car := fun l => ((s.cars.find? (·.1 == l)).map (·.2.1)).getD l
    own := s.bns.filterMap fun b => match b.k with | .el _ => some b.name | _ => none }
def St.binders (s : St) : String := Id.run do
  let c := s.ctx
  let br (i : Bool) (t : String) := if i then "{" ++ t ++ "}" else s!"({t})"
  let mut out : List String := []
  let mut bs := s.bns
  while !bs.isEmpty do
    let some b := bs.head? | break
    let mut n := 1
    out := out ++ [match b.k with
      | .car a u none => br b.impl s!"{a} : {univLean u}"
      | .car a u (some i) => br b.impl s!"{a} : {c.car i} → {univLean u}"
      | .cls l k inst =>
        let fam := s.cars.any fun (l', _, _, i) => l' == l && i.isSome
        let t := if fam then s!"∀ i, {k} ({c.car l} i)" else s!"{k} {c.car l}"
        match inst with | some i => s!"[{i} : {t}]" | none => s!"[{t}]"
      | .cond k l rel => if l == "" then s!"[{k} {rel}]" else if k == `Std.Total then s!"[@{k} {c.car l} (· {rel} ·)]" else s!"[{k} {c.car l}]"
      | .el t =>
        let run := bs.takeWhile fun b' => b'.k == b.k && b'.impl == b.impl
        br b.impl s!"{" ".intercalate (run.map (·.name))} : {t.lean c}"
      | .dec => s!"({b.name} : Prop) [Decidable {b.name}]"
      | .hy a => s!"({b.name} : {a.lean c})"]
    if let .el _ := b.k then n := (bs.takeWhile fun b' => b'.k == b.k && b'.impl == b.impl).length
    bs := bs.drop n
  -- a binder that would pass column 90 goes to a new line
  let mut txt := ""; let mut col := 40
  for b in out do
    if col + b.length > 90 then txt := txt ++ "\n    " ++ b; col := 4 + b.length
    else txt := txt ++ " " ++ b; col := col + 1 + b.length
  return txt

partial def defLean (c : LeanCtx) : Fm → String
  | .bin op _ l r => (((opFields.find? (·.2.2 == some op)).map (·.1)).getD op) ++ s!" {l.lean c 1025} {r.lean c 1025}"
  | .ap f as => " ".intercalate (f :: as.map (·.lean c 1025))
  | .app f as => " ".intercalate (defLean c f :: as.map (·.lean c 1025))
  | m => m.lean c

/-- `ns`: the namespace the item stands in. -/
def Item.lean (i : Item) (ns : String := "") : String :=
  let doc (ind : String) : Option String → String | some d => s!"{ind}/--{d}-/\n" | none => ""
  let short (n : String) := if ns != "" && n.startsWith (ns ++ ".") then String.ofList (n.toList.drop (ns.length + 1)) else n
  let attr := if i.attr == "" then "" else s!"@[{i.attr}]\n"
  match i.body with
  | .heading n t => "/-!\n" ++ String.ofList (List.replicate n '#') ++ " " ++ t ++ "\n-/\n"
  | .raw t | .code _ t => t ++ "\n"
  | .header t => t ++ "\n"
  | .remark "line" t => "\n".intercalate ((t.splitOn "\n").map fun l => if l.isEmpty then "--" else "-- " ++ l) ++ "\n"
  | .remark "module" t => "/-!\n" ++ t ++ "\n-/\n"
  | .remark _ t => "/- " ++ t ++ " -/\n"
  | .alias2 o f b => let u (s : String) := if s == "" then "_" else short s
    s!"alias ⟨{u f}, {u b}⟩ := {o}\n"
  | .cls ps l lean univ fs =>
    let c : LeanCtx := { car := fun x => if x == l then lean else x, own := fs.map (·.name) }
    doc "" i.doc ++ attr ++ s!"class {short i.name} ({lean} : {univLean univ}) extends {", ".intercalate (ps.map fun p => s!"{p} {lean}")}" ++
    (if fs.isEmpty then "\n" else " where\n") ++
    String.join (fs.map fun f => doc "  " f.doc ++ "  " ++ (if f.prot then "protected " else "") ++ f.name ++ " : " ++
      (match f.ax with | none => s!"{lean} → {lean} → {lean}" | some a => a.lean c) ++ "\n")
  | .st s proof =>
    let c := s.ctx
    let nm := (if i.prio == "" then "" else s!" (priority := {i.prio})") ++ (if i.name == "" then "" else " " ++ short i.name)
    let kind := if i.abbr then "abbrev" else i.kind
    let head := doc "" i.doc ++ attr ++ (if i.prot then "protected " else "") ++ kind ++ nm ++ s.binders ++ " :\n    " ++
      String.join (s.anon.map fun a => a.lean c true ++ " → ")
    match s.co with
    | .prop a => head ++ a.lean c (!s.anon.isEmpty && a.sides.length > 1) ++ " " ++ proof ++ "\n"
    | .opIs op l adj => head ++ s!"{adj} (α := {c.car l}) (· {op} ·) {proof}\n"
    | .structEq a b k =>
      let st : Tp → String
        | .dual t => s!"{(dualInst.lookup k).get!} {t.lean c 1025}"
        | .car l => (s.bns.findSome? fun b => match b.k with | .cls l' _ i => if l' == l then i else none | _ => none).getD "inferInstance"
        | _ => "inferInstance"
      head ++ s!"{st a} = {st b} {proof}\n"
    | .isA t k ds =>
      let c := { c with ofCar := match t with | .dual u => some (u.lean c 1025) | _ => none }
      let h := head ++ s!"{k} {t.lean c 1025}"
      if proof.startsWith ":=" then h ++ " " ++ proof ++ "\n" else
      h ++ " where\n" ++ String.join (ds.map fun d => s!"  {defLean c d.1} := {d.2.lean c}\n") ++
        (if proof.trimAscii.isEmpty then "" else proof ++ "\n")

/-- What a set-up command does to the open scopes: `some (some n)` opens the namespace n. -/
def scope (t : String) : Option (Option String) ⊕ Bool :=
  let w := (t.splitOn " ").map (·.trimAscii.toString)
  match w with
  | "namespace" :: n :: _ => .inl (some (some n))
  | "end" :: _ => .inr true
  | _ => if w.contains "section" then .inl (some none) else .inr false
/-- A `variable` line matters only to a declaration without a sentence, since every sentence
brings its own variables. Is there one before the scope closes? -/
def variableUsed : List Item → Nat → Bool
  | [], _ => false
  | i :: r, d => match i.body with
    | .code .. => true
    | .raw t => match scope t with
      | .inl _ => variableUsed r (d + 1)
      | .inr true => d != 0 && variableUsed r (d - 1)
      | .inr false => variableUsed r d
    | _ => variableUsed r d
/-- The whole file, item by item; open namespaces decide how names are shortened. -/
partial def fileLean (items : List Item) : String := "\n".intercalate (go [] items) where
  go (st : List (Option String)) : List Item → List String
  | [] => []
  | i :: r =>
    let t := i.lean (".".intercalate (st.reverse.filterMap id))
    match i.body with
    | .raw x =>
      if x.startsWith "variable" && !variableUsed r 0 then go st r else
      match scope x with
      | .inl o => t :: go (o.getD none :: st) r
      | .inr true => t :: go (st.drop 1) r
      | .inr false => t :: go st r
    | _ => t :: go st r

/-- A key for each item, for comparing two versions of a file. -/
def keys (items : List Item) : List (String × Item) := Id.run do
  let mut out := []; let mut prev := "the start"; let mut n : List (String × Nat) := []
  for i in items do
    if i.name != "" then out := (i.name, i) :: out; prev := i.name
    else
      let k := s!"{i.kind} after {prev}"; let m := (n.lookup k).getD 0 + 1
      n := (k, m) :: n; out := (if m == 1 then k else s!"{k}, number {m}", i) :: out
  return out.reverse
/-- The stamp of an item is a hash of its Lean code: it does not change with the wording or the symbols. -/
def stamp (i : Item) : String := toString (hash (i.lean))
def stampsTex (items : List Item) : String :=
  "\\begin{leanstamps}\n" ++ String.join ((keys items).map fun (k, i) => s!"{stamp i} {k}\n") ++ "\\end{leanstamps}\n"
def stampsOf (s : String) : List (String × String) :=
  match (splitAt1 s "\\begin{leanstamps}\n").bind fun (_, r) => splitAt1 r "\\end{leanstamps}" with
  | some (t, _) => (t.splitOn "\n").filterMap fun l => (splitAt1 l " ").map fun (h, k) => (k, h)
  | none => []

end TwoWay
