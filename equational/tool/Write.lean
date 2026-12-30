import Mid
/-! # Middle form → Lean source -/
open Lean
namespace TwoWay
structure W where
  ns : Name := .anonymous
  /-- names of variables, which a short name must not meet -/
  avoid : List String := []
  /-- the declaration that is written: inside `Universal.Models`, the name `Models` means this one -/
  cur : String := ""
/-- a name as it is written inside a namespace -/
def shorten (ns : W) (h : String) : String :=
  let (at', h) := if h.startsWith "@" then ("@", (h.drop 1).toString) else ("", h)
  let p := ns.ns.toString ++ "."
  let sh := (h.drop p.length).toString
  at' ++ (if ns.ns != .anonymous && h.startsWith p && !ns.avoid.contains ((sh.splitOn ".").headD "") && !ns.cur.endsWith ("." ++ sh) then sh else h)

mutual
partial def Tm.lean (ns : W) (t : Tm) : String := match t with
  | .v n | .num n | .op n => n
  | .hole | .slot | .filled _ => "_"
  | .auto _ => ""
  | .dot t f | .up t f => t.arg ns ++ "." ++ f
  | .cdot => "·"
  | .sect t => "(" ++ t.lean ns ++ ")"
  | .sort s => s | .prf s | .code s => s
  | .voc m us _ as => match rowM m with
    | none => "?"
    | some r => Id.run do
      -- missing last arguments are left out
      let pats := (r.pats.zip (as ++ r.pats.map fun _ => .hole)).filterMap fun (p, a) => if a matches .auto _ then none else some p
      let as := as.filter fun a => !(a matches .auto _)
      let shown := pats.filter (· != "_")
      let as' := (as.reverse.dropWhile (· == .slot)).reverse
      let mut left := as'; let mut words : List String := []
      let mut n := shown.length - as'.length
      let _ := n
      for p in pats do
        if p == "_" then words := words ++ ["_"] else
        match left with
        | [] => break
        | a :: l =>
          left := l
          words := words ++ [if p.endsWith ".ops" then "(" ++ shorten ns "UniversalAlgebra.Model.ops" ++ " " ++ a.arg ns ++ ")" else a.arg ns]
      -- arguments that Lean infers and that follow the last given one are not written
      if as'.length < shown.length then words := (words.reverse.dropWhile (· == "_")).reverse
      let u := if us == "" then "" else ".{" ++ us ++ "}"
      if r.isDot then return (words.headD "") ++ r.head ++ String.join (words.drop 1 |>.map (" " ++ ·))
      -- `𝕊 K A` needs no brackets around `𝕊 K`
      if r.isVar then return " ".intercalate ((match as with | f@(.voc ..) :: _ => f.lean ns | _ => words.headD "") :: words.drop 1)
      return " ".intercalate ((shorten ns r.head ++ u) :: words)
  | .app (.voc "SigL" ..) (a :: as) | .app (.voc "ProjL" ..) (a :: as) => " ".intercalate ((a.arg ns ++ ".1") :: as.map (Tm.arg ns))
  | .app (.voc "SigR" ..) (a :: as) | .app (.voc "ProjR" ..) (a :: as) => " ".intercalate ((a.arg ns ++ ".2") :: as.map (Tm.arg ns))
  | .app f as => " ".intercalate ((match f with | .voc .. => f.lean ns | _ => f.arg ns) :: as.map (Tm.arg ns))
  | .sub f i => f.arg ns ++ " " ++ i.arg ns
  | .bin "⇒" a b => a.arg ns ++ " → " ++ (match b with | .bin "⇒" .. | .quant .all .. => b.lean ns | _ => b.arg ns)
  | .bin "→" a b => a.arg ns ++ " → " ++ (match b with | .bin "→" .. | .quant .pi .. => b.lean ns | _ => b.arg ns)
  | .bin o a b => a.arg ns ++ s!" {o} " ++ b.arg ns
  | .not a => "¬ " ++ a.arg ns
  | .tup ts => "⟨" ++ ", ".intercalate (ts.map (Tm.lean ns)) ++ "⟩"
  | .pair ts => "(" ++ ", ".intercalate (ts.map (Tm.lean ns)) ++ ")"
  | .asc e t => "(" ++ e.lean ns ++ " : " ++ t.lean ns ++ ")"
  | .letI v b => "letI := " ++ v.lean ns ++ "; " ++ b.lean ns
  | .quant q bs b =>
    let body := b.lean ns
    match q with
    | .set => "{" ++ ", ".intercalate (bs.map fun b => " ".intercalate b.names ++ tyIn b) ++ " // " ++ body ++ "}"
    | .all | .pi => bs.foldr (fun b r => match b with
        | .mk ns' "m" (some t) => "∀ " ++ " ".intercalate ns' ++ " ∈ " ++ t.lean ns ++ ", " ++ r
        | .mk ns' "" none => "∀ " ++ " ".intercalate ns' ++ ", " ++ r
        | b => "∀ " ++ b.lean ns ++ ", " ++ r) body
    | .ex => bs.foldr (fun b r => match b with
        | .mk ns' "m" (some t) => "∃ " ++ " ".intercalate ns' ++ " ∈ " ++ t.lean ns ++ ", " ++ r
        | .mk ns' _ none => "∃ " ++ " ".intercalate ns' ++ ", " ++ r
        | .mk ns' _ (some t) => "∃ " ++ " ".intercalate ns' ++ " : " ++ t.lean ns ++ ", " ++ r) body
    | .lam => "fun " ++ " ".intercalate (bs.map fun b => match b with | .mk ns' "" none => " ".intercalate ns' | b => b.lean ns) ++ " => " ++ body
where tyIn (b : Bd) : String := match b.ty with | some t => " : " ++ t.lean ns | none => ""
partial def Tm.arg (ns : W) (t : Tm) : String :=
  let s := t.lean ns
  let bare := match t with
    | .v _ | .num _ | .op _ | .hole | .slot | .filled _ | .tup _ | .pair _ | .asc .. | .dot .. | .up .. | .cdot | .sect _ => true
    | .sort s => s == "Prop"
    | .voc .. => !s.contains ' '
    | .quant .set .. => true
    | _ => false
  if bare then s else "(" ++ s ++ ")"
partial def Bd.lean (ns : W) : Bd → String
  | .mk names k ty =>
    let n := " ".intercalate names
    let b := match ty with | some t => (if k == "c" && names.isEmpty then "" else n ++ " : ") ++ t.lean ns | none => n
    match k with | "i" => "{" ++ b ++ "}" | "s" => "⦃" ++ b ++ "⦄" | "c" => "[" ++ b ++ "]" | _ => "(" ++ b ++ ")"
end

def bnsLean (ns : W) (bs : List Bn) : String := String.join (bs.map fun b => " " ++ b.bd.lean ns)
def tyLean (ns : W) : Option Tm → String | some t => " : " ++ t.lean ns | none => ""
def docLean (ind : String) : Option String → String | some d => ind ++ "/-- " ++ d ++ " -/\n" | none => ""

def Item.lean (ns : W) (i : Item) : String := let ns := { ns with cur := i.name }; (if i.deriv == "" then id else (· ++ "\n  deriving " ++ i.deriv)) <|
  let head := docLean "" i.doc ++ (if i.attr == "" then "" else "@[" ++ i.attr ++ "] ") ++ (if i.priv then "private " else "") ++ i.kind ++ " " ++ i.name
  match i.body with
  | .cmd t | .header t => t
  | .scope w n => (w ++ " " ++ n).trimAsciiEnd.toString
  | .remark "line" t => "\n".intercalate ((t.splitOn "\n").map fun l => ("-- " ++ l).trimAsciiEnd.toString)
  | .remark "block" t => "/- " ++ t ++ " -/"
  | .remark _ t => "/-!\n" ++ t ++ "\n-/"
  | .code _ t => docLean "" i.doc ++ t
  | .setting bs => "variable" ++ bnsLean ns bs
  | .thm bs t p => head ++ bnsLean ns bs ++ " : " ++ t.lean ns ++ " " ++ p
  | .df bs _ t _ v => head ++ bnsLean ns bs ++ tyLean ns t ++ " :=\n  " ++ v.lean ns
  | .raw bs _ t c => head ++ bnsLean ns bs ++ tyLean ns t ++ (if c.startsWith "|" then "\n  " else " ") ++ c
  | .eqs bs _ t es => head ++ bnsLean ns bs ++ tyLean ns t ++ String.join (es.map fun (ps, _, r) =>
      "\n  | " ++ ", ".intercalate (ps.map (Tm.lean ns)) ++ " => " ++ r.lean ns)
  | .wher bs _ t fs r => head ++ bnsLean ns bs ++ tyLean ns t ++ " where" ++ String.join (fs.map fun f =>
      "\n  " ++ " ".intercalate (f.name :: f.args) ++ " := " ++ f.val.lean ns) ++ (if r == "" then "" else "\n" ++ r)
  | .struct bs _ ext p fs => head ++ bnsLean ns bs ++ (if ext.isEmpty then "" else " extends " ++ ", ".intercalate (ext.map (Tm.lean ns))) ++
      (if p then " : Prop" else "") ++ " where" ++ String.join (fs.map fun f => "\n" ++ docLean "  " f.doc ++ "  " ++ f.name ++ " : " ++ f.val.lean ns)
  | .ind bs _ t rs => head ++ bnsLean ns bs ++ tyLean ns t ++ " where" ++ String.join (rs.map fun r =>
      "\n" ++ docLean "  " r.doc ++ "  | " ++ r.name ++ bnsLean ns r.bns ++ tyLean ns r.ty)

partial def Tm.bound : Tm → List String
  | .quant _ bs b => (bs.flatMap fun | .mk n _ t => n ++ (t.map Tm.bound).getD []) ++ b.bound
  | .voc _ _ _ as | .tup as | .pair as => as.flatMap Tm.bound | .app f as => f.bound ++ as.flatMap Tm.bound
  | .sub a b | .bin _ a b | .asc a b | .letI a b => a.bound ++ b.bound | .not a | .dot a _ | .up a _ | .sect a => a.bound | _ => []
def Item.bound (i : Item) : List String :=
  let bn (bs : List Bn) := bs.flatMap fun b => b.bd.names ++ (b.bd.ty.map Tm.bound).getD []
  let o (t : Option Tm) := (t.map Tm.bound).getD []
  match i.body with
  | .thm bs t _ => bn bs ++ t.bound | .df bs _ t _ v => bn bs ++ o t ++ v.bound | .raw bs _ t _ => bn bs ++ o t
  | .eqs bs _ t es => bn bs ++ o t ++ es.flatMap fun (_, _, r) => r.bound
  | .wher bs _ t fs _ => bn bs ++ o t ++ fs.flatMap fun f => f.args ++ f.val.bound
  | .struct bs _ _ _ fs => bn bs ++ fs.flatMap fun f => f.name :: f.val.bound
  | .ind bs _ _ rs => bn bs ++ rs.flatMap fun r => bn r.bns ++ o r.ty
  | .setting bs => bn bs | _ => []

def fileLean (is : List Item) : String := Id.run do
  let avoid := (is.flatMap Item.bound).eraseDups
  let mut out : List String := []; let mut ns : List Name := []
  for i in is do
    match i.body with
    | .scope "end" _ => ns := ns.drop 1
    | _ => pure ()
    out := out ++ [i.lean { ns := ns.foldr (fun l acc => acc ++ l) .anonymous, avoid }]
    match i.body with
    | .scope "namespace" n => ns := n.toName :: ns
    | .scope "section" _ => ns := .anonymous :: ns
    | _ => pure ()
  return "\n\n".intercalate (out.filter (· != "")) ++ "\n"
end TwoWay
