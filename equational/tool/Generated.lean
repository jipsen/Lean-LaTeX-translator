import FromLean
import Read
/-! `Generated.lean Module Class out.tex`: what the commands of the library wrote for a class, in words.
For reading only; there is no Lean source to return to. -/
open Lean Meta TwoWay

partial def short (cls : Name) (t : Tm) : Tm := go t where
  nm (n : String) : String := if n.startsWith (cls.toString ++ ".") then (n.drop (cls.toString.length + 1)).toString else n
  sb (n : String) : String := match n.toList with | [c, d] => if d.isDigit then String.ofList [c, Char.ofNat (d.toNat - 48 + '₀'.toNat)] else n | _ => n
  go : Tm → Tm
  | .op n => .op (nm n) | .voc m u e as => .voc m u (e.map go) (as.map go) | .app f as => .app (go f) (as.map go)
  | .v n => .v (sb n) | .sub a b => .sub (go a) (go b) | .bin o a b => .bin o (go a) (go b) | .not a => .not (go a)
  | .dot a f => .dot (go a) f | .up a f => .up (go a) f | .sect a => .sect (go a)
  | .quant q bs b => .quant q (bs.map fun | .mk n k t => .mk (n.map sb) k (t.map go)) (go b)
  | .tup l => .tup (l.map go) | .pair l => .pair (l.map go) | t => t
/-- the names that Lean made up for generated declarations, without their marks; nothing here is read back -/
partial def named : Expr → Expr := go [] where
  go (seen : List Name) : Expr → Expr
    | .forallE n t b i => let m := fresh seen n; .forallE m (go seen t) (go (m :: seen) b) i
    | .lam n t b i => let m := if b.hasLooseBVar 0 then fresh seen n else n; .lam m (go seen t) (go (m :: seen) b) i
    | .app f a => .app (go seen f) (go seen a) | .mdata d e => .mdata d (go seen e) | .proj n i e => .proj n i (go seen e) | e => e
  fresh (seen : List Name) (n : Name) : Name :=
    let n := n.eraseMacroScopes
    if !seen.contains n then n else ((List.range 100).map fun i => n.appendIndexAfter (i + 1)).find? (!seen.contains ·) |>.getD n
def constItem (cls c : Name) : MetaM (Item) := do
  let ci ← getConstInfo c
  let s := short cls
  let nm := (c.replacePrefix cls .anonymous).toString
  let bns (xs : Array Expr) : MetaM (List Bn) := xs.toList.mapM fun x => do
    let d ← x.fvarId!.getDecl
    let k := match d.binderInfo with | .implicit => "i" | .strictImplicit => "s" | .instImplicit => "c" | _ => ""
    let hyp ← isProp d.type
    let n := [short.sb d.userName.eraseMacroScopes.toString]
    let t ← ofExpr d.type
    let role : Role := if hyp && k != "c" then .hyp else .el
    return { bd := .mk (if n.isEmpty && k != "c" then ["_"] else if k == "c" then [] else n) k (some (s t)), role }
  -- neighbours of one set are one "let"
  let join (l : List Bn) : List Bn := l.foldl (init := []) fun acc b => match acc.getLast?, b with
    | some { bd := .mk ns k t, role := .el }, { bd := .mk ms k' t', role := .el } =>
      if k == k' && t == t' && k != "c" then acc.dropLast ++ [{ bd := .mk (ns ++ ms) k t }] else acc ++ [b]
    | _, _ => acc ++ [b]
  match ci with
  | .inductInfo v =>
    let rs ← v.ctors.mapM fun k => do
      let kc ← getConstInfo k
      forallBoundedTelescope (named kc.type) (some v.numParams) fun _ body => forallTelescope body fun xs r => do
        return ({ name := k.getString!, bns := join (← bns xs), ty := some (s (← ofExpr r)) } : Rule)
    return { name := nm, body := .ind [] (.op nm) (some (s (← ofExpr (named ci.type)))) rs }
  | _ => forallTelescope (named ci.type) fun xs r => do
    let co := s (← ofExpr r)
    let bs := join (← bns xs)
    if ← isProp r then return { kind := "theorem", name := nm, body := .thm bs co "" }
    let ex ← xs.toList.filterMapM fun x => do
      let d ← x.fvarId!.getDecl
      return if d.binderInfo == .default then some (Tm.v (short.sb d.userName.eraseMacroScopes.toString)) else none
    let lhs := if ex.isEmpty then Tm.op nm else .app (.op nm) ex
    return { kind := if ← isInstance c then "instance" else "def", name := nm, body := .raw bs lhs (some co) "" }

def parts : List (String × List String) := [
  ("The signature, the axioms, and the two directions between classes and models",
    ["Sym", "Law", "toOps", "toModel", "ofModel", "ofModel_toModel", "toModel_ofModel", "representation"]),
  ("Products", ["instProd", "instPi"]),
  ("Homomorphisms", ["Hom", "HomClass"]),
  ("Congruences and quotients", ["Con", "Quotient", "instQuotient", "mkQ", "mkQ_eq_mkQ", "mkQ_surjective", "ker_mkQ", "lift", "lift_mkQ", "lift_comp_mkQ", "lift_unique"]),
  ("The category", ["Alg", "of", "instAlg", "category"]),
  ("Terms, derivations and consequence", ["Term", "evalTerm", "eval_mul", "Derives", "Entails", "sound", "complete", "derives_iff_entails"]),
  ("Free algebras", ["Free", "instFree"]),
  ("Generators and relations", ["Presented", "instPresented"])]
def helper (n : Name) : Bool := (n.toString.splitOn "ctorIdx").length > 1 || (n.toString.splitOn "noConfusion").length > 1 || (n.toString.splitOn "sizeOf").length > 1 ||
  (n.toString.splitOn "ctorElim").length > 1 || (n.toString.splitOn "injEq").length > 1 || n.getString! == "elim"
/-- "Band(A) be given by an instance" → "A be a band" -/
def tidy (cls s : String) : String :=
  let t := "$ be given by an instance"
  let ps := s.splitOn ("$\\leanop{" ++ cls ++ "}(")
  let s := String.join (ps.zipIdx.map fun (p, i) => if i == 0 then p else
    match p.splitOn (")" ++ t) with
    | a :: r => if !r.isEmpty && !a.contains '$' then "$" ++ a ++ "$ be a " ++ cls.toLower ++ (")" ++ t).intercalate r else "$\\leanop{" ++ cls ++ "}(" ++ p
    | _ => p)
  let s := (s.replace " in the Lean code." ".").replace ",." "."
  s.replace ("$\\textstyle\\prod_{i\\in I}\\leanop{" ++ cls ++ "}(X_{i})" ++ t) ("$X_{i}$ be a " ++ cls.toLower ++ " for every $i\\in I$")
unsafe def main (a : List String) : IO UInt32 := do
  let [mod, clsS, out] := a | return 2
  let lp := ((← IO.getEnv "LEAN_PATH").getD "").splitOn ":"
  searchPathRef.set ((lp.map fun s => (⟨s⟩ : System.FilePath)) ++ [(← findSysroot) / "lib" / "lean"])
  enableInitializersExecution
  let env ← importModules #[{ module := mod.toName }] {} (loadExts := true)
  let cls := clsS.toName
  let some mi := env.getModuleIdx? mod.toName | return 1
  let names := env.header.moduleData[mi.toNat]!.constNames.toList.filter fun n =>
    cls.isPrefixOf n && n != cls && !n.isInternalDetail && !(env.find? n matches some (.recInfo _) | some (.ctorInfo _)) && !isAuxRecursor env n &&
    !isNoConfusion env n && !helper n && !isPrivateName n
  let fields := getStructureFields env cls |>.toList.map (cls ++ ·)
  let names := names.filter fun n => !fields.contains n && n.getString! != "toMul"
  let mut out' : List String := []; let mut bad : List (Name × String) := []; let mut done : List Name := []
  for (title, keys) in _root_.parts do
    out' := out' ++ ["\\section*{" ++ title ++ "}\n"]
    for k in keys do
      let mine := names.filter fun n => !done.contains n && ((n.replacePrefix cls .anonymous).getRoot.toString == k)
      let mine := (mine.toArray.qsort fun a b => a.toString.length < b.toString.length || (a.toString.length == b.toString.length && a.toString < b.toString)).toList
      for n in mine do
        done := done ++ [n]
        let run : IO Item := do
          let (i, _) ← ((constItem cls n).run').toIO { fileName := "", fileMap := default } { env }
          return i
        try let i ← run; out' := out' ++ [tidy clsS i.tex]
        catch e => bad := bad ++ [(n, toString e)]
  IO.println s!"{names.length} declarations, {done.length - bad.length} in words; not listed: {names.filter (!done.contains ·)}"
  for (n, e) in bad do IO.println s!"  {n}: {(e.take 200)}"
  let pre := "\\documentclass[11pt]{article}\n\\usepackage[margin=1in]{geometry}\n\\usepackage[T1]{fontenc}\n\\usepackage[utf8]{inputenc}\n\\usepackage{lmodern}\n\\usepackage{twoway}\n\\title{\\vspace{-3.5em}What \\texttt{equational class " ++ clsS ++ "} writes}\n\\date{Statements of the generated declarations, read from the compiled example}\n\\author{}\n\\begin{document}\n\\maketitle\n"
  let intro := "This page is for reading only: these declarations have no Lean source of their own. The example is the class from the project's README.\n\\begin{leansource}\nequational class Band (A : Type u) extends Mul A where\n  assoc (x y z : A) : x * y * z = x * (y * z)\n  idem (x : A) : x * x = x\n\\end{leansource}\n"
  IO.FS.writeFile out (pre ++ intro ++ "\n".intercalate out' ++ "\\end{document}\n")
  return 0
