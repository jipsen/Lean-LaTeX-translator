import Lean
/-! Compare a compiled module with the one made from the returned file.
Attributes (simp, instances, duals) are compared by Attributes.lean.
Usage: lean --run Compare.lean <search path of the original> <search path of the new one> <first> <last> -/
open Lean Meta

structure Side where
  env : Environment
  names : Array Name
  mod : ModuleData

unsafe def load (path : String) (m : Name) : IO Side := do
  searchPathRef.set ((path.splitOn ":").map (⟨·⟩))
  let env ← importModules #[{ module := m, importAll := true }] {} 0
  let some i := env.getModuleIdx? m | throw (.userError "module?")
  let md := env.header.moduleData[i.toNat]!
  return { env, names := (md.constNames.filterMap fun n =>
    if env.getModuleIdxFor? n == some i then some n else none), mod := md }

def strip (n : Name) : Name := if n.hasMacroScopes then n.eraseMacroScopes else n
partial def binders : Expr → List (Name × BinderInfo)
  | .forallE n t b i => (strip n, i) :: binders t ++ binders b
  | .lam n t b i => (strip n, i) :: binders t ++ binders b
  | .app f a => binders f ++ binders a
  | .mdata _ e => binders e | .proj _ _ e => binders e
  | .letE n t v b _ => (strip n, .default) :: binders t ++ binders v ++ binders b
  | _ => []
partial def outer : Expr → List (Name × BinderInfo)
  | .forallE n _ b i => (if n.hasMacroScopes then `_ else n, i) :: outer b | .mdata _ e => outer e | _ => []

/-- universe levels in one order, so that `max u v` and `max v u` count as the same, and without the
numbers in universe names that Lean makes up from the text of the file -/
def levels (ps : List Name) (e : Expr) : Expr := (e.instantiateLevelParams ps (ps.map (.param <| strip ·))).replace fun
  | .sort l => some (.sort l.normalize) | .const n ls => some (.const n (ls.map (·.normalize))) | _ => none

unsafe def main (args : List String) : IO UInt32 := do
  let (p, q, first, last, m, m') ← match args with
    | [p, q, first, last] => pure (p, q, first, last, `Mathlib.Order.Lattice, `Mathlib.Order.Lattice)
    | [p, q, first, last, m, m'] => pure (p, q, first, last, m.toName, m'.toName)
    | _ => return 2
  let a ← load p m; let b ← load q m'
  let user (n : Name) : Bool := !n.isInternalDetail
  let nameSet (s : Side) := s.names.foldl (init := ({} : NameSet)) (·.insert ·)
  let sa := nameSet a; let sb := nameSet b
  let line (s : Side) (n : Name) : Option Nat := ((declRangeExt.find? (level := .server) s.env n)).map (·.range.pos.line)
  let inSec (n : Name) : Bool := match line a n with | some l => first.toNat! ≤ l && l ≤ last.toNat! | none => false
  IO.println s!"names in the module: original {a.names.size}, returned {b.names.size}"
  let onlyA := a.names.filter (!sb.contains ·); let onlyB := b.names.filter (!sa.contains ·)
  IO.println s!"names only in the original: {onlyA.toList.take 20}"
  IO.println s!"names only in the returned file: {onlyB.toList.take 20}"
  let secNames := a.names.filter fun n => inSec n && user n
  IO.println s!"named declarations of the section, with the duals and helpers Lean makes: {secNames.size}"
  let imports (s : Side) := s.mod.imports.map (·.module)
  unless imports a == imports b do IO.println s!"  imports differs: {(imports a).size}: {imports b}"
  -- a file with imports only has no names
  let mut same := onlyA.isEmpty && onlyB.isEmpty && imports a == imports b && !(imports a).isEmpty
  for (label, ns) in [("section", secNames), ("whole file", a.names.filter fun n => sb.contains n)] do
    let mut n := 0; let mut order : List Name := []
    let mut bad : List (String × List Name) := []
    let add (k : String) (x : Name) (l : List (String × List Name)) := (k, x :: ((l.lookup k).getD [])) :: l.filter (·.1 != k)
    for x in ns do
      let some c := a.env.find? x | continue
      let some d := b.env.find? x | bad := add "missing" x bad; continue
      n := n + 1
      if c.type != d.type then
        if levels c.levelParams c.type == levels d.levelParams d.type then order := x :: order else bad := add "type" x bad
      unless (binders c.type).map (·.2) == (binders d.type).map (·.2) do bad := add "binder kinds" x bad
      unless (outer c.type).map (·.1) == (outer d.type).map (·.1) do bad := add "argument names" x bad
      unless (binders c.type).map (·.1) == (binders d.type).map (·.1) do bad := add "names of bound variables inside" x bad
      unless c.levelParams.map strip == d.levelParams.map strip do bad := add "universe names" x bad
      unless c.isTheorem == d.isTheorem && c.isAxiom == d.isAxiom && c.isDefinition == d.isDefinition do bad := add "kind" x bad
      let v := c.value? (allowOpaque := true); let w := d.value? (allowOpaque := true)
      if v != w then
        if v.map (levels c.levelParams) == w.map (levels d.levelParams) then order := if order.contains x then order else x :: order
        else bad := add (if c.isTheorem then "proof term" else "value") x bad
      unless isProtected a.env x == isProtected b.env x do bad := add "protected" x bad
      unless getReducibilityStatusCore a.env x == getReducibilityStatusCore b.env x do bad := add "reducibility" x bad
      let da ← findDocString? a.env x; let db ← findDocString? b.env x
      unless da == db do bad := add "docstring" x bad
    IO.println s!"{label}: compared {n}"
    if bad.isEmpty then IO.println "  all the same: type, binder kinds, argument names, bound variables, universe names, value or proof, protected, reducibility, docstring"
    unless order.isEmpty do IO.println s!"  same up to the order of universes in `max` or a universe name made by Lean: {order.length}: {order.take 60}"
    same := same && bad.isEmpty
    for (k, l) in bad do IO.println s!"  {k} differs: {l.length}: {l.take 60}"
  -- everything else the file records for later files (attributes and so on), by number of entries
  let cnt (s : Side) := s.mod.entries.map fun (n, es) => (n, es.size)
  let ca := cnt a; let cb := cnt b
  let other (n : Name) : Nat := (cb.find? (fun (m, _) => m == n)).elim 0 (·.2)
  let diff := ca.filter fun (n, k) => other n != k
  IO.println s!"kinds of attribute data recorded: {(ca.filter (·.2 > 0)).size}; kinds whose number of entries differs: {diff.map fun (n, k) => (n, k, other n)}"
  -- which modules Lean loaded on the way is not part of the declarations
  let diff := diff.filter fun (n, _) => privateToUserName n != `Lean.extraModUses
  -- 1: something differs
  return if same && diff.isEmpty then 0 else 1
