import Mathlib.Order.Lattice
/-! What Lean's attributes say about each name of the module: one line a name, to compare two versions. -/
open Lean Meta Elab Command
run_cmd do
  let env ← getEnv
  let some i := env.getModuleIdx? `Mathlib.Order.Lattice | throwError "?"
  let simp ← liftCoreM getSimpTheorems
  let mut out : Array String := #[]
  let mut n1 := 0; let mut n2 := 0; let mut n3 := 0
  for n in env.header.moduleData[i.toNat]!.constNames do
    let s := simp.isLemma (.decl n); let i ← liftCoreM (isInstance n)
    let p ← liftCoreM (getInstancePriority? n)
    let d := Mathlib.Tactic.Translate.findTranslationName? env Mathlib.Tactic.ToDual.data n
    if s then n1 := n1 + 1
    if i then n2 := n2 + 1
    if d.isSome then n3 := n3 + 1
    out := out.push s!"{n} simp={s} instance={i} priority={p} dual={d} reducible={repr (getReducibilityStatusCore env n)}"
  for l in out.qsort (· < ·) do IO.println l
  IO.println s!"TOTAL simp {n1}, instances {n2}, with a dual {n3}"
