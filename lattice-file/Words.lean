import Lean
/-!
# The words of the two-way format

Every symbol, noun and adjective stands here once, and both directions read these tables.
To teach the tool a class or a notation of your own, add a line. To change how something is
printed, change its line. A LaTeX text may stand for one Lean symbol only; this is checked below.
-/
open Lean

namespace TwoWay

/-- **Setting.** `false` prints joins and meets as ∨ and ∧, `true` prints them as ⊔ and ⊓.
Both are always understood when LaTeX is read. -/
def squareSymbols : Bool := false

inductive Cls | oper | rel | conn deriving BEq, Inhabited
structure Sym where
  lean : String
  tex : String
  cls : Cls
  prec : Nat
  /-- LaTeX for the negated relation, if there is one -/
  neg : String := ""
  /-- the function behind the symbol, for `op := …` without variables -/
  fn : String := ""
  /-- the symbol stands for an operation that Lean writes as a function, such as `ld a b` -/
  call : Bool := false
  /-- other LaTeX that is read as the same symbol -/
  also : List String := []
  deriving Inhabited

def symbols : List Sym := [
  { lean := "⊔", tex := if squareSymbols then "\\sqcup" else "\\vee", cls := .oper, prec := 68, fn := "max",
    also := if squareSymbols then ["\\vee", "\\lor"] else ["\\sqcup", "\\lor"] },
  { lean := "⊓", tex := if squareSymbols then "\\sqcap" else "\\wedge", cls := .oper, prec := 69, fn := "min",
    also := if squareSymbols then ["\\wedge", "\\land"] else ["\\sqcap", "\\land"] },
  { lean := "*", tex := "\\cdot", cls := .oper, prec := 70 },
  { lean := "ld", tex := "\\backslash", cls := .oper, prec := 70, call := true },
  { lean := "rd", tex := "/", cls := .oper, prec := 70, call := true },
  { lean := "≤", tex := "\\le", cls := .rel, prec := 50, neg := "\\nleq", also := ["\\leq"] },
  { lean := "<", tex := "<", cls := .rel, prec := 50, neg := "\\nless" },
  { lean := "≥", tex := "\\ge", cls := .rel, prec := 50, neg := "\\ngeq", also := ["\\geq"] },
  { lean := ">", tex := ">", cls := .rel, prec := 50, neg := "\\ngtr" },
  { lean := "=", tex := "=", cls := .rel, prec := 50 },
  { lean := "≠", tex := "\\ne", cls := .rel, prec := 50, also := ["\\neq"] },
  { lean := "∈", tex := "\\in", cls := .rel, prec := 50, neg := "\\notin" },
  { lean := "∧", tex := "\\mathbin{\\&}", cls := .conn, prec := 35 },
  { lean := "∨", tex := "\\mathbin{\\mathrm{or}}", cls := .conn, prec := 30 }]
def symL (s : String) : Option Sym := symbols.find? (·.lean == s)

/-- Constants: LaTeX, Lean text, Lean name. -/
def constants : List (String × String × Name) := [("1", "1", `One.one)]

/-- Class ⇄ noun. -/
def nouns : List (Name × String) := [
  (`SemilatticeSup, "join-semilattice"), (`SemilatticeInf, "meet-semilattice"),
  (`Lattice, "lattice"), (`DistribLattice, "distributive lattice"),
  (`Preorder, "preordered set"), (`PartialOrder, "partially ordered set"),
  (`LinearOrder, "linearly ordered set"), (`Monoid, "monoid"),
  (`ResiduatedLattice, "residuated lattice")]
/-- Classes that only give a set some operation or relation: "a set with …". -/
def equipment : List (Name × String) := [
  (`Max, "a join operation"), (`Min, "a meet operation"), (`LE, "a relation $\\le$"), (`LT, "a relation $<$")]

/-- Class of an operation ⇄ adjective: "the operation ∨ on L is idempotent". -/
def adjectives : List (Name × String) := [
  (`Std.IdempotentOp, "idempotent"), (`Std.Commutative, "commutative"), (`Std.Associative, "associative")]
/-- Property of a function ⇄ adjective; `true` if it is a property on a subset. -/
def fnAdjectives : List (Name × String × Bool) := [
  (`Monotone, "monotone", false), (`Antitone, "antitone", false),
  (`MonotoneOn, "monotone", true), (`AntitoneOn, "antitone", true),
  (`Function.Injective, "injective", false),
  (`Pairwise, "true of any two distinct elements", false)]
/-- Conditions on a relation of a set: class, relation (empty: a relation named in the text), adjective. -/
def conditions : List (Name × String × String) := [
  (`DecidableLE, "≤", "decidable"), (`DecidableLT, "<", "decidable"), (`DecidableEq, "=", "decidable"),
  (`Std.Total, "≤", "total"), (`Std.Symm, "", "symmetric")]
/-- Maps with structure and parts of a structure ⇄ nouns. -/
def homs : List (Name × String) := [(`LatticeHom, "lattice homomorphism"), (`OrderHom, "monotone map")]
def parts : List (Name × String) := [
  (`Order.PFilter, "filter"), (`Order.Ideal, "ideal"), (`Sublattice, "sublattice")]

/-- Functions with a name in the text: LaTeX name, Lean name, `true` if Lean applies it through a coercion. -/
def functions : List (String × Name × Bool) := [
  ("ofDual", `OrderDual.ofDual, true), ("toDual", `OrderDual.toDual, true),
  ("update", `Function.update, false), ("swap", `Prod.swap, false)]
/-- Sets with a name of their own: LaTeX, Lean text, Lean name. -/
def sets : List (String × String × Name) := [
  ("\\mathbb{N}", "ℕ", `Nat), ("\\mathbb{Z}", "ℤ", `Int), ("\\mathrm{Bool}", "Bool", `Bool)]

/-- Fields of a class that are operations: field, class that has it, symbol if it has one. -/
def opFields : List (String × Name × Option String) := [
  ("sup", `SemilatticeSup, none), ("inf", `SemilatticeInf, none),
  ("max", `Max, some "⊔"), ("min", `Min, some "⊓"), ("le", `LE, some "≤"),
  ("ld", `ResiduatedLattice, none), ("rd", `ResiduatedLattice, none)]
/-- The class of a structure ⇄ the instance on the order dual. -/
def dualInst : List (Name × Name) := [
  (`SemilatticeSup, `OrderDual.instSemilatticeSup), (`SemilatticeInf, `OrderDual.instSemilatticeInf)]

/-- Letters for sets, and the Lean names they stand for unless an option says otherwise. -/
def letters : List String := ["L", "M", "N", "K"]
def indexLetters : List String := ["I", "J"]
def leanLetters : List (String × String) :=
  [("L", "α"), ("M", "β"), ("N", "γ"), ("K", "δ"), ("I", "ι"), ("J", "κ")]
/-- Greek variables. -/
def greek : List (String × String) := [("φ", "\\varphi"), ("ψ", "\\psi"), ("θ", "\\theta")]

/-- info: true -/
#guard_msgs in #eval
  let nd (l : List String) := l.eraseDups.length == l.length
  nd (symbols.map (·.lean)) && nd (symbols.flatMap fun s => s.tex :: s.also ++ (if s.neg == "" then [] else [s.neg]))
    && nd (nouns.map (·.2) ++ equipment.map (·.2) ++ homs.map (·.2) ++ parts.map (·.2)) && nd (adjectives.map (·.2))
    && nd (functions.map (·.1)) && nd (sets.map (·.1))
    && nd (fnAdjectives.map fun (_, a, b) => s!"{a}{b}") && nd (conditions.map fun (_, r, a) => r ++ a)

end TwoWay
