import Lean
/-!
# Words for the Equational library

One row for each Lean constant that has a notation. Printer, reader, LaTeX macros and Markdown
all use this table. To change a notation, change its row.

`lean` says how Lean writes it: `_` is an argument that Lean infers, a name is an argument of the
LaTeX macro (`#1`, `#2`, … in that order), `a.ops` the operations of the model `a`,
a head that starts with a dot is written as a projection of the first argument, and
the head `$` stands for a variable whose type is `on`.

One notation is not a row: a variable for a model on the set `A` is printed as a bold **A**,
whatever its Lean name. The rule is `algSet` in Mid.lean, the macro `\alg{A}{a}`.
-/
open Lean
namespace TwoWay

structure Row where
  lean : String
  m : String
  tex : String
  /-- how tightly the notation binds; 100 needs no brackets -/
  prec : Nat := 100
  /-- arguments that are put in brackets unless they are short -/
  tight : List Nat := []
  /-- as a sentence -/
  say : String := ""
  /-- as a kind of thing: singular and plural -/
  sg : String := ""
  pl : String := ""
  /-- as a kind of map from `#1` to `#2` -/
  mapSg : String := ""
  mapPl : String := ""
  /-- in "let … ", for an instance -/
  inst : String := ""
  /-- implicit argument shown to the reader and skipped on the way back; it is `#0` -/
  extra : String := ""
  on : Name := .anonymous
  deriving Inhabited, Repr

def rows : List Row := [
  -- Lean's own
  { lean := "Nat", m := "Nats", tex := "\\mathbb{N}" },
  { lean := "Bool", m := "Bools", tex := "\\mathrm{Bool}" },
  { lean := "Empty", m := "EmptySet", tex := "\\varnothing" },
  { lean := "True", m := "TrueP", tex := "\\mathrm{true}" },
  { lean := "False", m := "FalseP", tex := "\\mathrm{false}" },
  { lean := "Fin n", m := "Below", tex := "\\mathbb{N}_{<#1}" },
  { lean := "Fin.succ j", m := "Succ", tex := "#1+1", prec := 65, tight := [1] },
  { lean := "Fin.elim0", m := "NoTuple", tex := "\\langle\\rangle" },
  { lean := "Fin.cases x a", m := "Front", tex := "\\langle #1,#2\\rangle" },
  { lean := "Prod.fst", m := "ProjL", tex := "\\pi_1" },
  { lean := "Prod.snd", m := "ProjR", tex := "\\pi_2" },
  { lean := "Subtype P", m := "SubtypeOf", tex := "\\{x\\mid #1(x)\\}", tight := [1] },
  { lean := "Subtype.val", m := "Incl", tex := "\\iota" },
  { lean := "Nonempty X", m := "Inhab", tex := "#1\\ne\\varnothing", prec := 50, say := "there is an element of $#1$" },
  { lean := "DecidableEq X", m := "DecEq", tex := "\\mathrm{DecEq}(#1)", inst := "equality on $#1$ be decidable" },
  { lean := "CoeFun F f", m := "CoeFn", tex := "\\mathrm{CoeFun}(#1,#2)", inst := "$#1$ act as maps through $#2$" },
  { lean := "List X", m := "Lists", tex := "\\mathrm{List}(#1)", sg := "a list of elements of $#1$", pl := "lists of elements of $#1$" },
  { lean := "List.length L", m := "Length", tex := "|#1|" },
  { lean := "List.get L i", m := "Entry", tex := "#1_{#2}", tight := [1] },
  { lean := "List.Pairwise R L", m := "Pairw", tex := "\\mathrm{Pairwise}(#1,#2)", say := "any two entries of $#2$ in order satisfy $#1$" },
  { lean := "Setoid A", m := "Equiv", tex := "\\mathrm{Eq}(#1)", sg := "an equivalence relation on $#1$", pl := "equivalence relations on $#1$" },
  { lean := ".r θ x y", m := "Related", tex := "#2\\mathrel{#1}#3", prec := 50, on := `Setoid.r },
  { lean := "_root_.Quotient s", m := "Classes", tex := "#0/#1", extra := "α", prec := 70, tight := [1] },
  { lean := "_root_.Quotient.mk s x", m := "ClassOfElt", tex := "[#2]_{#1}" },
  { lean := "_root_.Quotient.lift f h q", m := "LiftFn", tex := "\\overline{#1}(#3)" },
  { lean := "true", m := "BTrue", tex := "\\mathrm{true}", on := `Bool.true },
  { lean := "inferInstance", m := "standard", tex := "\\mathrm{std}" },
  { lean := "List.any L p", m := "AnyIn", tex := "\\mathrm{any}_{#1}(#2)" },
  { lean := "List.filter p L", m := "Filter", tex := "[\\,#2\\mid #1\\,]" },
  { lean := "List.flatMap f L", m := "FlatMap", tex := "\\textstyle\\bigcup_{#2}(#1)" },
  -- Core
  { lean := "Equational.Ops S A", m := "OpsOn", tex := "\\mathrm{Ops}_{#1}(#2)",
    sg := "an $#1$-algebra structure on $#2$", pl := "$#1$-algebra structures on $#2$", inst := "$#2$ be an $#1$-algebra" },
  { lean := "Equational.Ops.act f a", m := "act", tex := "#1(#2)", tight := [1] },
  { lean := "@Equational.Ops.act _ _ a.ops _ f x", m := "actIn", tex := "#2^{#1}(#3)", tight := [2] },
  { lean := "@Equational.Ops.act _ _ o _ f x", m := "actWith", tex := "#2^{#1}(#3)", tight := [2] },
  { lean := "Equational.Term S m", m := "Terms", tex := "\\mathrm{Tm}_{#1}(#2)" },
  { lean := "Equational.Term.var x", m := "termVar", tex := "\\mathsf{x}_{#1}" },
  { lean := "Equational.Term.app f t", m := "termApp", tex := "#1(#2)", tight := [1] },
  { lean := "Equational.eval ρ t", m := "eval", tex := "#2(#1)", tight := [2] },
  { lean := "@Equational.eval _ _ _ a.ops ρ t", m := "evalIn", tex := "#3^{#1}(#2)", tight := [3] },
  { lean := "@Equational.eval _ _ _ o ρ t", m := "evalWith", tex := "#3^{#1}(#2)", tight := [3] },
  { lean := "Equational.Theory S", m := "Theories", tex := "\\mathrm{Th}(#1)", sg := "a theory of signature $#1$", pl := "theories of signature $#1$" },
  { lean := "$T n l r", m := "Axm", tex := "(#3\\approx #4)\\in #1", prec := 50, on := `Equational.Theory },
  { lean := "Equational.Models T A", m := "Sat", tex := "#2\\models #1", prec := 50, say := "$#2$ is a model of $#1$", inst := "$#2$ be a model of $#1$" },
  { lean := "@Equational.Models _ T A o", m := "SatWith", tex := "(#2,#3)\\models #1", prec := 50, say := "$#2$ with the operations $#3$ is a model of $#1$" },
  { lean := "Equational.Preserves S h", m := "Pres", tex := "#2\\text{ preserves }#1", prec := 40, say := "$#2$ preserves the operations of $#1$" },
  { lean := "@Equational.Preserves _ _ S a.ops b.ops h", m := "PresIn", tex := "#4\\text{ preserves }#1", prec := 40,
    say := "$#4$ preserves the operations of $#1$, from $#2$ to $#3$" },
  { lean := "@Equational.Preserves _ _ S o p h", m := "PresWith", tex := "#4\\text{ preserves }#1", prec := 40,
    say := "$#4$ preserves the operations of $#1$, given by $#2$ and $#3$" },
  { lean := "@Equational.prodOps _ _ _ o p", m := "prodOf", tex := "#1\\times #2", prec := 70, tight := [1, 2] },
  { lean := "@Equational.piOps _ _ _ o", m := "piOf", tex := "\\textstyle\\prod(#1)" },
  { lean := "Equational.Model T A", m := "Mod", tex := "\\mathrm{Mod}_{#1}(#2)", sg := "a model of $#1$ on $#2$", pl := "models of $#1$ on $#2$" },
  { lean := "Equational.Model.ops a", m := "opsOf", tex := "\\mathrm{ops}(#1)" },
  { lean := "Equational.Model.prod a b", m := "modProd", tex := "#1\\times #2", prec := 70, tight := [1, 2] },
  { lean := "Equational.Model.pi a", m := "modPi", tex := "\\textstyle\\prod(#1)" },
  { lean := "Equational.Model.sub a P h", m := "modSub", tex := "#1|_{#2}", tight := [1] },
  { lean := "Equational.Model.image a o h p q", m := "modImage", tex := "#3[#1]", tight := [3] },
  -- Bridge
  { lean := "Equational.Representation C T", m := "Repr", tex := "\\mathrm{Rep}(#1,#2)", sg := "a representation of $#1$ by models of $#2$", pl := "representations of $#1$ by models of $#2$" },
  { lean := "Equational.nil", m := "nilT", tex := "\\langle\\rangle" },
  { lean := "Equational.cons x a", m := "consT", tex := "\\langle #1,#2\\rangle" },
  -- Closure
  { lean := "Equational.Closed S P", m := "ClosedP", tex := "#2\\text{ is closed}", prec := 40, say := "$#2$ is closed under the operations of $#1$" },
  { lean := "@Equational.Closed _ S a.ops P", m := "ClosedIn", tex := "#3\\text{ is closed}", prec := 40, say := "$#3$ is closed under the operations of $#1$ in $#2$" },
  { lean := ".ops h", m := "restr", tex := "\\mathrm{ops}_{#0}", extra := "P", on := `Equational.Closed.ops },
  -- Hom, Category
  { lean := "Equational.Hom a b", m := "Homs", tex := "\\mathrm{Hom}(#1,#2)", mapSg := "a homomorphism", mapPl := "homomorphisms" },
  { lean := ".toFun f", m := "fnOf", tex := "#1", on := `Equational.Hom.toFun },
  { lean := "Equational.Hom.comp g f", m := "after", tex := "#1\\circ #2", prec := 90, tight := [1, 2] },
  { lean := "Equational.Hom.id a", m := "idOf", tex := "\\mathrm{id}_{#1}" },
  { lean := "Equational.Hom.ker f", m := "kerOf", tex := "\\ker(#1)" },
  { lean := "Equational.Hom.factor f", m := "factorOf", tex := "\\bar{#1}" },
  { lean := "Equational.AlgebraCategory O", m := "AlgCat", tex := "\\mathrm{Cat}(#1)", sg := "a category with objects $#1$", pl := "categories with objects $#1$" },
  { lean := "Equational.Algebra T", m := "Algs", tex := "\\mathrm{Mod}(#1)", sg := "a $#1$-algebra", pl := "$#1$-algebras" },
  { lean := "Equational.Algebra.Hom X Y", m := "AlgHoms", tex := "\\mathrm{Hom}(#1,#2)", mapSg := "a homomorphism of algebras", mapPl := "homomorphisms of algebras" },
  { lean := "Equational.Algebra.category T", m := "algCat", tex := "\\mathbf{Alg}(#1)" },
  { lean := "Equational.Algebra.carrier X", m := "carrierOf", tex := "|#1|" },
  { lean := "Equational.Algebra.model X", m := "modelOf", tex := "\\mathbf{m}(#1)" },
  { lean := ".prod X Y", m := "algProd", tex := "#1\\times #2", prec := 70, tight := [1, 2], on := `Equational.Algebra.prod },
  { lean := "Equational.Algebra.fst X Y", m := "algFst", tex := "\\pi_1^{#1,#2}" },
  { lean := "Equational.Algebra.snd X Y", m := "algSnd", tex := "\\pi_2^{#1,#2}" },
  { lean := "Equational.Algebra.pair f g", m := "algPair", tex := "\\langle #1,#2\\rangle" },
  { lean := "Equational.Algebra.pi X", m := "algPi", tex := "\\textstyle\\prod #1", prec := 70, tight := [1] },
  { lean := "Equational.Algebra.proj X j", m := "algProj", tex := "\\pi_{#2}^{#1}" },
  { lean := "Equational.Algebra.lift f", m := "algLift", tex := "\\langle #1\\rangle" },
  -- Deduction, Theory
  { lean := "Equational.TermOn S X", m := "TermsOn", tex := "\\mathrm{Tm}_{#1}(#2)" },
  { lean := "Equational.TermOn.var x", m := "genVar", tex := "\\mathsf{x}_{#1}" },
  { lean := "Equational.TermOn.app f t", m := "genApp", tex := "#1(#2)", tight := [1] },
  { lean := "Equational.TermOn.eval ρ t", m := "evalOn", tex := "#2(#1)", tight := [2] },
  { lean := "@Equational.TermOn.eval _ _ A a.ops ρ t", m := "evalOnIn", tex := "#4^{#2}(#3)", tight := [4] },
  { lean := "@Equational.TermOn.eval _ _ A o ρ t", m := "evalOnWith", tex := "#4^{#2}(#3)", tight := [4] },
  { lean := "Equational.TermOn.subst σ t", m := "subst", tex := "#2[#1]", tight := [2] },
  { lean := "Equational.Term.instantiate σ t", m := "inst", tex := "#2[#1]", tight := [2] },
  { lean := "Equational.Derives T p q", m := "Proves", tex := "#1\\vdash #2\\approx #3", prec := 50 },
  { lean := "Equational.Theory.closure T", m := "closureOf", tex := "\\mathrm{Cn}(#1)" },
  -- Quotient
  { lean := "Equational.Tuple.Invariant s f", m := "Invt", tex := "#2\\text{ is invariant}", prec := 40, say := "$#2$ is invariant under $#1$" },
  { lean := "Equational.Tuple.fixHead s f h q", m := "fixHead", tex := "#2_{#4}", tight := [2] },
  { lean := "Equational.Tuple.descend s f h x", m := "descend", tex := "\\overline{#2}(#4)" },
  { lean := "Equational.Congruence a", m := "Congs", tex := "\\mathrm{Con}(#1)", sg := "a congruence of $#1$", pl := "congruences of $#1$" },
  { lean := "Equational.Congruence.toSetoid θ", m := "relOf", tex := "#1" },
  { lean := "Equational.Congruence.diag a", m := "diag", tex := "\\Delta_{#1}" },
  { lean := "Equational.Congruence.total a", m := "total", tex := "\\nabla_{#1}" },
  { lean := "Equational.Congruence.intersection a P", m := "meetAll", tex := "\\textstyle\\bigcap #2", prec := 70, tight := [2] },
  { lean := "Equational.Congruence.generated a R", m := "Cg", tex := "\\mathrm{Cg}^{#1}(#2)" },
  { lean := "Equational.Congruence.Quotient θ", m := "Quo", tex := "#0/#1", extra := "A", prec := 70, tight := [1] },
  { lean := "Equational.Congruence.quotientOps θ", m := "quoOps", tex := "\\mathrm{ops}/#1", prec := 70, tight := [1] },
  { lean := "Equational.Congruence.quotientModel θ", m := "quoMod", tex := "#0/#1", extra := "a", prec := 70, tight := [1] },
  { lean := "Equational.Congruence.proj θ", m := "quoFn", tex := "\\nu_{#1}" },
  { lean := "Equational.Congruence.mkQ θ", m := "nat", tex := "\\nu_{#1}" },
  { lean := "Equational.Congruence.lift θ f h", m := "quoLift", tex := "\\overline{#2}_{#1}" },
  -- Free
  { lean := "Equational.Free.noLaws S", m := "noLaws", tex := "\\varnothing_{#1}" },
  { lean := "Equational.Free.raw o", m := "rawMod", tex := "\\mathrm{raw}(#1)" },
  { lean := "Equational.Free.congruence T X", m := "freeCong", tex := "{\\equiv_{#1,#2}}" },
  { lean := "Equational.Free T X", m := "FreeAlg", tex := "F_{#1}(#2)" },
  { lean := "Equational.Free.ofTerm T t", m := "classOf", tex := "[#2]_{#1}" },
  { lean := "Equational.Free.model T X", m := "freeMod", tex := "\\mathbf{F}_{#1}(#2)" },
  { lean := "Equational.Free.gen T x", m := "gen", tex := "\\bar{#2}" },
  { lean := "Equational.Free.interpret a ρ", m := "interp", tex := "\\tilde{#2}^{#1}" },
  { lean := "Equational.Free.lift a ρ", m := "freeLift", tex := "\\hat{#2}^{#1}" },
  -- Compactness
  { lean := "Equational.Entails T p q", m := "Entl", tex := "#1\\models #2\\approx #3", prec := 50 },
  { lean := "Equational.Theory.Axiom T", m := "AxiomsOf", tex := "\\mathrm{Ax}(#1)", sg := "an axiom of $#1$", pl := "axioms of $#1$" },
  { lean := "Equational.Theory.fromList T L", m := "onlyAx", tex := "#1_{#2}", tight := [1] },
  -- Presentation
  { lean := "Equational.Presented.pairs T R x y", m := "relPairs", tex := "#3\\mathrel{[#2]_{#1}}#4", prec := 50 },
  { lean := "Equational.Presented.congruence T R", m := "relCong", tex := "{\\equiv_{#1,#2}}" },
  { lean := "Equational.Presented T R", m := "PresAlg", tex := "F_{#1}(#0)/#2", extra := "X", prec := 70 },
  { lean := "Equational.Presented.model T R", m := "presMod", tex := "\\mathbf{F}_{#1}(#0)/#2", extra := "X", prec := 70 },
  { lean := "Equational.Presented.algebra T R", m := "presAlg", tex := "\\mathbf{P}_{#1}(#2)" },
  { lean := "Equational.Presented.ofTerm T R t", m := "presClass", tex := "[#3]_{#1,#2}" },
  { lean := "Equational.Presented.gen T R x", m := "presGen", tex := "\\bar{#3}" },
  { lean := "Equational.Presented.Respects R a ρ", m := "Resp", tex := "#3\\text{ respects }#1", prec := 40, say := "$#3$ respects the relations $#1$ in $#2$" },
  { lean := "Equational.Presented.lift R a ρ h", m := "presLift", tex := "\\hat{#3}^{#2}" },
  { lean := "Equational.Presented.Entails T R p q", m := "presEntl", tex := "#1,#2\\models #3\\approx #4", prec := 50 },
  -- SICatalogue
  { lean := "Equational.Birkhoff.ClassOf S", m := "ClassesOf", tex := "\\mathrm{Cls}(#1)", sg := "a class of $#1$-algebras", pl := "classes of $#1$-algebras" },
  { lean := "Equational.Birkhoff.Alg S", m := "AlgOf", tex := "\\mathrm{Alg}(#1)", sg := "an $#1$-algebra with its carrier", pl := "$#1$-algebras with their carriers" },
  { lean := "Equational.Variety S", m := "Varieties", tex := "\\mathrm{Var}(#1)", sg := "a variety of signature $#1$", pl := "varieties of signature $#1$" },
  { lean := "Equational.Birkhoff.𝕍 K", m := "VarOf", tex := "\\mathbb{V}(#1)" },
  { lean := "Equational.Variety.generate K", m := "genVariety", tex := "\\mathbb{V}(#1)" },
  { lean := "Equational.Variety.members V", m := "membersOf", tex := "#1" },
  { lean := "Equational.Birkhoff.siPart K A", m := "SIin", tex := "#2\\in\\mathrm{Si}(#1)", prec := 50, say := "$#2$ is a subdirectly irreducible member of $#1$" },
  { lean := "Equational.Birkhoff.FiniteGenerators K", m := "FinGen", tex := "#1\\text{ is finite}", prec := 40, say := "$#1$ is a finite set of finite algebras" },
  { lean := "Equational.Birkhoff.ClassCD K", m := "CDis", tex := "#1\\text{ is congruence distributive}", prec := 40, say := "$#1$ is congruence distributive" },
  { lean := "Equational.Search.HS A B", m := "HSof", tex := "#1\\in\\mathbb{H}\\mathbb{S}(#2)", prec := 50 },
  { lean := "Equational.Search.Same A B", m := "IsoTo", tex := "#1\\cong #2", prec := 50, tight := [1, 2] },
  { lean := "Equational.Search.Table S", m := "Tables", tex := "\\mathrm{Tab}(#1)", sg := "a finite table for $#1$", pl := "finite tables for $#1$" },
  { lean := "Equational.Search.Table.alg D", m := "algOf", tex := "\\mathrm{alg}(#1)" },
  { lean := "Equational.Search.Checks S", m := "ChecksFor", tex := "\\mathrm{Chk}(#1)", sg := "a procedure that tests all symbols of $#1$", pl := "procedures that test all symbols of $#1$" },
  { lean := "Equational.Search.Table.isSI D c", m := "testSI", tex := "\\mathrm{si}(#1)" },
  { lean := "Equational.Search.Table.sections D c", m := "secOf", tex := "\\mathbb{H}\\mathbb{S}(#1)" },
  { lean := "Equational.Search.family L", m := "familyOf", tex := "\\mathcal{K}(#1)" },
  { lean := "Equational.Search.uniqueIso c L", m := "uniq", tex := "\\mathrm{uniq}(#2)" },
  { lean := "Equational.Search.candidates c L", m := "cands", tex := "\\mathrm{cand}(#2)" },
  { lean := "Equational.Search.catalogue c L", m := "catal", tex := "\\mathrm{cat}(#2)" },
  { lean := "Equational.Search.Catalogue V", m := "Catals", tex := "\\mathrm{SICat}(#1)", sg := "a catalogue of $#1$", pl := "catalogues of $#1$" },
  { lean := "Equational.Search.Catalogue.reps C", m := "repsOf", tex := "\\mathrm{reps}(#1)" },
  { lean := "Equational.Search.Catalogue.Index C", m := "IndexOf", tex := "\\mathrm{I}(#1)" },
  { lean := "Equational.Search.Catalogue.atIndex C i", m := "catAt", tex := "#1_{#2}", tight := [1] },
  { lean := "Equational.Search.Catalogue.below C i j", m := "catLe", tex := "#2\\le_{#1}#3", prec := 50 }]

/-- Infix symbols: Lean, LaTeX, precedence, `r` if it groups to the right. `⇒` is `→` between statements. -/
structure Op where
  lean : String
  tex : String
  prec : Nat
  right : Bool := false
  also : List String := []
  deriving Inhabited
def ops : List Op := [
  { lean := "↔", tex := "\\Leftrightarrow", prec := 20, also := ["\\iff"] },
  { lean := "⇒", tex := "\\Rightarrow", prec := 25, right := true, also := ["\\implies"] },
  { lean := "→", tex := "\\to", prec := 25, right := true, also := ["\\rightarrow"] },
  { lean := "∨", tex := "\\lor", prec := 30 }, { lean := "∧", tex := "\\land", prec := 35 },
  { lean := "=", tex := "=", prec := 50 }, { lean := "≠", tex := "\\ne", prec := 50, also := ["\\neq"] },
  { lean := "∈", tex := "\\in", prec := 50 }, { lean := "⊆", tex := "\\subseteq", prec := 50 },
  { lean := "≤", tex := "\\le", prec := 50, also := ["\\leq"] }, { lean := "<", tex := "<", prec := 50 },
  { lean := "+", tex := "+", prec := 65 }, { lean := "++", tex := "\\mathbin{\\Vert}", prec := 65 },
  { lean := "::", tex := "\\mathbin{::}", prec := 67, right := true },
  { lean := "*", tex := "\\cdot", prec := 70 },
  { lean := "×", tex := "\\times", prec := 70 }, { lean := "∘", tex := "\\circ", prec := 90 }]
def opL (s : String) : Option Op := ops.find? (·.lean == s)

def greek : List (String × String) := [("α","\\alpha"),("β","\\beta"),("γ","\\gamma"),("δ","\\delta"),("ε","\\varepsilon"),
  ("θ","\\theta"),("ι","\\iota"),("κ","\\kappa"),("μ","\\mu"),("ν","\\nu"),("π","\\pi"),("ρ","\\rho"),("σ","\\sigma"),
  ("τ","\\tau"),("φ","\\varphi"),("ψ","\\psi"),("χ","\\chi"),("ω","\\omega"),("Γ","\\Gamma"),("Δ","\\Delta")]

/-! The parts of a row. -/
def Row.words (r : Row) : List String := (r.lean.splitOn " ").filter (· != "")
def Row.explicit (r : Row) : Bool := r.lean.startsWith "@"
def Row.head (r : Row) : String := (r.words.headD "")
/-- the constant, without `@` and `_root_.` -/
def Row.const (r : Row) : Name :=
  if r.on != .anonymous then r.on else
  let h := r.head
  let h := if h.startsWith "@" then (h.drop 1).toString else h
  let h := if h.startsWith "_root_." then (h.drop 7).toString else h
  if h.startsWith "$" then .anonymous else h.toName
/-- the argument patterns -/
def Row.pats (r : Row) : List String := if r.head.startsWith "$" then (r.head.drop 1).toString :: r.words.drop 1 else r.words.drop 1
def Row.arity (r : Row) : Nat := (r.pats.filter (· != "_")).length
def Row.isVar (r : Row) : Bool := r.head.startsWith "$"
def Row.isDot (r : Row) : Bool := r.head.startsWith "."
def rowM (m : String) : Option Row := rows.find? (·.m == m)

-- two rows never share a macro
#guard (rows.map (·.m)).eraseDups.length == rows.length

end TwoWay
