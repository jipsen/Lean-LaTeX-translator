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
  /-- `#1` is a structure that the page names only where needed (see `needsIndex` in Mid.lean); this is the
  notation that names it. Its macro is `m` followed by `At`. -/
  idx : String := ""
  /-- the notation when the last argument is missing: the set `a` for `x ∈ a`. Its macro is `m` followed by `Fn`. -/
  fn : String := ""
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
  -- an element of a subset is printed as itself; the inclusion as a map keeps a sign
  { lean := "Subtype.val x", m := "Incl", tex := "#1", fn := "\\iota" },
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
  { lean := "Equational.Search.Catalogue.below C i j", m := "catLe", tex := "#2\\le_{#1}#3", prec := 50 },
  -- Horn: signatures, structures, facts
  { lean := "Equational.Horn.Signature", m := "RelSigs", tex := "\\mathrm{Sig}", sg := "a signature with function and relation symbols", pl := "signatures with function and relation symbols" },
  { lean := "Equational.Horn.Obj L", m := "Strs", tex := "\\mathrm{Str}(#1)", sg := "an $#1$-structure", pl := "$#1$-structures" },
  { lean := "Equational.Horn.Obj.alg A", m := "algPart", tex := "#1" },
  { lean := "Equational.Horn.Obj.act A f t", m := "strAct", tex := "#2^{#1}(#3)", tight := [2], fn := "#2^{#1}" },
  { lean := "Equational.Horn.Obj.rel A p t", m := "strRel", tex := "#2^{#1}(#3)", tight := [2], fn := "#2^{#1}" },
  { lean := "Equational.Horn.Obj.eval A ρ t", m := "strEval", tex := "#3^{#1}(#2)", tight := [3] },
  { lean := "Equational.Horn.Fact L X", m := "Facts", tex := "\\mathrm{At}_{#1}(#2)" },
  { lean := "Equational.Horn.Fact.eq x y", m := "factEq", tex := "#1\\approx #2", prec := 50 },
  { lean := "Equational.Horn.Fact.rel p t", m := "factRel", tex := "#1(#2)", tight := [1] },
  { lean := "Equational.Horn.Fact.map f a", m := "factMap", tex := "#1(#2)", tight := [1] },
  { lean := "Equational.Horn.Obj.trueAt A a", m := "TrueAt", tex := "#1\\models #2", prec := 50 },
  { lean := "Equational.Horn.Sat A ρ a", m := "SatAt", tex := "#1\\models #3[#2]", prec := 50, tight := [3] },
  { lean := "Equational.Horn.Clause.premises c", m := "premOf", tex := "\\mathrm{prem}(#1)" },
  { lean := "Equational.Horn.Denial.premises c", m := "denOf", tex := "\\mathrm{prem}(#1)" },
  { lean := "Equational.Horn.Clause.goal c", m := "goalOf", tex := "\\mathrm{goal}(#1)" },
  { lean := "Equational.Horn.Holds A c", m := "HoldsIn", tex := "#1\\models #2", prec := 50 },
  { lean := "Equational.Horn.Models T A", m := "HornSat", tex := "#2\\models #1", prec := 50 },
  { lean := "Equational.Horn.Universal.Models T A", m := "UnivSat", tex := "#2\\models #1", prec := 50 },
  { lean := "Equational.Horn.Derivable T c", m := "HornProves", tex := "#1\\vdash #2", prec := 50 },
  { lean := "Equational.Horn.Avoid A d", m := "Avoids", tex := "#1\\models #2", prec := 50 },
  -- Horn: homomorphisms and congruences
  { lean := "Equational.Horn.Hom A B", m := "strHoms", tex := "\\mathrm{Hom}(#1,#2)", mapSg := "a homomorphism of structures", mapPl := "homomorphisms of structures" },
  { lean := "Equational.Horn.Hom.toHom f", m := "homPart", tex := "#1" },
  { lean := "Equational.Horn.Hom.comp g f", m := "strAfter", tex := "#1\\circ #2", prec := 90, tight := [1, 2] },
  { lean := "Equational.Horn.Hom.identity A", m := "strId", tex := "\\mathrm{id}_{#1}" },
  { lean := "Equational.Horn.Hom.Embeds f", m := "IsEmb", tex := "#1\\text{ is an embedding}", prec := 40, say := "$#1$ is an embedding" },
  { lean := "Equational.Horn.Hom.Onto f", m := "IsOnto", tex := "#1\\text{ is onto}", prec := 40, say := "$#1$ is onto" },
  { lean := "Equational.Horn.empty L", m := "noClauses", tex := "\\varnothing_{#1}" },
  { lean := "Equational.Horn.Con T A", m := "relCons", tex := "\\mathrm{Con}_{#1}(#2)" },
  { lean := "Equational.Horn.Con.has d a", m := "conHas", tex := "#2\\in #1", prec := 50, fn := "#1" },
  { lean := "Equational.Horn.Con.quotient d", m := "conQuo", tex := "#0/#1", extra := "A", prec := 70, tight := [1] },
  { lean := "Equational.Horn.Con.q d", m := "conNat", tex := "\\nu_{#1}" },
  { lean := "Equational.Horn.Con.kernel f h", m := "strKer", tex := "\\ker(#1)" },
  { lean := "Equational.Horn.gen T A S", m := "strCg", tex := "\\mathrm{Cg}_{#1}(#3)" },
  { lean := "Equational.Horn.Con.principal T A a", m := "strCgOne", tex := "\\mathrm{Cg}_{#1}(#3)" },
  { lean := "Equational.Horn.Con.CMI d", m := "IsCMI", tex := "#1\\text{ is completely meet irreducible}", prec := 40, say := "$#1$ is completely meet irreducible" },
  { lean := "Equational.Horn.RSI T A", m := "IsRSI", tex := "#2\\text{ is subdirectly irreducible relative to }#1", prec := 40, say := "$#2$ is subdirectly irreducible relative to $#1$" },
  -- Horn: products and classes
  { lean := "Equational.Horn.ClassOf L", m := "strClasses", tex := "\\mathrm{Cls}(#1)", sg := "a class of $#1$-structures", pl := "classes of $#1$-structures" },
  { lean := "Equational.Horn.pi D", m := "strPi", tex := "\\textstyle\\prod #1", prec := 70, tight := [1] },
  { lean := "Equational.Horn.proj D i", m := "strProj", tex := "\\pi_{#2}^{#1}" },
  { lean := "Equational.Horn.ultra U D", m := "ultraOf", tex := "\\textstyle\\prod #2/#1", prec := 70, tight := [1, 2] },
  { lean := "Equational.Horn.𝕊 K", m := "clS", tex := "\\mathbb{S}(#1)" },
  { lean := "Equational.Horn.ℙ K", m := "clP", tex := "\\mathbb{P}(#1)" },
  { lean := "Equational.Horn.ℙᵤ K", m := "clPu", tex := "\\mathbb{P}_{\\mathrm{u}}(#1)" },
  { lean := "Equational.Horn.ℚ K", m := "clQ", tex := "\\mathbb{Q}(#1)" },
  { lean := "Equational.Horn.ℍ K", m := "clH", tex := "\\mathbb{H}(#1)" },
  { lean := "Equational.Horn.𝕍 K", m := "clV", tex := "\\mathbb{V}(#1)" },
  { lean := "Equational.Horn.𝕊𝔻 K", m := "clSD", tex := "\\mathbb{S}_{\\mathrm{D}}(#1)" },
  { lean := "Equational.Horn.Laws K", m := "HclOf", tex := "\\mathrm{Hcl}(#1)" },
  { lean := "Equational.Horn.At K", m := "AtOf", tex := "\\mathrm{At}(#1)" },
  { lean := "Equational.Horn.ModAt T", m := "ModOf", tex := "\\mathrm{Mod}(#1)" },
  -- Pomonoids. `P.le` and the like are fields of a class whose object is written in Lean.
  { lean := "Equational.Horn.Pomonoid X", m := "Pomons", tex := "\\mathrm{Pom}(#1)", sg := "a pomonoid on $#1$", pl := "pomonoids on $#1$" },
  { lean := "Equational.Horn.ResiduatedPomonoid X", m := "ResPomons", tex := "\\mathrm{RPom}(#1)", sg := "a residuated pomonoid on $#1$", pl := "residuated pomonoids on $#1$" },
  { lean := ".le P x y", m := "pomLe", tex := "#2\\le #3", idx := "#2\\le_{#1}#3", prec := 50, on := `Equational.Horn.Pomonoid.le },
  { lean := ".mul P x y", m := "pomMul", tex := "#2#3", idx := "#2\\cdot_{#1}#3", prec := 70, on := `Equational.Horn.Pomonoid.mul },
  { lean := ".unit P", m := "pomOne", tex := "1", idx := "1_{#1}", on := `Equational.Horn.Pomonoid.unit },
  { lean := ".ldiv P x z", m := "pomLd", tex := "#2\\backslash #3", idx := "#2\\mathbin{\\backslash_{#1}}#3", prec := 70, on := `Equational.Horn.ResiduatedPomonoid.ldiv },
  { lean := ".rdiv P z y", m := "pomRd", tex := "#2/#3", idx := "#2\\mathbin{/_{#1}}#3", prec := 70, on := `Equational.Horn.ResiduatedPomonoid.rdiv },
  { lean := "Equational.Horn.Compatible P", m := "Compats", tex := "\\mathrm{Pre}(#1)", sg := "a compatible preorder on $#1$", pl := "compatible preorders on $#1$" },
  { lean := "Equational.Horn.Compatible.r p x y", m := "preLe", tex := "#2\\sqsubseteq_{#1}#3", idx := "#2\\mathrel{#1}#3", prec := 50 },
  { lean := "Equational.Horn.Compatible.eqv p", m := "preEqv", tex := "{\\equiv_{#1}}" },
  { lean := "Equational.Horn.Compatible.cls p x", m := "preCls", tex := "[#2]_{#1}" },
  { lean := "Equational.Horn.Compatible.quotient p", m := "preQuo", tex := "#0/#1", extra := "P", prec := 70, tight := [1] },
  { lean := "Equational.Horn.Compatible.OrderCon P", m := "ordCons", tex := "\\mathrm{Con}_{\\le}(#1)" },
  -- Frames and downsets
  { lean := "Equational.Horn.Frame X", m := "Frames", tex := "\\mathrm{Fra}(#1)", sg := "a frame on $#1$", pl := "frames on $#1$" },
  { lean := ".le F x y", m := "fraLe", tex := "#2\\le #3", idx := "#2\\le_{#1}#3", prec := 50, on := `Equational.Horn.Frame.le },
  { lean := ".unit F", m := "fraOne", tex := "1", idx := "1_{#1}", on := `Equational.Horn.Frame.unit },
  { lean := ".R F x y z", m := "fraR", tex := "#4\\in #2\\circ #3", idx := "#4\\in #2\\circ_{#1}#3", prec := 50, tight := [2, 3], on := `Equational.Horn.Frame.R },
  { lean := "Equational.Horn.Frame.Assoc F", m := "IsAssoc", tex := "#1\\text{ is associative}", prec := 40, say := "$#1$ is associative" },
  { lean := "Equational.Horn.Frame.Down F", m := "Downs", tex := "\\mathcal{D}(#1)" },
  { lean := "Equational.Horn.Frame.Down.mem a x", m := "downMem", tex := "#2\\in #1", prec := 50, fn := "#1" },
  { lean := "Equational.Horn.Frame.Down.sub a b", m := "downSub", tex := "#1\\subseteq #2", prec := 50 },
  { lean := "Equational.Horn.Frame.Down.cap a b", m := "downCap", tex := "#1\\cap #2", prec := 70 },
  { lean := "Equational.Horn.Frame.Down.cup a b", m := "downCup", tex := "#1\\cup #2", prec := 65 },
  { lean := "Equational.Horn.Frame.Down.fusion a b", m := "downMul", tex := "#1\\circ #2", prec := 70 },
  { lean := "Equational.Horn.Frame.Down.leftRes a b", m := "downLd", tex := "#1\\backslash #2", prec := 70 },
  { lean := "Equational.Horn.Frame.Down.rightRes b a", m := "downRd", tex := "#1/#2", prec := 70 },
  { lean := "Equational.Horn.Frame.principal F x", m := "fraDown", tex := "{\\downarrow}#2", idx := "{\\downarrow}_{#1}#2", prec := 90, tight := [2] },
  { lean := "Equational.Horn.Pomonoid.embed P x", m := "pomDown", tex := "{\\downarrow}#2", idx := "{\\downarrow}_{#1}#2", prec := 90, tight := [2] },
  { lean := "Equational.Horn.LatticeRepresentation.point x", m := "latDown", tex := "{\\downarrow}#1", prec := 90, tight := [1] },
  { lean := "Equational.Horn.Frame.Down.hull a", m := "downHull", tex := "#1^{u\\ell}", prec := 90, tight := [1] },
  { lean := "Equational.Horn.Frame.complex F m", m := "complexOf", tex := "#1^{+}", prec := 90, tight := [1] },
  { lean := "Equational.Horn.Frame.base F m", m := "baseOf", tex := "#1^{+}", prec := 90, tight := [1] },
  { lean := "Equational.Horn.Pomonoid.frame P", m := "frameOf", tex := "\\mathrm{Fr}(#1)" },
  { lean := "Equational.Horn.ResiduatedPomonoid.envelope P", m := "envelopeOf", tex := "\\mathrm{Fr}(#1)^{+}", prec := 90 },
  -- the algebra F⁺ and other residuated lattices that are written as objects
  { lean := ".le S x y", m := "rlLe", tex := "#2\\le #3", idx := "#2\\le_{#1}#3", prec := 50, on := `Equational.ResiduatedLattice.le },
  { lean := ".mul S x y", m := "rlMul", tex := "#2#3", idx := "#2\\cdot_{#1}#3", prec := 70, on := `Equational.ResiduatedLattice.mul },
  { lean := ".unit S", m := "rlOne", tex := "1", idx := "1_{#1}", on := `Equational.ResiduatedLattice.unit },
  { lean := ".ldiv S x z", m := "rlLd", tex := "#2\\backslash #3", idx := "#2\\mathbin{\\backslash_{#1}}#3", prec := 70, on := `Equational.ResiduatedLattice.ldiv },
  { lean := ".rdiv S z y", m := "rlRd", tex := "#2/#3", idx := "#2\\mathbin{/_{#1}}#3", prec := 70, on := `Equational.ResiduatedLattice.rdiv },
  { lean := ".meet S x y", m := "rlMeet", tex := "#2\\wedge #3", idx := "#2\\wedge_{#1}#3", prec := 70, on := `Equational.ResiduatedLattice.meet },
  { lean := ".join S x y", m := "rlJoin", tex := "#2\\vee #3", idx := "#2\\vee_{#1}#3", prec := 65, on := `Equational.ResiduatedLattice.join },
  -- the same where Lean finds the structure itself
  { lean := "Equational.ResiduatedLattice.le x y", m := "latLe", tex := "#1\\le #2", prec := 50 },
  { lean := "Equational.ResiduatedLattice.mul x y", m := "latMul", tex := "#1#2", prec := 70 },
  { lean := "Equational.ResiduatedLattice.ldiv x z", m := "latLd", tex := "#1\\backslash #2", prec := 70 },
  { lean := "Equational.ResiduatedLattice.rdiv z y", m := "latRd", tex := "#1/#2", prec := 70 },
  { lean := "Equational.ResiduatedLattice.meet x y", m := "latMeet", tex := "#1\\wedge #2", prec := 70 },
  { lean := "Equational.ResiduatedLattice.join x y", m := "latJoin", tex := "#1\\vee #2", prec := 65 },
  -- Nuclei
  { lean := "Equational.Horn.Nucleus P", m := "Nuclei", tex := "\\mathrm{Nuc}(#1)", sg := "a nucleus on $#1$", pl := "nuclei on $#1$" },
  { lean := "Equational.Horn.Conucleus P", m := "Conuclei", tex := "\\mathrm{Conuc}(#1)", sg := "a conucleus on $#1$", pl := "conuclei on $#1$" },
  { lean := "Equational.Horn.Nucleus.j J x", m := "nucAt", tex := "#1(#2)", tight := [1], fn := "#1" },
  { lean := "Equational.Horn.Nucleus.close J x", m := "nucClose", tex := "#1(#2)", tight := [1], fn := "#1" },
  { lean := "Equational.Horn.Nucleus.Fix J", m := "nucFix", tex := "#0_{#1}", extra := "X" },
  { lean := "Equational.Horn.Nucleus.fixed J", m := "nucAlg", tex := "#0_{#1}", extra := "P" },
  { lean := "Equational.Horn.Conucleus.k K x", m := "conucAt", tex := "#1(#2)", tight := [1], fn := "#1" },
  { lean := "Equational.Horn.Conucleus.Fix K", m := "conucFix", tex := "#0_{#1}", extra := "X" },
  { lean := "Equational.Horn.Conucleus.fixed K", m := "conucAlg", tex := "#0_{#1}", extra := "P" },
  { lean := "Equational.Horn.Frame.Nuclear F m", m := "fraNuclei", tex := "\\mathrm{Nuc}(#1)", sg := "a nucleus on $\\baseOf{#1}{#2}$", pl := "nuclei on $\\baseOf{#1}{#2}$" },
  -- Complete orders and the MacNeille completion. `⋁ {f(x) | p(x)}` and `⋁ᵢ aᵢ` are printed by `bigTex` in Mid.lean.
  { lean := "Equational.CompleteOrder.iSup f", m := "bigSup", tex := "\\textstyle\\bigvee_{i}#1(i)", idx := "\\textstyle\\bigvee #1", prec := 69, tight := [1] },
  { lean := "Equational.CompleteOrder.iInf f", m := "bigInf", tex := "\\textstyle\\bigwedge_{i}#1(i)", idx := "\\textstyle\\bigwedge #1", prec := 69, tight := [1] },
  { lean := "Equational.CompleteOrder.meet x y", m := "ordMeet", tex := "#1\\wedge #2", prec := 70 },
  { lean := "Equational.CompleteOrder.join x y", m := "ordJoin", tex := "#1\\vee #2", prec := 65 },
  { lean := "Equational.CompleteOrder.top", m := "ordTop", tex := "\\top" },
  { lean := "Equational.CompleteOrder.bot", m := "ordBot", tex := "\\bot" },
  { lean := "⊤", m := "signTop", tex := "\\top" },
  { lean := "⊥", m := "signBot", tex := "\\bot" },
  { lean := "Equational.Horn.MacNeille.Cut P", m := "Cuts", tex := "\\mathrm{DM}(#1)" },
  { lean := "Equational.Horn.MacNeille.completion P", m := "cutAlg", tex := "\\mathbf{DM}(#1)" },
  { lean := "Equational.Horn.MacNeille.eta P x", m := "cutEta", tex := "\\eta(#2)", fn := "\\eta" },
  -- Polarities and residuated frames
  { lean := "Equational.Horn.Polarity X Y", m := "Polars", tex := "\\mathrm{Pol}(#1,#2)", sg := "a polarity between $#1$ and $#2$", pl := "polarities between $#1$ and $#2$" },
  { lean := "Equational.Horn.Polarity.inc R x y", m := "polInc", tex := "#2\\mathrel{#1}#3", idx := "#2\\mathrel{N}#3", prec := 50 },
  { lean := "Equational.Horn.Polarity.upper R a y", m := "polUp", tex := "#3\\in #2^{\\triangleright}", fn := "#2^{\\triangleright}", prec := 50, tight := [2] },
  { lean := "Equational.Horn.Polarity.lower R b x", m := "polDown", tex := "#3\\in #2^{\\triangleleft}", fn := "#2^{\\triangleleft}", prec := 50, tight := [2] },
  { lean := "Equational.Horn.Polarity.cl R a x", m := "polCl", tex := "#3\\in #2^{\\triangleright\\triangleleft}", fn := "#2^{\\triangleright\\triangleleft}", prec := 50, tight := [2] },
  { lean := "Equational.Horn.Polarity.span R a", m := "polSpan", tex := "#2^{\\triangleright\\triangleleft}", prec := 90, tight := [2] },
  { lean := "Equational.Horn.Polarity.row R x", m := "polRow", tex := "#2^{\\triangleright\\triangleleft}", prec := 90, tight := [2] },
  { lean := "Equational.Horn.Polarity.column R y", m := "polCol", tex := "#2^{\\triangleleft}", prec := 90, tight := [2] },
  { lean := "Equational.Horn.Polarity.Concept R", m := "Galois", tex := "\\mathcal{G}(#1)" },
  { lean := "Equational.Horn.Polarity.Concept.mem c x", m := "galMem", tex := "#2\\in #1", prec := 50, fn := "#1" },
  { lean := "Equational.Horn.ResFrame F Y", m := "ResFrames", tex := "\\mathrm{RFr}(#1,#2)", sg := "a residuated frame on $#1$ and $#2$", pl := "residuated frames on $#1$ and $#2$" },
  { lean := "Equational.Horn.ResFrame.toPolarity D", m := "rfPol", tex := "#1" },
  { lean := "Equational.Horn.ResFrame.left D x y", m := "rfLeft", tex := "#2\\mathbin{\\backslash\\mkern-5mu\\backslash}#3", prec := 70 },
  { lean := "Equational.Horn.ResFrame.right D y x", m := "rfRight", tex := "#2\\mathbin{/\\mkern-5mu/}#3", prec := 70 },
  { lean := "Equational.Horn.ResFrame.hull D a", m := "rfHull", tex := "\\gamma_{#1}(#2)", fn := "\\gamma_{#1}" },
  { lean := "Equational.Horn.ResFrame.nucleus D", m := "rfNuc", tex := "\\gamma_{#1}" },
  { lean := "Equational.Horn.ResFrame.algebra D", m := "rfAlg", tex := "#1^{+}", prec := 90, tight := [1] },
  -- Canonical extension
  { lean := "Equational.Horn.Bounded X", m := "Boundeds", tex := "\\mathrm{BLat}(#1)", sg := "a bounded lattice on $#1$", pl := "bounded lattices on $#1$" },
  { lean := "Equational.Horn.Bounded.le B x y", m := "blLe", tex := "#2\\le #3", idx := "#2\\le_{#1}#3", prec := 50 },
  { lean := "Equational.Horn.Bounded.meet B x y", m := "blMeet", tex := "#2\\wedge #3", idx := "#2\\wedge_{#1}#3", prec := 70 },
  { lean := "Equational.Horn.Bounded.join B x y", m := "blJoin", tex := "#2\\vee #3", idx := "#2\\vee_{#1}#3", prec := 65 },
  { lean := "Equational.Horn.Bounded.top B", m := "blTop", tex := "\\top", idx := "\\top_{#1}" },
  { lean := "Equational.Horn.Bounded.bot B", m := "blBot", tex := "\\bot", idx := "\\bot_{#1}" },
  { lean := "Equational.Horn.Bounded.Filter B", m := "Filters", tex := "\\mathrm{Fi}(#1)" },
  { lean := "Equational.Horn.Bounded.Ideal B", m := "Ideals", tex := "\\mathrm{Id}(#1)" },
  { lean := "Equational.Horn.Bounded.Filter.has f x", m := "filHas", tex := "#2\\in #1", prec := 50, fn := "#1" },
  { lean := "Equational.Horn.Bounded.Ideal.has i x", m := "idlHas", tex := "#2\\in #1", prec := 50, fn := "#1" },
  { lean := "Equational.Horn.Bounded.principalF B x", m := "upFil", tex := "{\\uparrow}#2", prec := 90, tight := [2] },
  { lean := "Equational.Horn.Bounded.principalI B x", m := "downIdl", tex := "{\\downarrow}#2", prec := 90, tight := [2] },
  { lean := "Equational.Horn.Bounded.GenF B s x", m := "inGenF", tex := "#3\\in\\mathrm{Fg}(#2)", prec := 50, fn := "\\mathrm{Fg}(#2)" },
  { lean := "Equational.Horn.Bounded.GenI B s x", m := "inGenI", tex := "#3\\in\\mathrm{Ig}(#2)", prec := 50, fn := "\\mathrm{Ig}(#2)" },
  { lean := "Equational.Horn.Bounded.genF B s", m := "genFil", tex := "\\mathrm{Fg}(#2)" },
  { lean := "Equational.Horn.Bounded.genI B s", m := "genIdl", tex := "\\mathrm{Ig}(#2)" },
  { lean := "Equational.Horn.Bounded.pol B", m := "meets", tex := "{\\pitchfork}" },
  { lean := "Equational.Horn.Bounded.Canonical B", m := "canExt", tex := "#1^{\\delta}", prec := 90, tight := [1] },
  { lean := "Equational.Horn.Bounded.eta B x", m := "canEta", tex := "\\eta(#2)", fn := "\\eta" },
  { lean := "Equational.Horn.Bounded.inf B s", m := "canInf", tex := "\\textstyle\\bigwedge\\eta[#2]", prec := 69 },
  { lean := "Equational.Horn.Bounded.sup B s", m := "canSup", tex := "\\textstyle\\bigvee\\eta[#2]", prec := 69 },
  { lean := "Equational.Horn.Bounded.sigma f u", m := "sigmaExt", tex := "#1^{\\sigma}(#2)", tight := [1], fn := "#1^{\\sigma}" },
  { lean := "Equational.Horn.Bounded.piExt f u", m := "piExtn", tex := "#1^{\\pi}(#2)", tight := [1], fn := "#1^{\\pi}" },
  -- Bounded morphisms
  { lean := "Equational.Horn.Frame.BoundedMap F G", m := "bddMaps", tex := "\\mathrm{Bdd}(#1,#2)", mapSg := "a bounded morphism", mapPl := "bounded morphisms" },
  { lean := "Equational.Horn.Frame.BoundedMap.f p x", m := "bddAt", tex := "#1(#2)", tight := [1], fn := "#1" },
  { lean := "Equational.Horn.Frame.BoundedMap.pull p a", m := "bddPull", tex := "#1^{-1}(#2)", tight := [1], fn := "#1^{-1}" },
  { lean := "Equational.Horn.Frame.BoundedMap.comp p q", m := "bddThen", tex := "#2\\circ #1", prec := 90, tight := [1, 2] },
  { lean := "Equational.Horn.Frame.BoundedMap.identity F", m := "bddId", tex := "\\mathrm{id}_{#1}" },
  { lean := "Equational.Horn.Frame.Discrete F", m := "IsDiscr", tex := "#1\\text{ is discrete}", prec := 40, say := "$#1$ is discrete" },
  { lean := "Equational.Horn.Frame.Discrete.Morphism.map m a", m := "morAt", tex := "#1(#2)", tight := [1], fn := "#1" },
  -- Words for clauses and theories, accepted on December 28
  { lean := "Equational.Horn.Clause L", m := "hornClauses", tex := "\\mathrm{HCl}(#1)", sg := "a Horn clause over $#1$", pl := "Horn clauses over $#1$" },
  { lean := "Equational.Horn.Theory L", m := "hornTheories", tex := "\\mathcal{P}(\\mathrm{HCl}(#1))", sg := "a set of Horn clauses over $#1$", pl := "sets of Horn clauses over $#1$" },
  { lean := "Equational.Horn.Atom L n", m := "atomForms", tex := "\\mathrm{At}_{#1}(#2)", sg := "an atomic formula over $#1$ in $#2$ variables", pl := "atomic formulas over $#1$ in $#2$ variables" },
  { lean := "Equational.Horn.Atomic L", m := "atomSets", tex := "\\mathcal{P}(\\mathrm{At}_{#1})", sg := "a set of atomic formulas over $#1$", pl := "sets of atomic formulas over $#1$" },
  { lean := "Equational.Horn.Denial L", m := "denials", tex := "\\mathrm{Den}(#1)", sg := "a denial over $#1$", pl := "denials over $#1$" },
  { lean := "Equational.Horn.Universal L", m := "univTheories", tex := "\\mathrm{UHT}(#1)", sg := "a universal Horn theory over $#1$", pl := "universal Horn theories over $#1$" },
  { lean := "Equational.Horn.Universal.positive U", m := "univPos", tex := "#1^{+}", prec := 90, tight := [1] },
  { lean := "Equational.Horn.Universal.forbidden U d", m := "univNeg", tex := "#2\\in #1^{-}", fn := "#1^{-}", prec := 50, tight := [1] },
  { lean := "Equational.Horn.Clause.n c", m := "clauseVars", tex := "n_{#1}" },
  { lean := "Equational.Horn.Denial.n d", m := "denialVars", tex := "n_{#1}" },
  { lean := "Equational.Horn.Proof T A P a", m := "factProof", tex := "#3\\vdash_{#1,#2}#4", prec := 50 },
  { lean := "Equational.Horn.Fires T A P", m := "closedUnder", tex := "#3\\text{ is closed under }#1", prec := 40, say := "$#3$ is closed under $#1$ in $#2$" },
  { lean := "Equational.Horn.Inconsistent U l", m := "inconsWith", tex := "#2\\text{ is inconsistent with }#1", prec := 40, say := "$#2$ is inconsistent with $#1$" },
  { lean := "Equational.Horn.terms L n", m := "termStr", tex := "\\mathbf{T}_{#1}(#2)" },
  { lean := "Equational.Horn.Atomic.raw L X", m := "termStrOn", tex := "\\mathbf{T}_{#1}(#2)" },
  { lean := "Equational.Horn.instanceOf a", m := "asFact", tex := "#1" },
  { lean := "Equational.Horn.hypotheses l b", m := "amongHyps", tex := "#2\\in #1", fn := "#1", prec := 50 },
  { lean := "Equational.Horn.interpret ρ", m := "termHom", tex := "\\hat{#1}" },
  { lean := "Equational.Horn.Atomic.send ρ", m := "termHomOn", tex := "\\hat{#1}" },
  { lean := "Equational.Horn.Atomic.common K A", m := "commonFacts", tex := "\\theta_{#1}(#2)" },
  { lean := "Equational.TermOn.encode e t", m := "renamed", tex := "#2[#1]", tight := [2] },
  { lean := "Equational.Horn.universalLaws K", m := "univLaws", tex := "\\mathrm{UH}(#1)" },
  { lean := "Equational.Horn.Pomonoid.theory", m := "pomTheory", tex := "\\mathrm{Th}(\\mathrm{Pom})" },
  { lean := "Equational.Horn.Pomonoid.Rel.le", m := "pomRelLe", tex := "{\\le}" },
  -- Signatures and structures
  { lean := "Equational.Horn.Signature.Func L n", m := "funSyms", tex := "\\mathrm{Fun}_{#2}(#1)", fn := "\\mathrm{Fun}(#1)", sg := "a function symbol of $#1$ of arity $#2$", pl := "function symbols of $#1$ of arity $#2$" },
  { lean := "Equational.Horn.Signature.Rel L n", m := "relSyms", tex := "\\mathrm{Rel}_{#2}(#1)", fn := "\\mathrm{Rel}(#1)", sg := "a relation symbol of $#1$ of arity $#2$", pl := "relation symbols of $#1$ of arity $#2$" },
  { lean := "Equational.Horn.Obj.ops A", m := "strOps", tex := "#1" },
  { lean := "Equational.TermOn.ops", m := "termOps", tex := "\\mathrm{ops}" },
  { lean := "Equational.Horn.algebraic S", m := "algSig", tex := "#1" },
  { lean := "Equational.Horn.ofAlgebra D", m := "algStr", tex := "#1" },
  { lean := "Equational.Horn.induced A P k", m := "strRestr", tex := "#1{\\upharpoonright}#2", prec := 90, tight := [1, 2] },
  { lean := "Equational.Horn.inclusion P k", m := "strIncl", tex := "\\iota_{#1}" },
  { lean := "Equational.Horn.Hom.Strong f", m := "reflRel", tex := "#1\\text{ reflects relations}", prec := 40, say := "$#1$ reflects relations" },
  { lean := "Equational.Horn.Hom.Reflects f", m := "reflFacts", tex := "#1\\text{ reflects facts}", prec := 40, say := "$#1$ reflects facts" },
  { lean := "Equational.Horn.lift f", m := "strLift", tex := "\\langle #1_{i}\\rangle", idx := "\\langle #1\\rangle", tight := [1] },
  { lean := "Equational.Horn.Con.eqPart c", m := "eqPartOf", tex := "{\\approx_{#1}}" },
  { lean := "Equational.Horn.Con.lift c f h", m := "strQuoLift", tex := "\\bar{#2}" },
  { lean := "Equational.Horn.Con.first f b", m := "firstIso", tex := "\\bar{#1}" },
  { lean := "Equational.Horn.points T A", m := "rsiModel", tex := "#2\\in\\mathrm{RSI}(#1)", fn := "\\mathrm{RSI}(#1)", prec := 50 },
  { lean := "Equational.Horn.Subdirect f", m := "subdirEmb", tex := "#1\\text{ is a subdirect embedding}", prec := 40, say := "$#1$ is a subdirect embedding" },
  { lean := "Equational.Horn.Separates K A", m := "sepClass", tex := "#1\\text{ separates }#2", prec := 40, say := "$#1$ separates $#2$" },
  { lean := "Equational.Ultra I", m := "ultraOn", tex := "\\mathrm{Uf}(#1)", sg := "an ultrafilter on $#1$", pl := "ultrafilters on $#1$" },
  { lean := "Equational.IndexFilter.mem U s", m := "inFilter", tex := "#2\\in #1", prec := 50 },
  { lean := "Equational.Horn.agreement U D", m := "agreeCon", tex := "\\theta_{#1}" },
  { lean := "Equational.Horn.large U D a", m := "agreeOn", tex := "#3\\in\\theta_{#1}", fn := "\\theta_{#1}", prec := 50 },
  { lean := "Equational.Horn.nonemptyProducts K", m := "clPne", tex := "\\mathbb{P}^{+}(#1)" },
  { lean := "Equational.Horn.Finite.Same A B", m := "strIso", tex := "#1\\cong #2", prec := 50, tight := [1, 2] },
  -- Ordered structures: maps between the kinds of structure, orders as sets of their own
  { lean := "Equational.Horn.Pomonoid.toObj P", m := "pomStr", tex := "#1" },
  { lean := "Equational.Horn.ResiduatedPomonoid.toObj P", m := "resPomStr", tex := "#1" },
  { lean := "Equational.Horn.Pomonoid.ofObj M m", m := "strPom", tex := "#1", idx := "#1\\text{, read as a pomonoid}" },
  { lean := ".toPomonoid P", m := "resToPom", tex := "#1", on := `Equational.Horn.ResiduatedPomonoid.toPomonoid },
  { lean := "Equational.Horn.orderedReduct X", m := "ordRed", tex := "#1" },
  { lean := "@Equational.Horn.orderedReduct _ S", m := "ordRedOf", tex := "#1", idx := "#1\\text{, read as a residuated pomonoid}" },
  { lean := "Equational.Horn.Compatible.projection p", m := "preNat", tex := "\\nu_{#1}" },
  { lean := "Equational.Horn.Compatible.toCon p", m := "preToCon", tex := "\\theta_{#1}" },
  { lean := "Equational.Horn.Compatible.ofCon d", m := "conToPre", tex := "{\\sqsubseteq_{#1}}" },
  { lean := "Equational.Horn.Compatible.target d", m := "conPom", tex := "#0/#1", extra := "P", prec := 70, tight := [1] },
  { lean := "Equational.Horn.ResiduatedPomonoid.principalHom P", m := "downHom", tex := "{\\downarrow}" },
  { lean := "LE X", m := "relLE", tex := "\\mathrm{Rel}(#1)", sg := "a relation $\\le$ on $#1$", inst := "$\\le$ be a relation on $#1$" },
  { lean := "Equational.CompleteOrder X", m := "complOrd", tex := "\\mathrm{CL}(#1)", sg := "a complete lattice order on $#1$", inst := "the relation $\\le$ on $#1$ be a complete lattice order" },
  { lean := "Equational.ResiduatedLattice X", m := "resLats", tex := "\\mathrm{RL}(#1)", sg := "a residuated lattice on $#1$", pl := "residuated lattices on $#1$", inst := "$#1$ be a residuated lattice" },
  { lean := "Equational.CompleteOrder.infimum P", m := "infAll", tex := "\\textstyle\\bigwedge #1", prec := 69, tight := [1] },
  { lean := "@Equational.ResiduatedLattice.Hom _ _ S T", m := "rlHoms", tex := "\\mathrm{Hom}(#1,#2)", mapSg := "a homomorphism of residuated lattices", mapPl := "homomorphisms of residuated lattices" },
  { lean := "Equational.ResiduatedLattice.Hom.mk f a b c d e g", m := "rlHomMk", tex := "\\langle #1,#2,#3,#4,#5,#6,#7\\rangle" },
  { lean := "Equational.Horn.CompleteRL.make M e", m := "withOrder", tex := "(#1,\\wedge,\\vee)" },
  { lean := "Equational.Horn.Frame.cutLE J", m := "cutOrd", tex := "{\\subseteq_{#1}}" },
  { lean := "Equational.Horn.Frame.cuts J", m := "cutLat", tex := "(\\mathcal{D}(#0)_{#1},\\subseteq)", extra := "F" },
  { lean := "Equational.Horn.Frame.inter J s", m := "cutMeet", tex := "\\textstyle\\bigcap #2", prec := 69, tight := [2] },
  { lean := "Equational.Horn.Frame.closedAlgebra J", m := "closedAlg", tex := "(#0^{+})_{#1}", extra := "F" },
  { lean := "Equational.Horn.MacNeille.closure P", m := "cutNuc", tex := "\\gamma_{#1}" },
  { lean := "Equational.Horn.MacNeille.embedding X", m := "cutEmb", tex := "\\eta" },
  { lean := "Equational.Horn.ResFrame.toConcept D a", m := "toGal", tex := "\\varphi_{#1}(#2)" },
  { lean := "Equational.Horn.ResFrame.ofConcept D a", m := "ofGal", tex := "\\varphi_{#1}^{-1}(#2)" },
  { lean := "Equational.Horn.ResFrame.orderFrame P", m := "ordFrame", tex := "(#1,\\le)" },
  { lean := "Equational.Horn.Bounded.Box u", m := "boxes", tex := "\\mathrm{Box}(#1)", sg := "a box around $#1$", pl := "boxes around $#1$" },
  { lean := "Equational.Horn.Bounded.Box.f b k", m := "boxFil", tex := "f^{#1}_{#2}" },
  { lean := "Equational.Horn.Bounded.Box.i b k", m := "boxIdl", tex := "i^{#1}_{#2}" },
  { lean := "Equational.Horn.Bounded.Box.points b", m := "boxPts", tex := "\\textstyle\\prod_{k}(f^{#1}_{k}\\cap i^{#1}_{k})", prec := 70 },
  { lean := "Equational.Horn.Frame.Discrete.set d s", m := "asDown", tex := "#2" },
  { lean := "Equational.Horn.Frame.Discrete.Morphism d e", m := "discrMors", tex := "\\mathrm{Mor}(#1,#2)", sg := "a morphism of the discrete frames of $#1$ and $#2$", pl := "morphisms of the discrete frames of $#1$ and $#2$" },
  { lean := "Equational.Horn.Frame.Discrete.inverseImage d e p", m := "discrInv", tex := "#3^{-1}", prec := 90, tight := [3] },
  { lean := "Equational.Horn.Frame.BoundedMap.algebraHom p a b", m := "bddHom", tex := "#1^{-1}", prec := 90, tight := [1] },
  -- Quasi-identities, class operators, subdirect products: the notation of Horn, for algebras
  { lean := "Equational.Quasi.Clause S", m := "quasiIds", tex := "\\mathrm{Qid}_{#1}", sg := "a quasi-identity over $#1$", pl := "quasi-identities over $#1$" },
  { lean := "Equational.Quasi.Clause.assumptions c", m := "quasiPrem", tex := "\\mathrm{prem}(#1)" },
  { lean := "Equational.Quasi.Clause.goal c", m := "quasiGoal", tex := "\\mathrm{goal}(#1)" },
  { lean := "Equational.Quasi.Clause.n c", m := "quasiVars", tex := "n_{#1}" },
  { lean := "Equational.Quasi.Eqn S n", m := "eqnsIn", tex := "\\mathrm{Eq}_{#1}(#2)", sg := "an equation over $#1$ in $#2$ variables", pl := "equations over $#1$ in $#2$ variables" },
  { lean := "Equational.Quasi.Sat A r e", m := "eqnTrue", tex := "#1\\models #3[#2]", prec := 50, tight := [3] },
  { lean := "Equational.Quasi.Holds A c", m := "quasiHolds", tex := "#1\\models #2", prec := 50 },
  { lean := "Equational.Quasi.ModelsOf T A", m := "quasiModel", tex := "#2\\models #1", fn := "\\mathrm{Mod}(#1)", prec := 50 },
  { lean := "Equational.Quasi.Laws K", m := "quasiLaws", tex := "\\mathrm{Qid}(#1)" },
  { lean := "Equational.Quasi.ℚ K", m := "quasiQ", tex := "\\mathbb{Q}(#1)" },
  { lean := "Equational.Quasi.Derivable T c", m := "quasiProves", tex := "#1\\vdash #2", prec := 50 },
  { lean := "Equational.Quasi.Proof T A R x y", m := "pairProof", tex := "#3\\vdash_{#1,#2}#4\\approx #5", prec := 50 },
  { lean := "Equational.Quasi.Fires T A R", m := "relClosed", tex := "#3\\text{ is closed under }#1", prec := 40, say := "the relation $#3$ is closed under $#1$ in $#2$" },
  { lean := "Equational.Quasi.syntaxAlg S n", m := "termAlgIn", tex := "\\mathbf{T}_{#1}(#2)" },
  { lean := "Equational.Quasi.inst t", m := "asTermEl", tex := "#1" },
  { lean := "Equational.Quasi.hyp c p q", m := "pairPrem", tex := "#2\\approx #3\\in\\mathrm{prem}(#1)", fn := "\\mathrm{prem}(#1)", prec := 50 },
  { lean := "Equational.Quasi.valAt A ρ t", m := "valueAt", tex := "#3^{#1}(#2)", tight := [3] },
  { lean := "Equational.Quasi.Rel T A", m := "quasiCons", tex := "\\mathrm{Con}_{#1}(#2)" },
  { lean := "Equational.Quasi.Rel.gen T A R", m := "quasiCg", tex := "\\mathrm{Cg}_{#1}(#3)" },
  { lean := "Equational.Quasi.Rel.kernel f h", m := "quasiKer", tex := "\\ker(#1)" },
  { lean := "Equational.Quasi.Rel.CMI d", m := "quasiCMI", tex := "#1\\text{ is completely meet irreducible}", prec := 40, say := "the relative congruence $#1$ is completely meet irreducible" },
  { lean := "Equational.Quasi.factor A d", m := "algQuo", tex := "#1/#2", prec := 70, tight := [1, 2] },
  { lean := "Equational.Quasi.RSI T A", m := "quasiRSI", tex := "#2\\text{ is subdirectly irreducible relative to }#1", prec := 40, say := "the algebra $#2$ is subdirectly irreducible relative to $#1$" },
  { lean := "Equational.Quasi.points T A", m := "quasiRSIin", tex := "#2\\in\\mathrm{RSI}(#1)", fn := "\\mathrm{RSI}(#1)", prec := 50 },
  { lean := "Equational.Congruence.CMI θ", m := "congCMI", tex := "#1\\text{ is completely meet irreducible}", prec := 40, say := "the congruence $#1$ is completely meet irreducible" },
  { lean := "Equational.Congruence.principal a x y", m := "CgPair", tex := "\\mathrm{Cg}^{#1}(#2,#3)" },
  { lean := "Equational.Birkhoff.H K", m := "opH", tex := "\\mathrm{H}(#1)" },
  { lean := "Equational.Birkhoff.Sub K", m := "opSub", tex := "\\mathrm{S}(#1)" },
  { lean := "Equational.Birkhoff.P K", m := "opP", tex := "\\mathrm{P}(#1)" },
  { lean := "Equational.Birkhoff.ℍ K", m := "opHH", tex := "\\mathbb{H}(#1)" },
  { lean := "Equational.Birkhoff.𝕊 K", m := "opSS", tex := "\\mathbb{S}(#1)" },
  { lean := "Equational.Birkhoff.ℙ K", m := "opPP", tex := "\\mathbb{P}(#1)" },
  { lean := "Equational.Birkhoff.ℙᵤ K", m := "opPu", tex := "\\mathbb{P}_{\\mathrm{u}}(#1)" },
  { lean := "Equational.Birkhoff.𝕊𝔻 K", m := "opSD", tex := "\\mathbb{S}_{\\mathrm{D}}(#1)" },
  { lean := "Equational.Birkhoff.Mod T A", m := "eqModel", tex := "#2\\models #1", fn := "\\mathrm{Mod}(#1)", prec := 50 },
  { lean := "Equational.Birkhoff.Separates K A", m := "algSep", tex := "#1\\text{ separates }#2", prec := 40, say := "the class $#1$ separates $#2$" },
  { lean := "Equational.Algebra.Subdirect e", m := "algSubEmb", tex := "#1\\text{ is a subdirect embedding}", prec := 40, say := "the homomorphism $#1$ is a subdirect embedding" },
  { lean := "Equational.Ultra.product U B", m := "algUltra", tex := "\\textstyle\\prod #2/#1", prec := 70, tight := [1, 2] },
  { lean := "Equational.Ultra.agreement U B", m := "algAgree", tex := "\\theta_{#1}" }]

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
  -- the signs ∧ and ∨ belong to elements; between statements the page has the words "and" and "or"
  { lean := "∨", tex := "\\leanor", prec := 30, right := true, also := ["\\lor"] },
  { lean := "∧", tex := "\\leanand", prec := 35, right := true, also := ["\\land"] },
  { lean := "⊓", tex := "\\wedge", prec := 70 }, { lean := "⊔", tex := "\\vee", prec := 65 },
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
/-- the row of a macro name in any of its forms, `m`, `mAt`, `mFn` -/
def rowOf (n : String) : Option Row := rows.find? fun r => r.m == n || (r.idx != "" && r.m ++ "At" == n) || (r.fn != "" && r.m ++ "Fn" == n)
def Row.macros (r : Row) : List String := r.m :: (if r.idx == "" then [] else [r.m ++ "At"]) ++ (if r.fn == "" then [] else [r.m ++ "Fn"])
/-- rows whose second form has a rule of its own, not the one for naming a structure -/
def ownRule : List String := ["polInc", "preLe", "strLift"] ++ readAs
where
  /-- the same set read as another kind of structure; the page says so only where this is the whole definition -/
  readAs : List String := ["strPom", "ordRedOf"]
/-- signs of the operations of an ordered algebra or frame, by the name of the field -/
def fieldSigns : List (String × String) :=
  [("le", "\\le"), ("mul", "\\cdot"), ("ldiv", "\\backslash"), ("rdiv", "/"), ("meet", "\\wedge"), ("join", "\\vee"),
   ("unit", "1"), ("top", "\\top"), ("bot", "\\bot")]
/-- the types whose fields get these signs in a definition -/
def signedTypes : List String := ["Pomons", "ResPomons", "Frames", "resLats", "Boundeds"]
/-- a row that shows only one of its arguments -/
def Row.bare (r : Row) : Bool := r.tex.length == 2 && r.tex.startsWith "#"
/-- `⋁` and `⋀`: the row and the sign -/
def bigs : List (String × String) := [("bigSup", "\\bigvee"), ("bigInf", "\\bigwedge")]

-- two rows never share a macro
#guard (rows.flatMap Row.macros ++ bigs.flatMap fun (m, _) => [m ++ "Fam", m ++ "Set"]).eraseDups.length == (rows.flatMap Row.macros).length + 4

end TwoWay
