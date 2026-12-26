import Mathlib.Tactic.Translate.ToDual
import Mathlib.Tactic.Lemma
import Write
/-! # Lean → middle form: reads the compiled declarations and the source of a file. -/
open Lean Meta Elab Command

namespace TwoWay

/-! ## Expressions -/

structure Ctx where
  /-- sets: free variable, letter -/
  cars : List (FVarId × String) := []
  /-- structures named in the statement (`A B : SemilatticeSup L`) -/
  strs : List (FVarId × String) := []
  /-- names chosen for variables without a name in the source -/
  ren : List (FVarId × String) := []
abbrev X := ReaderT Ctx MetaM

def nameOf (f : FVarId) : X String := do
  if let some n := (← read).ren.lookup f then return n
  let n ← f.getUserName
  if n.hasMacroScopes then throwError "a variable without a name"
  return n.toString
def carOf (f : FVarId) : X String := do
  let some l := (← read).cars.lookup f | throwError "no words for the set {mkFVar f}"
  return l
def subOf (inst : Expr) : X (Option String) := do
  return (← read).strs.findSome? fun (f, n) => if inst.containsFVar f then some n else none
/-- the arguments written in the source -/
def explicitArgs (f : Expr) (args : Array Expr) : MetaM (List Expr) := do
  let info ← getFunInfoNArgs f args.size
  return (args.toList.zip info.paramInfo.toList).filterMap fun (a, i) => if i.binderInfo == .default then some a else none

partial def fm (e : Expr) : X Fm := do
  let e := (← instantiateMVars e).headBeta
  let bin (op : String) (inst : Option Expr) (a b : Expr) : X Fm := do
    return .bin op (← match inst with | some i => subOf i | none => pure none) (← fm a) (← fm b)
  let more (n : Nat) (args : Array Expr) : X Fm := do
    return .app (← fm (mkAppN e.getAppFn (args.extract 0 n))) (← (args.toList.drop n).mapM fm)
  if let .lam n t b _ := e then
    if n.hasMacroScopes then throwError "a function whose variable has no name"
    return ← withLocalDeclD n t fun x => do
      let b ← fm (b.instantiate1 x)
      if let .fvar f := t then if let some l := (← read).cars.lookup f then if indexLetters.contains l then return .fam n.toString l b
      return .lam n.toString b
  if let .proj ``Prod i p := e then return .ap (if i == 0 then "fst" else "snd") [← fm p]
  match e.getAppFnArgs with
  | (``LE.le, #[_, i, a, b]) => bin "≤" i a b
  | (``LT.lt, #[_, i, a, b]) => bin "<" i a b
  | (``GE.ge, #[_, i, a, b]) => bin "≥" i a b
  | (``GT.gt, #[_, i, a, b]) => bin ">" i a b
  | (``Max.max, #[_, i, a, b]) => bin "⊔" i a b
  | (``Min.min, #[_, i, a, b]) => bin "⊓" i a b
  | (``Max.max, #[_, _]) => return .opn "⊔"
  | (``Min.min, #[_, _]) => return .opn "⊓"
  | (``HMul.hMul, #[_, _, _, _, a, b]) => bin "*" none a b
  | (``Membership.mem, #[_, _, _, s, a]) => bin "∈" none a s
  | (``Eq, #[_, a, b]) => bin "=" none a b
  | (``Ne, #[_, a, b]) => bin "≠" none a b
  | (``And, #[a, b]) => bin "∧" none a b
  | (``Or, #[a, b]) => bin "∨" none a b
  | (``Not, #[p]) => match ← fm p with
    | .bin op s l r => if ((symL op).map (·.neg)).getD "" == "" then throwError "no words for the negation of {p}" else return .nrel op s l r
    | _ => throwError "no words for the negation of {p}"
  | (``ite, #[_, p, _, a, b]) => return .ite (← fm p) (← fm a) (← fm b)
  | (``Prod.fst, #[_, _, p]) => return .ap "fst" [← fm p]
  | (``Prod.snd, #[_, _, p]) => return .ap "snd" [← fm p]
  | (``Prod.mk, #[_, _, a, b]) => return .pair (← fm a) (← fm b)
  | (``OfNat.ofNat, #[_, .lit (.natVal n), _]) =>
    if constants.any (·.2.1 == toString n) then return .con (toString n) else throwError "no words for the number {n}"
  | (`DFunLike.coe, args) =>
    if args.size < 6 then throwError "no words for {e}"
    if args.size > 6 then return ← more 6 args
    let g := args[4]!; let x := args[5]!
    if let .fvar f := g then return .app (.v (← nameOf f)) [← fm x]
    if let .const n _ := g.getAppFn then if let some (t, _) := functions.find? (fun (_, m, c) => c && m == n) then return .ap t [← fm x]
    throwError "no words for the map {g}"
  | (n, args) =>
    if let .fvar f := e.getAppFn then
      let nm ← nameOf f
      if args.isEmpty then return .v nm
      let as ← args.toList.mapM fm
      return if (nm.toList.filter Char.isAlpha).length > 1 then .ap nm as else .app (.v nm) as
    for (f, c, s) in opFields do
      if n == c ++ f.toName && s.isNone then
        if args.size == 4 then return .ap f [← fm args[2]!, ← fm args[3]!]
        if args.size > 4 then return ← more 4 args
    if (n == ``Max.max || n == ``Min.min) && args.size > 4 then return ← more 4 args
    if let some (t, _) := functions.find? (fun (_, m, c) => !c && m == n) then
      return .ap t (← (← explicitArgs e.getAppFn args).mapM fm)
    throwError "no words for {e}"

partial def tp (e : Expr) : X Tp := do
  let e ← instantiateMVars e
  match e with
  | .fvar f => return .car (← carOf f)
  | .app (.fvar f) (.fvar i) => return .mem (← carOf f) (← nameOf i)
  | .forallE n a b _ =>
    if b.hasLooseBVars then
      let .fvar idx := a | throwError "no words for the set {e}"
      match b with
      | .app (.fvar f) (.bvar 0) => return .pi n.eraseMacroScopes.toString (← carOf idx) (← carOf f)
      | _ => throwError "no words for the set {e}"
    if b.isProp then return .pred 1 (← tp a)
    if let .forallE _ a' b' _ := b then
      if a' == a then
        if b'.isProp then return .pred 2 (← tp a)
        if b' == a then return .binop (← tp a)
    return .fn (← tp a) (← tp b)
  | _ =>
  match e.getAppFnArgs with
  | (`OrderDual, #[a]) => return .dual (← tp a)
  | (``Prod, #[a, b]) => return .prod (← tp a) (← tp b)
  | (``Subtype, #[a, p]) => match p with
    | .fvar f => return .subP (← tp a) (← nameOf f)
    | .lam n _ b _ => let t ← tp a; withLocalDeclD n a fun x => do return .sub n.toString t (← fm (b.instantiate1 x))
    | _ => throwError "no words for the set {e}"
  | (``ULift, #[a]) => match e.getAppFn with
    | .const _ [.param u, _] => return .ulift u.toString (← tp a)
    | _ => throwError "no words for the set {e}"
  | (`Set, #[a]) => return .set (← tp a)
  | (`Equiv, #[a, b]) => return .equiv (← tp a) (← tp b)
  | (k, args) =>
    if let some (_, t, _) := sets.find? (·.2.2 == k) then if args.isEmpty then return .const t
    if (homs.lookup k).isSome && args.size ≥ 2 then return .hom k (← tp args[0]!) (← tp args[1]!)
    if (parts.lookup k).isSome && args.size ≥ 1 then return .part k (← tp args[0]!)
    if (nouns.lookup k).isSome && args.size == 1 then
      if let .car l ← tp args[0]! then return .str k l
    throwError "no words for the set {e}"

/-- The variables of a "for all": several of one set, or several of one subset. -/
def quant (xs : Array Expr) : X (Option Qu × BK × List Expr) := do
  let mut vs : List String := []; let mut dom : Option Dom := none; let mut bk := ""; let mut i := 0
  while h : i < xs.size do
    let d ← xs[i].fvarId!.getDecl
    if ← isProp d.type then break
    if d.userName.hasMacroScopes then throwError "a bound variable without a name"
    let mut dm := Dom.ty (← tp d.type)
    let mut step := 1
    if let some y := xs[i+1]? then
      if let (``Membership.mem, #[_, _, _, s, a]) := (← inferType y).getAppFnArgs then
        if a == xs[i] && s.isFVar && d.binderInfo == .default then dm := .ss (← nameOf s.fvarId!); step := 2
    let b := match d.binderInfo with | .default => "" | .implicit => "implicit" | .strictImplicit => "strict" | _ => "?"
    unless b != "?" && (vs.isEmpty || (dom == some dm && bk == b)) do throwError "no words for bound variables of different kinds"
    vs := vs ++ [d.userName.toString]; dom := some dm; bk := b; i := i + step
  return (dom.map fun dom => { vs, dom }, bk, xs.toList.drop i)
def hypsOf (xs : List Expr) (rest : Expr) : X (List Fm) := xs.mapM fun x => do
  let d ← x.fvarId!.getDecl
  unless ← isProp d.type do throwError "no words for a variable after a hypothesis"
  unless d.binderInfo == .default do throwError "a hypothesis that is not explicit"
  if rest.containsFVar x.fvarId! then throwError "a dependent hypothesis"
  fm d.type

partial def at' (e : Expr) : X At := do
  if e.isForall then
    return ← forallTelescope e fun xs b => do
      let (some q, bk, hs) ← quant xs | throwError "an implication inside a sentence"
      return .all q (← hypsOf hs b) (← fm b) bk
  match e.getAppFnArgs with
  | (``Exists, #[ty, .lam n _ b _]) => withLocalDeclD n ty fun x => do return .ex { vs := [n.toString], dom := .ty (← tp ty) } (← fm (b.instantiate1 x))
  | (k, args) => match fnAdjectives.lookup k with
    | some (_, false) => return .adj (← fm args.back!) k none
    | some (_, true) => match ← fm args.back! with
      | .v s => return .adj (← fm args[args.size - 2]!) k (some s) | _ => throwError "no words for the subset in {e}"
    | none => return .f (← fm e)
partial def side' (e : Expr) : X Side := do
  let rec go (c : Name) (e : Expr) : X (List At) := do
    match e.getAppFnArgs with
    | (n, #[a, b]) => if n == c then return (← at' a) :: (← go c b) else return [← at' e]
    | _ => return [← at' e]
  match e.getAppFnArgs with
  | (``And, _) => return { parts := ← go ``And e }
  | (``Or, _) => return { isOr := true, parts := ← go ``Or e }
  | _ => return { parts := [← at' e] }

/-- for all … , if … and … , then … -/
def ax (e : Expr) : X Ax := forallTelescope e fun xs b => do
  let (q, bk, hs) ← quant xs
  let hyps ← hypsOf hs b
  let sides ← match b.iff? with | some (p, r) => pure [← side' p, ← side' r] | none => pure [← side' b]
  return { q, bk, hyps, sides }

/-- The operations that define a structure, read from its value; `n`: variables given in the source.
An operation whose value has no words is left out. -/
def fieldDefs (v : Expr) (fields : List (String × Nat)) : X (List (Fm × Fm)) := do
  let r ← fields.mapM fun (f, n) => do
    let p ← mkProjection v f.toName
    let some (_, _, s) := opFields.find? (·.1 == f) | throwError "no words for the field {f}"
    let mkL (vs : List Fm) : Fm := match s, vs with | some op, [a, b] => .bin op none a b | _, _ => .ap f vs
    try
      if n == 0 then
        let p ← mkProjection ((← delta? v).getD v) f.toName
        let .opn op ← fm (← withTransparency .instances (whnf p)) | return none
        return some (Fm.v f, Fm.opn op)
      lambdaBoundedTelescope (← whnf p) n fun xs b => do
        unless xs.size == n && n ≥ 2 do throwError "{f} is not given by a formula"
        let given ← xs.mapM (·.fvarId!.getUserName)
        let ren := (xs.zip given).toList.zip ["a", "b"] |>.filterMap fun ((x, n), d) => if n.hasMacroScopes || given[0]! == given[1]! then some (x.fvarId!, d) else none
        withReader (fun c => { c with ren := c.ren ++ ren }) do
          let vs := (← xs.toList.mapM fun x => nameOf x.fvarId!).map Fm.v
          let lhs := if n == 2 then mkL vs else .app (mkL (vs.take 2)) (vs.drop 2)
          return some (lhs, ← fm b)
    catch _ => return none
  return r.filterMap id

/-- A declaration as a statement. `fields`: the operations given in its source. `after`: the variables
that its source binds after the colon; there the conclusion itself starts with "for all". -/
def st (c : ConstantInfo) (fields : List (String × Nat)) (after : List String := []) : MetaM St := do
  let ns := (c.type.getForallBinderNames.map (·.eraseMacroScopes.toString))
  let cut := if after.isEmpty then ns.length else
    ((List.range ns.length).reverse.find? fun i => after.isPrefixOf (ns.drop i)).getD ns.length
  forallBoundedTelescope c.type cut fun xs body => do
    let mut s : St := { co := default }
    let mut cx : Ctx := {}
    -- sets that serve as the index of a family
    let mut idx : List FVarId := []
    for x in xs do if let .forallE _ (.fvar f) (.sort (.succ _)) _ ← inferType x then idx := f :: idx
    let mut i := 0
    while i < xs.size do
      let x := xs[i]!
      let d ← x.fvarId!.getDecl
      let nm := d.userName.eraseMacroScopes.toString
      let anon := d.userName.hasMacroScopes
      let impl := d.binderInfo == .implicit
      let univ (u : Level) : MetaM String := match u with
        | .param n => return (if n.toString.startsWith "u_" then "*" else n.toString) | _ => throwError "no words for the universe {u}"
      let free (ls : List String) : MetaM String := do
        let some l := ls.find? fun l => !(s.bns.any (·.name == l)) | throwError "too many sets"
        return l
      if let .sort (.succ u) := d.type then
        let l ← free (if idx.contains x.fvarId! then indexLetters else letters)
        s := { s with bns := s.bns ++ [{ name := l, impl, k := .car nm (← univ u) none }] }
        cx := { cx with cars := cx.cars ++ [(x.fvarId!, l)] }
      else if let .forallE _ (.fvar f) (.sort (.succ u)) _ := d.type then
        let l ← free letters
        s := { s with bns := s.bns ++ [{ name := l, impl, k := .car nm (← univ u) (cx.cars.lookup f) }] }
        cx := { cx with cars := cx.cars ++ [(x.fvarId!, l)] }
      else if d.type.isProp then
        -- a statement and its decidability
        let some y := xs[i+1]? | throwError "no words for the statement {nm}"
        unless d.binderInfo == .default && (← inferType y).isAppOfArity ``Decidable 1 && (← inferType y).appArg! == x do
          throwError "no words for the statement {nm}"
        s := { s with bns := s.bns ++ [{ name := nm, impl := false, k := .dec }] }; i := i + 1
      else if d.binderInfo.isInstImplicit then
        let inst := if anon then none else some nm
        let clsB (l : String) (k : Name) : Bn := { name := s!"{l}.{k}", k := .cls l k inst }
        match d.type with
        | .forallE _ (.fvar _) (.app (.const k _) (.app (.fvar f) (.bvar 0))) _ =>
          s := { s with bns := s.bns ++ [clsB (← (carOf f).run cx) k] }
        | _ =>
        let (k, args) := d.type.getAppFnArgs
        -- `DecidableLE α` and its relatives are abbreviations
        match conditions.find? (·.1 == k), args.toList with
        | some (_, rel, _), a :: r =>
          if rel == "" then
            let some (.fvar p) := r.head? | throwError "no words for {d.type}"
            let p ← (nameOf p).run cx
            s := { s with bns := s.bns ++ [{ name := s!"{p}.{k}", k := .cond k "" p }] }
          else
            if let some r' := r.head? then if k == `Std.Total then
              let .lam _ _ (.lam _ _ b _) _ := r' | throwError "no words for {d.type}"
              unless b.getAppFn.isConstOf ``LE.le do throwError "no words for {d.type}"
            let .fvar f := a | throwError "no words for {d.type}"
            let l ← (carOf f).run cx
            s := { s with bns := s.bns ++ [{ name := s!"{l}.{k}", k := .cond k l rel }] }
        | _, [.fvar f] => s := { s with bns := s.bns ++ [clsB (← (carOf f).run cx) k] }
        | _, _ => throwError "no words for the condition {d.type}"
      else if ← isProp d.type then
        unless d.binderInfo == .default do throwError "the hypothesis {nm} is not explicit"
        let a ← (ax d.type).run cx
        unless a.sides.all (·.parts.length == 1) do throwError "no words for the hypothesis {nm}"
        if anon then s := { s with anon := s.anon ++ [a] }
        else
          unless s.anon.isEmpty do throwError "a named hypothesis after an unnamed one"
          s := { s with bns := s.bns ++ [{ name := nm, impl := false, k := .hy a }] }
      else
        unless s.anon.isEmpty do throwError "a variable after an unnamed hypothesis"
        unless d.binderInfo == .default || impl do throwError "a variable with double brackets"
        if anon then throwError "a variable without a name"
        let t ← (tp d.type).run cx
        if let .str .. := t then cx := { cx with strs := cx.strs ++ [(x.fvarId!, nm)] }
        s := { s with bns := s.bns ++ [{ name := nm, impl, k := .el t }] }
      i := i + 1
    for (l, _, _, fam) in s.cars do
      let cs := s.bns.filterMap fun b => match b.k with | .cls l' c _ => if l' == l then some c else none | _ => none
      if (classPhrase cs fam.isSome).isNone then throwError "no noun for the classes {cs} on one set"
    let v := mkAppN (mkConst c.name (c.levelParams.map .param)) xs
    let co ← (do
      match body.getAppFnArgs with
      | (k, #[t]) => if (classPhrase [k]).isSome then return Co.isA (← tp t) k (← fieldDefs v fields)
      | (k, #[t, o]) => if (adjectives.lookup k).isSome then
          let .fvar f := t | throwError "no words for {body}"
          let l ← carOf f
          return ← lambdaTelescope o fun ys b => do
            match ys, b.getAppFnArgs with
            | #[y, z], (n, #[_, _, p, q]) =>
              let some (_, _, some op) := opFields.find? fun (f, c, s) => n == c ++ f.toName && s.isSome | throwError "no words for {o}"
              unless p == y && q == z do throwError "no words for {o}"
              return Co.opIs op l k
            | _, _ => throwError "no words for {o}"
      | (``Eq, #[t, a, b]) =>
        if let .app (.const k _) _ := t then if (nouns.lookup k).isSome then
          if !(a.isFVar && b.isFVar) then
            unless (dualInst.lookup k).isSome && a.getAppFn.isConst && [`OrderDual.instSemilatticeSup, `OrderDual.instSemilatticeInf].contains a.getAppFn.constName! do
              throwError "no words for this equality of structures"
            return Co.structEq (← tp (← inferType a).appArg!) (← tp (← inferType b).appArg!) k
      | _ => pure ()
      return .prop (← ax body) : X Co).run cx
    if let .prop a := co then
      if a.q.isNone then if let some { parts := .all .. :: _, .. } := a.sides.head? then throwError "a sentence that starts with \"for all\" twice"
    return { s with co }

/-- A class: its parents, and its fields with their axioms. -/
def clsBody (c : Name) (fieldSyntax : List (String × Option String)) : MetaM Body := do
  let env ← getEnv
  let ctor := getStructureCtor env c
  let some info := getStructureInfo? env c | throwError "?"
  let ps := info.parentInfo.toList.map (·.structName)
  for p in ps do unless (nouns.lookup p).isSome do throwError "no noun for {p}"
  let univ (u : Level) : MetaM String := match u with
    | .param n => return (if n.toString.startsWith "u_" then "*" else n.toString) | _ => throwError "no words for the universe {u}"
  forallTelescope (← getConstInfo c).type fun xs _ => do
    let d ← xs[0]!.fvarId!.getDecl
    let .sort (.succ u) := d.type | throwError "no words for {d.type}"
    let _ := ctor
    let a := xs[0]!
    let cx : Ctx := { cars := [(a.fvarId!, "L")] }
    withLocalDecl `inst .instImplicit (mkApp (mkConst c [u]) a) fun inst => do
      let fs ← fieldSyntax.mapM fun (n, doc) => do
        -- the type of the field, with the operations of the class written as in its source
        let prot := isProtected env (c ++ n.toName)
        let t ← inferType (← mkAppOptM (c ++ n.toName) #[a, inst])
        if ← isProp t then return { name := n, doc, prot, ax := some (← (ax t).run cx) }
        unless ← isDefEq t (← mkArrow a (← mkArrow a a)) do throwError "no words for the operation {n} : {t}"
        return ({ name := n, doc, prot, ax := none } : Field)
      return .cls ps "L" d.userName.toString (← univ u) fs

/-! ## Source -/

partial def findNode (k : Name → Bool) (s : Syntax) : Option Syntax :=
  if k s.getKind then some s else s.getArgs.findSome? (findNode k)
partial def findNodes (k : Name → Bool) (s : Syntax) : List Syntax :=
  if k s.getKind then [s] else s.getArgs.toList.flatMap (findNodes k)
def srcOf (text : String) (s : Syntax) : String :=
  match s.getPos?, s.getTailPos? with | some a, some b => String.Pos.Raw.extract text a b | _, _ => ""
def docOf (text : String) (s : Syntax) : Option String :=
  (findNode (· == ``Parser.Command.docComment) s).map fun d =>
    let t := (srcOf text d).toList
    String.ofList ((t.drop 3).take (t.length - 5))
def linesUpTo (text : String) (p : String.Pos.Raw) : Nat := ((String.Pos.Raw.extract text 0 p).splitOn "\n").length

/-- The comments between two commands. -/
partial def comments (s : List Char) : List Item :=
  match s.dropWhile Char.isWhitespace with
  | '-' :: '-' :: r =>
    let line := r.takeWhile (· != '\n')
    let l := (String.ofList (if line.head? == some ' ' then line.drop 1 else line)).trimAsciiEnd.toString
    let rest := r.drop line.length
    -- lines that follow each other are one remark
    match comments rest with
    | { body := .remark "line" t, .. } :: is =>
      let next := (rest.drop 1).dropWhile (· == ' ')
      if next.take 2 == ['-', '-'] then { kind := "remark", body := .remark "line" (l ++ "\n" ++ t) } :: is
      else { kind := "remark", body := .remark "line" l } :: { kind := "remark", body := .remark "line" t } :: is
    | is => { kind := "remark", body := .remark "line" l } :: is
  | '/' :: '-' :: r =>
    let t := ((String.ofList r).splitOn "-/")
    { kind := "remark", body := .remark "block" t.head!.trimAscii.toString } :: comments ("-/".intercalate t.tail).toList
  | _ => []

/-- The header of a file and its commands. -/
partial def commands (env : Environment) (text : String) : IO (Except String (String.Pos.Raw × List Syntax)) := do
  let ictx := Parser.mkInputContext text "<file>"
  let (_, hs, _) ← Parser.parseHeader ictx
  let rec go (st : Parser.ModuleParserState) (acc : List Syntax) : Except String (List Syntax) :=
    let (cmd, st, msgs) := Parser.parseCommand ictx { env, options := {} } st {}
    if msgs.hasErrors then .error s!"the source does not parse after {((acc.head?.map (srcOf text)).getD "")}"
    else if Parser.isTerminalCommand cmd then .ok acc.reverse
    else go st (cmd :: acc)
  return (go hs []).map fun l => (hs.pos, l)

def setup : List Name := [``Parser.Command.section, ``Parser.Command.end, ``Parser.Command.variable, ``Parser.Command.namespace,
  ``Parser.Command.open, ``Parser.Command.universe, ``Parser.Command.attribute, ``Parser.Command.sectionHeader]

/-- the binders of `f a b := …` or `f := fun a b => …`, or none if the value is left out -/
def fieldBinders (text : String) (f : Syntax) : Option Nat :=
  let src := srcOf text f
  match src.splitOn ":=" with
  | lhs :: rhs :: _ =>
    let n := ((lhs.splitOn " ").filter (!·.trimAscii.isEmpty)).length - 1
    let r := rhs.trimAscii.toString
    if n == 0 && r.startsWith "fun " then some (((((r.splitOn "=>").head!).splitOn " ").filter (!·.trimAscii.isEmpty)).length - 1) else
    if n == 0 && r.startsWith "(·" then some 2 else some n
  | _ => none

/-- One command of the source as an item. `ns`: the open namespaces. -/
def item (text : String) (mod : Name) (ns : Name) (stx : Syntax) : CommandElabM Item := do
  let env ← getEnv
  let src := srcOf text stx
  let tr (n : Name) := Mathlib.Tactic.Translate.findTranslationName? env Mathlib.Tactic.ToDual.data n
  if setup.contains stx.getKind || ["@[expose] public", "public"].contains (((src.splitOn "section").head!).trimAscii.toString) then
    return { kind := "command", body := .raw src }
  if stx.getKind == ``Parser.Command.moduleDoc then
    let t := ((String.ofList ((src.toList.drop 3).take (src.length - 5))).trimAscii).toString
    let h := t.toList.takeWhile (· == '#')
    if (h.length == 3 || h.length == 4) && !t.contains '\n' then
      return { kind := "heading", body := .heading h.length ((String.ofList (t.toList.drop h.length)).trimAscii).toString }
    return { kind := "remark", body := .remark "module" t }
  if stx.getKind == ``Parser.Command.declaration || stx.getKind == `lemma then
    let mods := stx[0]; let decl := stx[1]
    let attr := match findNode (· == ``Parser.Term.attributes) mods with | some a => srcOf text a[1] | none => ""
    let doc := docOf text mods[0]
    let prot := (findNode (· == ``Parser.Command.protected) mods).isSome
    unless mods[2].isNone && (mods.getArgs.toList.drop 4).all (·.isNone) do throwError "a modifier with no place in the format"
    let (kind, abbr) := if stx.getKind == `lemma then ("theorem", false) else match decl.getKind with
      | ``Parser.Command.theorem => ("theorem", false) | ``Parser.Command.definition => ("def", false)
      | ``Parser.Command.abbrev => ("def", true)
      | ``Parser.Command.instance => ("instance", false) | ``Parser.Command.structure => ("class", false) | _ => ("?", false)
    if kind == "?" then throwError "no words for {decl.getKind}"
    let id := (findNode (· == ``Parser.Command.declId) decl).map (·[0].getId)
    let prio := match findNode (· == ``Parser.Command.namedPrio) decl with | some p => srcOf text p[3] | none => ""
    -- an unnamed instance is found by its place in the source
    let line := linesUpTo text (decl.getPos?.getD 0)
    let line0 := linesUpTo text (stx.getPos?.getD 0)
    let full ← match id with
      | some n => pure (if env.contains (ns ++ n) then ns ++ n else n)
      | none =>
        let some i := env.getModuleIdx? mod | throwError "?"
        let mut hits : List Name := []
        for n in env.header.moduleData[i.toNat]!.constNames do
          if let some r ← findDeclarationRanges? n then
            if line0 ≤ r.range.pos.line && r.range.pos.line ≤ line && !n.isInternal then hits := hits ++ [n]
        -- the dual is recorded at the same place; the original is the one that has a translation
        let ds := hits.filterMap tr
        let some n := hits.find? (fun n => (tr n).isSome && !ds.contains n) <|> hits.find? (fun n => ((n.toString.splitOn "Max").length > 1 || (n.toString.splitOn "Sup").length > 1)) <|> hits.head?
          | throwError "no declaration on line {line}"
        pure n
    if kind == "class" then
      let fsyn := (findNodes (· == ``Parser.Command.structSimpleBinder) decl).map fun f => (f[1].getId.toString, docOf text f[0])
      return { kind, name := full.toString, attr, doc, body := ← liftTermElabM (clsBody full fsyn) }
    -- fields given in the source: operations are printed, proofs travel as Lean
    let wh := findNode (· == ``Parser.Command.whereStructInst) decl
    let val := findNode (fun k => k == ``Parser.Command.declValSimple || k == ``Parser.Command.declValEqns) decl
    let fs := match wh with
      | some w => (findNodes (· == ``Parser.Term.structInstField) w).map fun f =>
          (((((srcOf text f).splitOn " ").head!).splitOn "\n").head!, srcOf text f, fieldBinders text f)
      | none => []
    let mut ops := fs.filterMap fun (n, _, b) => if opFields.any (·.1 == n) then b.map (n, ·) else none
    let mut proof := match wh with | some _ => "" | none => match val with | some v => srcOf text v | none => ""
    -- `⟨fun a b => …⟩` for a class with one operation
    let vs := (proof.toList.drop 2).dropWhile Char.isWhitespace
    let target := match (← getConstInfo full).type.getForallBody.getAppFn with | .const k _ => k | _ => .anonymous
    if vs.take 5 == "⟨fun ".toList then
      if let some (op, _) := opFields.find? fun (f, c, s) => s.isSome && (getStructureFields env c).toList == [f.toName] && target == c then
        ops := [(op, ((((String.ofList (vs.drop 5)).splitOn "=>").head!.splitOn " ").filter (!·.trimAscii.isEmpty)).length)]
        proof := ""
    let c ← getConstInfo full
    -- `theorem x … : ∀ a b, …`
    let after : List String := match (findNode (· == ``Parser.Term.typeSpec) decl[2]).map (·[1]) <|> (findNode (· == ``Parser.Term.typeSpec) decl[3]).map (·[1]) with
      | some t => if t.isOfKind ``Parser.Term.forall then t[1].getArgs.toList.flatMap fun b =>
          if b.isIdent then [b.getId.toString] else ((findNodes (·.isPrefixOf `ident) b).takeWhile fun i => i.isIdent).map (·.getId.toString) |>.take (b[1].getArgs.size)
        else []
      | none => []
    let s ← liftTermElabM (st c ops after)
    let shown := match s.co with
      | .isA _ _ ds => ds.map fun (d : Fm × Fm) => match d.1 with
        | Fm.bin op .. | .app (.bin op ..) _ => ((opFields.find? fun (x : String × Name × Option String) => x.2.2 == some op).elim "" fun x => x.1) | .ap f _ | .v f | .app (.ap f _) _ => f | _ => ""
      | _ => []
    if wh.isNone && !ops.isEmpty && shown.isEmpty then throwError "no words for the operation"
    let mut hidden := (ops.map (·.1)).filter (!shown.contains ·)
    -- a structure given by a term, or built from other structures: the sentence does not say which one it is
    if let .isA _ _ _ := s.co then
      if (wh.isNone && proof != "" && (proof.splitOn "inferInstance").length == 1) || (shown.isEmpty && fs.any (·.1 == "__")) then hidden := ["*"]
    if wh.isSome then proof := "\n".intercalate ((fs.filter fun f => !shown.contains f.1).map fun (_, t, _) => "  " ++ t)
    let dual ← match (if (attr.splitOn "to_dual").length > 1 then tr full else none) with
      | none => pure none
      | some d => if d == full then pure none else match env.find? d with
        | none => pure none
        | some dc =>
          let sw (f : String) := match f with | "sup" => "inf" | "inf" => "sup" | "max" => "min" | "min" => "max" | f => f
          try pure (some (d.toString, ← liftTermElabM (st dc ((ops.filter fun o => shown.contains o.1).map fun (f, n) => (sw f, n)) after)))
          catch e => logInfo m!"dual {d} is not printed: {e.toMessageData}"; pure none
    return { kind, name := match id with | some _ => full.toString | none => "", attr, doc, prot, abbr, prio, body := .st s proof, dual, hidden }
  if (src.splitOn "alias ⟨").length == 2 then
    let inner := ((src.splitOn "⟨")[1]!.splitOn "⟩")
    let [f, b] := (inner[0]!.splitOn ",").map fun x => let y := x.trimAscii.toString; if y == "_" then "" else y | throwError "alias"
    let q (n : String) : String := if n == "" then "" else if env.contains (ns ++ n.toName) then (ns ++ n.toName).toString else n
    let says ← ([q f, q b].filter (· != "")).mapM fun n => do return (n, ← liftTermElabM (st (← getConstInfo n.toName) []))
    return { kind := "alias", says, name := if f == "" then q b else q f, body := .alias2 ((src.splitOn ":=")[1]!.trimAscii.toString) (q f) (q b) }
  throwError "no words for the command {stx.getKind}"

end TwoWay
