import Mathlib.Tactic.Translate.ToDual
import TwoWay
/-! Lean → middle form: reads the compiled declarations and the source syntax of a stretch of a file. -/
open Lean Meta Elab Command

namespace TwoWay

/-! ## Expressions -/

structure Ctx where
  /-- carriers: free variable, letter -/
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

def subOf (inst : Expr) : X (Option String) := do
  return (← read).strs.findSome? fun (f, n) => if inst.containsFVar f then some n else none

partial def fm (e : Expr) : X Fm := do
  let e ← instantiateMVars e
  let bin (op : String) (inst : Option Expr) (a b : Expr) : X Fm := do
    return .bin op (← match inst with | some i => subOf i | none => pure none) (← fm a) (← fm b)
  match e.getAppFnArgs with
  | (``LE.le, #[_, i, a, b]) => bin "≤" i a b
  | (``LT.lt, #[_, i, a, b]) => bin "<" i a b
  | (``GE.ge, #[_, i, a, b]) => bin "≥" i a b
  | (``GT.gt, #[_, i, a, b]) => bin ">" i a b
  | (``Max.max, #[_, i, a, b]) => bin "⊔" i a b
  | (``Min.min, #[_, i, a, b]) => bin "⊓" i a b
  | (``Eq, #[_, a, b]) => bin "=" none a b
  | (``Ne, #[_, a, b]) => bin "≠" none a b
  | (``And, #[a, b]) => bin "∧" none a b
  | (``Or, #[a, b]) => bin "∨" none a b
  | (``Not, #[p]) => match ← fm p with
    | .bin op s l r => if ((symL op).map (·.neg)).getD "" == "" then throwError "no words for the negation of {p}" else return .nrel op s l r
    | _ => throwError "no words for the negation of {p}"
  | (``ite, #[_, p, _, a, b]) => return .ite (← fm p) (← fm a) (← fm b)
  | (n, args) =>
    if let .fvar f := e.getAppFn then
      let n ← nameOf f
      if args.isEmpty then return .v n else return .ap n (← args.toList.mapM fm)
    for (f, c, s) in opFields do
      if n == c ++ f.toName && s.isNone && args.size == 4 then return .ap f [← fm args[2]!, ← fm args[3]!]
    throwError "no words for {e}"

partial def at' (e : Expr) : X At := do
  match e.getAppFnArgs with
  | (``Exists, #[ty, .lam n _ b _]) =>
    let .fvar f := ty | throwError "no words for a variable of type {ty}"
    let some l := (← read).cars.lookup f | throwError "no words for a variable of type {ty}"
    withLocalDeclD n ty fun x => do return .ex [n.toString] l (← fm (b.instantiate1 x))
  | _ => return .f (← fm e)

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
def ax (e : Expr) : X Ax := do
  let c ← read
  let b ← forallTelescope e fun xs b => do
    let mut vs := []; let mut l := ""; let mut hs := []
    for x in xs do
      let d ← x.fvarId!.getDecl
      if ← isProp d.type then
        unless d.binderInfo == .default do throwError "a hypothesis that is not explicit"
        unless d.userName.hasMacroScopes || !b.containsFVar x.fvarId! do throwError "a dependent hypothesis"
        hs := hs ++ [← fm d.type]
      else
        let .fvar f := d.type | throwError "no words for a variable of type {d.type}"
        let some l' := c.cars.lookup f | throwError "no words for a variable of type {d.type}"
        unless hs.isEmpty && (l == "" || l == l') && d.binderInfo == .default do throwError "no words for this order of variables"
        l := l'; vs := vs ++ [d.userName.toString]
    let sides ← match b.iff? with | some (p, q) => pure [← side' p, ← side' q] | none => pure [← side' b]
    return { vs, l, hyps := hs, sides }
  return b

partial def dualsOf (e : Expr) : Expr × Nat :=
  match e.getAppFnArgs with | (`OrderDual, #[a]) => let (b, n) := dualsOf a; (b, n+1) | _ => (e, 0)
def ty (e : Expr) : X Ty := do
  let (b, n) := dualsOf e
  let .fvar f := b | throwError "no words for the set {e}"
  let some l := (← read).cars.lookup f | throwError "no words for the set {e}"
  return { l, duals := n }

/-- The operations that define a structure, read from the value. -/
def fieldDefs (v : Expr) (fields : List String) : X (List (Fm × Fm)) := do
  fields.mapM fun f => do
    let p ← mkProjection v f.toName
    let some (_, _, s) := opFields.find? (·.1 == f) | throwError "no words for the field {f}"
    lambdaBoundedTelescope (← whnf p) 2 fun xs b => do
      unless xs.size == 2 do throwError "{f} is not given by a formula"
      let given ← xs.mapM (·.fvarId!.getUserName)
      let ren := (xs.zip given).toList.zip ["a", "b"] |>.filterMap fun ((x, n), d) => if n.hasMacroScopes || given[0]! == given[1]! then some (x.fvarId!, d) else none
      withReader (fun c => { c with ren := c.ren ++ ren }) do
        let ns ← xs.toList.mapM fun x => nameOf x.fvarId!
        let vs := ns.map Fm.v
        let lhs := match s, vs with | some op, [a, b] => Fm.bin op none a b | _, _ => .ap f vs
        return (lhs, ← fm b)

/-- A declaration as a statement. `fields`: the operations given in its source. -/
def st (c : ConstantInfo) (fields : List String) : MetaM St :=
  forallTelescope c.type fun xs body => do
    let mut s : St := { co := default }
    let mut cx : Ctx := {}
    let mut i := 0
    while i < xs.size do
      let x := xs[i]!
      let d ← x.fvarId!.getDecl
      let nm := d.userName.eraseMacroScopes.toString
      let anon := d.userName.hasMacroScopes
      if let .sort (.succ u) := d.type then
        let some l := letters.find? fun l => !(s.cars.any (·.l == l)) | throwError "too many carriers"
        let un := match u with | .param n => (if n.toString.startsWith "u_" then "*" else n.toString) | _ => "?"
        if un == "?" then throwError "no words for the universe {u}"
        s := { s with cars := s.cars ++ [{ l, lean := nm, univ := un, explicit := d.binderInfo == .default }] }
        cx := { cx with cars := cx.cars ++ [(x.fvarId!, l)] }
      else if d.type.isProp then
        -- a statement and its decidability
        let some y := xs[i+1]? | throwError "no words for the statement {nm}"
        unless d.binderInfo == .default && (← inferType y).isAppOfArity ``Decidable 1 && (← inferType y).appArg! == x do
          throwError "no words for the statement {nm}"
        s := { s with bns := s.bns ++ [.dec nm] }; i := i + 1
      else if ← isProp d.type then
        unless d.binderInfo == .default do throwError "the hypothesis {nm} is not explicit"
        let a ← (ax d.type).run cx
        unless a.hyps.isEmpty && a.sides.all (·.parts.length == 1) do throwError "no words for the hypothesis {nm}"
        if anon then s := { s with anon := s.anon ++ [a] }
        else
          unless s.anon.isEmpty do throwError "a named hypothesis after an unnamed one"
          s := { s with bns := s.bns ++ [.hy nm a] }
      else
        unless s.anon.isEmpty do throwError "a variable after an unnamed hypothesis"
        match d.type with
        | .fvar f =>
          let some l := cx.cars.lookup f | throwError "no words for a variable of type {d.type}"
          unless d.binderInfo == .default || d.binderInfo == .implicit do throwError "a strict-implicit variable"
          s := { s with bns := s.bns ++ [.el nm l (d.binderInfo == .implicit)] }
        | .app (.const k _) (.fvar f) =>
          let some l := cx.cars.lookup f | throwError "no words for {d.type}"
          unless (nounOf k).isSome do throwError "no noun for the class {k}"
          if d.binderInfo.isInstImplicit then
            if s.cars.any (fun c => c.l == l && c.cls.isSome) then throwError "two classes on one carrier"
            s := { s with cars := s.cars.map fun c => if c.l == l then { c with cls := some k, inst := if anon then none else some nm } else c }
          else
            unless d.binderInfo == .implicit do throwError "the structure {nm} is explicit"
            s := { s with bns := s.bns ++ [.str nm l k] }
            cx := { cx with strs := cx.strs ++ [(x.fvarId!, nm)] }
        | t => throwError "no words for a variable of type {t}"
      i := i + 1
    let v := mkAppN (mkConst c.name (c.levelParams.map .param)) xs
    let co ← (do
      match body.getAppFnArgs with
      | (k, #[t]) => if (nounOf k).isSome then return Co.isA (← ty t) k (← fieldDefs v fields)
      | (k, #[t, o]) => if (adjectives.lookup k).isSome then
          let .fvar f := t | throwError "no words for {body}"
          let some l := (← read).cars.lookup f | throwError "no words for {body}"
          return ← lambdaTelescope o fun ys b => do
            match ys, b.getAppFnArgs with
            | #[y, z], (n, #[_, _, p, q]) =>
              let some (_, _, some op) := opFields.find? fun (f, c, s) => n == c ++ f.toName && s.isSome | throwError "no words for {o}"
              unless p == y && q == z do throwError "no words for {o}"
              return Co.opIs op l k
            | _, _ => throwError "no words for {o}"
      | (``Eq, #[t, a, b]) =>
        if let .app (.const k _) _ := t then if (nounOf k).isSome then
          if !(a.isFVar && b.isFVar) then
            return Co.structEq (← ty (← inferType a).appArg!) (← ty (← inferType b).appArg!) k
      | _ => pure ()
      return .prop (← ax body) : X Co).run cx
    -- "A = B" for two structures is an ordinary formula
    return { s with co }

/-- A class: its parent, and its fields with their axioms. -/
def clsBody (c : Name) (fieldSyntax : List (String × Option String)) : MetaM Body := do
  let env ← getEnv
  let ctor := getStructureCtor env c
  forallTelescope ctor.type fun xs _ => do
    let a := xs[0]!; let par ← inferType xs[1]!
    let d ← a.fvarId!.getDecl
    let .sort (.succ (.param u)) := d.type | throwError "no words for {d.type}"
    let .app (.const p _) _ := par | throwError "no parent class"
    unless (nounOf p).isSome do throwError "no noun for {p}"
    let cx : Ctx := { cars := [(a.fvarId!, "L")] }
    let fs ← (xs.toList.drop 2).mapM fun x => do
      let fd ← x.fvarId!.getDecl
      let n := fd.userName.toString
      let some (_, doc) := fieldSyntax.find? (·.1 == n) | throwError "field {n}"
      let prot := isProtected env (c ++ fd.userName)
      if ← isProp fd.type then return { name := n, doc, prot, ax := some (← (ax fd.type).run cx) }
      let t ← mkArrow a (← mkArrow a a)
      unless ← isDefEq fd.type t do throwError "no words for the operation {n} : {fd.type}"
      return ({ name := n, doc, prot, ax := none } : Field)
    return .cls p "L" d.userName.toString u.toString fs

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

/-- The commands of a stretch of source. -/
partial def commands (env : Environment) (text : String) : Except String (List Syntax) := do
  let ictx := Parser.mkInputContext text "<section>"
  let rec go (st : Parser.ModuleParserState) (acc : List Syntax) : Except String (List Syntax) :=
    let (cmd, st, msgs) := Parser.parseCommand ictx { env, options := {} } st {}
    if msgs.hasErrors then .error "the source does not parse"
    else if Parser.isTerminalCommand cmd then .ok acc.reverse
    else go st (cmd :: acc)
  go {} []

/-- One command of the source as an item, or `none` for a command that only sets up Lean. -/
def item (text : String) (first : Nat) (mod : Name) (stx : Syntax) : CommandElabM (Option Item) := do
  let env ← getEnv
  let src := srcOf text stx
  let tr (n : Name) := Mathlib.Tactic.Translate.findTranslationName? env Mathlib.Tactic.ToDual.data n
  match stx.getKind with
  | ``Parser.Command.section | ``Parser.Command.end | ``Parser.Command.variable => return none
  | ``Parser.Command.moduleDoc =>
    let t := ((String.ofList ((src.toList.drop 3).take (src.length - 5))).trimAscii).toString
    let h := t.toList.takeWhile (· == '#')
    unless h.length == 3 || h.length == 4 do throwError "a remark that is not a heading"
    return some { kind := "heading", body := .heading h.length ((String.ofList (t.toList.drop h.length)).trimAscii).toString }
  | ``Parser.Command.attribute => return some { kind := "command", body := .raw src }
  | ``Parser.Command.declaration =>
    let mods := stx[0]; let decl := stx[1]
    let attr := match findNode (· == ``Parser.Term.attributes) mods with | some a => srcOf text a[1] | none => ""
    let doc := docOf text mods
    unless mods[2].isNone && mods[3].isNone do throwError "a modifier with no place in the format"
    let kind := match decl.getKind with
      | ``Parser.Command.theorem => "theorem" | ``Parser.Command.definition => "def"
      | ``Parser.Command.instance => "instance" | ``Parser.Command.structure => "class" | _ => "?"
    if kind == "?" then throwError "no words for {decl.getKind}"
    let id := (findNode (· == ``Parser.Command.declId) decl).map (·[0].getId)
    -- an unnamed instance is found by its place in the source
    let line := first - 1 + ((String.Pos.Raw.extract text 0 (stx.getPos?.getD 0)).splitOn "\n").length
    let full ← match id with
      | some n => pure n
      | none =>
        let some i := env.getModuleIdx? mod | throwError "?"
        let mut hits : List Name := []
        for n in env.header.moduleData[i.toNat]!.constNames do
          if let some r ← findDeclarationRanges? n then
            if r.range.pos.line == line && !n.isInternal then hits := hits ++ [n]
        let some n := hits.find? (fun n => (n.toString.splitOn "Max").length > 1) <|> hits.head? | throwError "no declaration on line {line}: {hits}"
        pure n
    if kind == "class" then
      let fsyn := (findNodes (· == ``Parser.Command.structSimpleBinder) decl).map fun f => (f[1].getId.toString, docOf text f[0])
      return some { kind, name := full.toString, attr, doc, body := ← liftTermElabM (clsBody full fsyn) }
    -- fields given in the source: operations are printed, proofs travel as Lean
    let wh := findNode (· == ``Parser.Command.whereStructInst) decl
    let fs := match wh with
      | some w => (findNodes (· == ``Parser.Term.structInstField) w).map fun f =>
          (((srcOf text f).splitOn " ").head!, srcOf text f)
      | none => []
    let ops := fs.filter fun (n, _) => opFields.any (·.1 == n)
    let proof := match wh with
      | some _ => "\n".intercalate ((fs.filter fun f => !ops.any (·.1 == f.1)).map fun (_, t) => "  " ++ t)
      | none => match findNode (fun k => k == ``Parser.Command.declValSimple || k == ``Parser.Command.declValEqns) decl with
        | some v => srcOf text v | none => ""
    let c ← getConstInfo full
    let s ← liftTermElabM (st c (ops.map (·.1)))
    let dual ← match (if (attr.splitOn "to_dual").length > 1 then tr full else none) with
      | none => pure none
      | some d => match env.find? d with
        | none => pure none
        | some dc =>
          let sw (f : String) := match f with | "sup" => "inf" | "inf" => "sup" | "max" => "min" | "min" => "max" | f => f
          try pure (some (d.toString, ← liftTermElabM (st dc (ops.map (sw ·.1)))))
          catch e => logInfo m!"dual {d} is not printed: {e.toMessageData}"; pure none
    return some { kind, name := match id with | some n => n.toString | none => "", attr, doc, body := .st s proof, dual }
  | k =>
    if (src.splitOn "alias ⟨").length == 2 then
      let ids := (findNodes (· == `ident) stx).map (·.getId.toString)
      let ids := if ids.isEmpty then [] else ids
      let inner := ((src.splitOn "⟨")[1]!.splitOn "⟩")
      let [f, b] := (inner[0]!.splitOn ",").map (·.trimAscii.toString) | throwError "alias"
      let _ := ids
      let says ← [f, b].mapM fun n => do
        return (n, ← liftTermElabM (st (← getConstInfo n.toName) []))
      return some { kind := "alias", says, name := f, body := .alias2 ((src.splitOn ":=")[1]!.trimAscii.toString) f b }
    throwError "no words for the command {k}"

end TwoWay
