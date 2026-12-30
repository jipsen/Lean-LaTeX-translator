import Mid
/-! # Lean source and what Lean knows about it → middle form -/
open Lean Meta Elab
namespace TwoWay

abbrev Infos := Std.HashMap (Nat × Nat) (Array (ContextInfo × TermInfo))
structure Cx where
  src : String
  infos : Infos
  env : Environment
  ns : Name := .anonymous
  /-- the declaration that is being read -/
  cur : Name := .anonymous
  /-- the value of a definition that states no type: Lean has only the value to go by -/
  untyped : Bool := false
abbrev M := ReaderT Cx (ExceptT String IO)

def rng (s : Syntax) : Option (Nat × Nat) := do return ((← s.getPos?).byteIdx, (← s.getTailPos?).byteIdx)
def textOf (s : Syntax) : M String := do
  let some (a, b) := rng s | return ""
  return String.Pos.Raw.extract (← read).src ⟨a⟩ ⟨b⟩
def entries (s : Syntax) : M (List (ContextInfo × TermInfo)) := do
  let some r := rng s | return []
  return ((← read).infos.getD r #[]).toList
def metaAt (i : ContextInfo × TermInfo) (k : Expr → MetaM α) : M α := do
  match ← (i.2.runMetaM i.1 do k (← instantiateMVars i.2.expr)).toBaseIO with
  | .ok a => return a | .error e => throw (toString e)
def exprAt (s : Syntax) (p : Expr → Bool) : M (Option (ContextInfo × TermInfo)) := do
  (← entries s).reverse.findM? fun i => do try metaAt i fun e => return p e catch _ => return false
/-- is this term a statement / a proof? -/
def isStmt (s : Syntax) : M Bool := do
  (← entries s).anyM fun i => try metaAt i fun e => do return !e.isMVar && (← isProp e) catch _ => return false
def isPrf (s : Syntax) : M Bool := do
  match (← entries s).getLast? with | some i => metaAt i fun e => do return !e.isMVar && (← isProof e) | none => return false

/-! ## Rows of the vocabulary -/

/-- the arguments of a row, or none if the row does not fit; and what is left over -/
def matchRow (r : Row) (as : List Tm) : Option (List Tm × List Tm) := go r.pats as [] where
  go : List String → List Tm → List Tm → Option (List Tm × List Tm)
  | [], rest, acc => some (acc.reverse, rest)
  | p :: ps, [], acc => if p == "_" then go ps [] acc else if p.endsWith ".ops" then none else go ps [] (.slot :: acc)
  | p :: ps, a :: as, acc =>
    if p == "_" then go ps as acc
    else if p.endsWith ".ops" then match a with | .voc "opsOf" "" _ [m] => go ps as (m :: acc) | _ => none
    else go ps as (a :: acc)
def vocab (c : Name) (explicit dot : Bool) (us : String) (ex : Option Tm) (as : List Tm) (dotOnly untyped : Bool := false) : Option Tm := do
  let c := privateToUserName c
  for r in rows do
    if !r.isVar && r.const == c && r.explicit == explicit && (!r.isDot || dot) && (!dotOnly || r.isDot) then
      if let some (xs, rest) := matchRow r as then
        -- `_` in a row drops an argument. Lean finds it again from the last arguments or from the stated type.
        let drops := untyped && (r.pats.zip as).any fun (p, a) => p == "_" && !(a matches .hole | .filled _)
        if drops && xs.contains .slot then continue
        -- `P.mul` alone, for a field of a class, keeps its name
        if r.isDot && r.idx != "" && xs.contains .slot then continue
        let h := Tm.voc r.m us (if r.extra == "" then none else ex) xs
        return applied h rest
  none
def explicitParams (c : Name) : MetaM (List (Name × Expr)) := do
  forallTelescope (← getConstInfo c).type fun xs _ => xs.toList.filterMapM fun x => do
    let d ← x.fvarId!.getDecl
    return if d.binderInfo == .default then some (d.userName, d.type) else none

/-- the fields that lead from a structure to one that it extends -/
def pathUp (env : Environment) (parent child : Name) : List String :=
  if parent == child || !isStructure env child || !isStructure env parent then [] else
  ((getPathToBaseStructure? env parent child).getD []).map (·.getString!)
def isParentField (env : Environment) (c : Name) : Bool :=
  isStructure env c.getPrefix && (isSubobjectField? env c.getPrefix (Name.mkSimple c.getString!)).isSome
/-- the constant that a type is built with, such as `Congruence` for `Congruence a` -/
partial def structOf (ty : Expr) : MetaM (Option Name) := do
  let ty := (← instantiateMVars ty).consumeMData
  let some c := ty.getAppFn.constName? | return none
  if isStructure (← getEnv) c then return some c
  -- `FCon S` is short for `InvCon (omegaTerms S)`; for `Cut P`, a set `{x // …}`, see `finish` below
  if let some ty' ← unfoldDefinition? ty then
    if let some k ← structOf ty' then if isStructure (← getEnv) k && k != ``Subtype then return some k
  return some c

/-- a type or term that Lean worked out, as a term with words; fails where there are none -/
partial def ofExpr (e : Expr) : MetaM Tm := do
  let e := (← instantiateMVars e).consumeMData.headBeta
  let name (n : Name) : MetaM String := return n.eraseMacroScopes.toString
  match e with
  | .fvar f => return .v (← local' f)
  | .sort .zero => return .sort "Prop"
  | .sort _ => return .sort (toString (← ppExpr e))
  | .lit (.natVal n) => return .num (toString n)
  | .lam n t b _ => withLocalDeclD n t fun x => do
    let b := b.instantiate1 x
    return .quant .lam [.mk [if n.hasMacroScopes then "_" else n.toString] "" none] (← ofExpr b)
  | .forallE n t b bi =>
    let p ← isProp e
    if !b.hasLooseBVars && bi == .default then return .bin (if p then "⇒" else "→") (← ofExpr t) (← ofExpr b)
    let k := match bi with | .implicit => "i" | .strictImplicit => "s" | .instImplicit => "c" | _ => ""
    let T ← ofExpr t
    let n' ← if k == "c" then pure "" else name n

    withLocalDecl n bi t fun x => do
      let r ← ofExpr (b.instantiate1 x)
      let bd := Bd.mk (if n' == "" then [] else [n']) k (some T)
      let q := if p then Q.all else .pi
      match r with
      | .quant q' (.mk ns k' ty :: bs) b' => if q' == q && k' == k && ty == some T && k != "c" then return .quant q (.mk (n' :: ns) k ty :: bs) b' else return .quant q (bd :: .mk ns k' ty :: bs) b'
      | r => return .quant q [bd] r
  | _ =>
  let (c, args) := e.getAppFnArgs
  match c, args with
  | ``Eq, #[_, a, b] => return .bin "=" (← ofExpr a) (← ofExpr b)
  | ``Ne, #[_, a, b] => return .bin "≠" (← ofExpr a) (← ofExpr b)
  | ``Iff, #[a, b] => return .bin "↔" (← ofExpr a) (← ofExpr b)
  | ``And, #[a, b] => return .bin "∧" (← ofExpr a) (← ofExpr b)
  | ``Prod, #[a, b] => return .bin "×" (← ofExpr a) (← ofExpr b)
  | ``Function.comp, #[_, _, _, f, g] => return .bin "∘" (← ofExpr f) (← ofExpr g)
  | ``HMul.hMul, #[_, _, _, _, a, b] => return .bin "*" (← ofExpr a) (← ofExpr b)
  | ``Mul.mul, #[_, _, a, b] => return .bin "*" (← ofExpr a) (← ofExpr b)
  | ``HAdd.hAdd, #[_, _, _, _, a, b] => return .bin "+" (← ofExpr a) (← ofExpr b)
  | ``OfNat.ofNat, #[_, n, _] => ofExpr n
  | ``Subtype, #[t, .lam n _ b _] => withLocalDeclD n t fun x => do return .quant .set [.mk [← name n] "" (some (← ofExpr t))] (← ofExpr (b.instantiate1 x))
  | ``Exists, #[t, .lam n _ b _] => withLocalDeclD n t fun x => do return .quant .ex [.mk [← name n] "" (some (← ofExpr t))] (← ofExpr (b.instantiate1 x))
  | _, _ =>
    if let .fvar f := e.getAppFn then
      let h := Tm.v (← local' f)
      let as ← args.toList.mapM ofExpr
      return ← fvarApp h (← inferType (.fvar f)) as
    if c == .anonymous then throwError "no words"
    let info ← getFunInfoNArgs e.getAppFn args.size
    let kinds := info.paramInfo.map (·.binderInfo)
    let as ← (args.toList.zipIdx.filter fun (_, i) => (kinds[i]?.map (·.isExplicit)).getD true).mapM fun (a, _) => ofExpr a
    let names := (← getConstInfo c).type.getForallBinderNames
    -- a function in a structure, such as a homomorphism, applied to an element. Only `Generated.lean` needs this.
    if c == `UniversalAlgebra.Hom.toFun && args.size > 7 then return .app (← ofExpr args[6]!) (← (args.toList.drop 7).mapM ofExpr)
    -- first the rows that name the model, then the short ones
    let mine := rows.filter fun r => !r.isVar && r.const == privateToUserName c
    for r in mine.filter (·.lean.contains ".ops") ++ mine.filter (!·.lean.contains ".ops") do
      if true then
        let all := r.explicit || r.isDot
        let given ← if r.explicit then (try some <$> args.toList.zipIdx.mapM (fun (a, i) => if r.pats[i]? == some "_" then pure .hole else ofExpr a) catch _ => pure none)
          else if r.isDot then (try some <$> (args.toList.drop 1).mapM ofExpr catch _ => pure none) else pure (some as)
        -- an implicit structure is worth showing only where the row says so
        if let some given := given then if !r.explicit || r.lean.contains ".ops" then
          if let some (xs, rest) := matchRow r given then
            let _ := all
            let ex ← if r.extra == "" then pure none else match names.zip args.toList |>.find? (·.1.toString == r.extra) with
              | some (_, a) => try some <$> ofExpr a catch _ => pure none | none => pure none
            let h := Tm.voc r.m "" ex xs
            return applied h rest
    let env ← getEnv
    if let some info ← getProjectionFnInfo? c then if let some self := args[info.numParams]? then
      -- a class whose object is not the one that Lean would find: name the object
      let lost ← if info.fromClass then try (do
          match ← synthInstance? (← inferType self) with | some i => return !(← isDefEq i self) | none => return true)
        catch _ => pure true else pure false
      if isParentField env c && args.size == info.numParams + 1 && (lost || !info.fromClass) then return .up (← ofExpr self) c.getString!
      if lost then
        let mut o := self
        while o.getAppFn.isConst && isParentField env o.getAppFn.constName! do o := o.appArg!
        let h := Tm.dot (← ofExpr o) c.getString!
        return if as.isEmpty then h else .app h as
    let n := c.toString
    return if as.isEmpty then .op n else .app (.op n) as
where
  -- a variable that the source cannot name has no words
  local' (f : FVarId) : MetaM String := do
    let n ← f.getUserName
    if n.hasMacroScopes || ((← getLCtx).findFromUserName? n).map (·.fvarId) != some f then throwError "a variable without a name"
    return n.toString
  unfoldAbbrev (ty : Expr) : MetaM Expr := do let t := ty.consumeMData; if t.isForall then return t else whnfR t
  /-- after `n` arguments, is this a class of algebras or a set of clauses? -/
  isSetAfter (ty : Expr) : Nat → MetaM Bool
    | 0 => do
      let ty := ty.consumeMData
      if let .const k _ := ty.getAppFn then return setTypes.contains k
      let .forallE _ d b .default := ty | return false
      return b == .sort .zero && (d.getAppFn.constName?.map clauseTypes.contains).getD false
    | n+1 => do match ty.consumeMData with | .forallE _ _ b .default => isSetAfter b n | _ => return false
  fvarApp (h : Tm) (ty : Expr) (as : List Tm) : MetaM Tm := do
    if as.isEmpty then return h
    if let .const k _ := ty.consumeMData.getAppFn then
      if let some r := rows.find? (fun r => r.isVar && r.on == k) then if as.length + 1 == r.arity then return .voc r.m "" none (h :: as)
    if ← isSetAfter ty (as.length - 1) then
      if let some a := as.getLast? then if a != .slot then
        return .voc "isIn" "" none [← fvarApp h ty as.dropLast, a]
    -- tuples, families of sets and members of a product are printed with an index
    if let i :: rest := as then
      let t ← whnfCore (← unfoldAbbrev ty)
      if let .forallE _ d r bi := t then
        if bi != .default then
          return ← withLocalDeclD `x d fun x => fvarApp h (r.instantiate1 x) as
        let digit := match i with | .num _ => true | _ => false
        let fam := match r with | .sort l => !l.isZero && !d.isSort | _ => false
        let short := match h with | .v n => n.length == 1 | _ => true
        if !digit && (fam || (short && r.hasLooseBVars && !d.isSort) || (← whnfR d).isAppOf ``Fin) then
          return ← withLocalDeclD `x d fun x => fvarApp (.sub h i) (r.instantiate1 x) rest
    return .app h as

/-- a term all of whose parts have a notation -/
partial def Tm.words : Tm → Bool
  | .op _ | .code _ | .prf _ | .slot => false
  | .voc _ _ _ as | .tup as | .pair as => as.all fun a => a == .slot || a.words
  | .app f as => f.words && as.all Tm.words
  | .sub a b | .bin _ a b | .asc a b | .letI a b => a.words && b.words
  | .not a | .dot a _ | .up a _ | .sect a => a.words | .quant .. => false | _ => true

/-! ## Terms of the source -/

/-- what a name in the source stands for -/
inductive Hd | const (c : Name) | loc (n : String) (i : ContextInfo × TermInfo) deriving Inhabited

def headOf (s : Syntax) : M (Option Hd) := do
  let cx ← read
  for i in (← entries s).reverse do
    let r ← metaAt i fun e => do
      match e.consumeMData with
      | .const c _ => return some (Sum.inl c)
      | .fvar f => return some (Sum.inr ((← f.getDecl).isAuxDecl, (← f.getUserName).eraseMacroScopes))
      | _ => return none
    match r with
    | some (.inl c) => return some (.const c)
    | some (.inr (aux, n)) =>
      -- the name of the declaration itself, inside its own body
      if aux || (cx.cur != .anonymous && cx.cur.toString.endsWith ("." ++ n.toString) && cx.env.contains cx.cur && n.toString.length > 2) then return some (.const cx.cur)
      return some (.loc (← textOf s) i)
    | none => pure ()
  return none

def inEnv (k : MetaM α) : M α := do
  let cx ← read
  try
    let (a, _) ← liftM (m := IO) ((k.run').toIO { fileName := "", fileMap := default } { env := cx.env })
    return a
  catch e => throw (toString e)

/-- is there a `·` that belongs to these brackets? -/
partial def cdotIn (s : Syntax) : Bool :=
  s.getKind == ``Parser.Term.cdot || (s.getKind != ``Parser.Term.paren && s.getArgs.any cdotIn)
partial def Tm.hasCdot : Tm → Bool
  | .cdot => true
  | .voc _ _ _ as | .tup as | .pair as => as.any Tm.hasCdot | .app f as => f.hasCdot || as.any Tm.hasCdot
  | .sub a b | .bin _ a b | .asc a b | .letI a b => a.hasCdot || b.hasCdot
  | .not a | .dot a _ | .up a _ => a.hasCdot | .quant _ _ b => b.hasCdot | _ => false

def opOf (s : Syntax) : Option Op := match s with
  | .atom _ v => opL v.trimAscii.toString | _ => none

/-- the type in `: X` -/
def typeOf (s : Syntax) : Option Syntax := match s.getKind with
  | ``Parser.Term.typeSpec => some s[1]
  | _ => match s.getArgs with | #[t] => if t.getKind == ``Parser.Term.typeSpec then some t[1] else none | _ => none
mutual
partial def tm (s : Syntax) : M Tm := do
  let k := s.getKind
  let args := s.getArgs
  let code : M Tm := do return .code (← textOf s)
  unless k == `ident || k == ``Parser.Term.paren || k == ``Parser.Term.hole do
    if ← isPrf s then return .prf (← textOf s)
  if k == `ident then
    if ← isPrf s then
      match ← headOf s with | some (.loc ..) => pure () | _ => return .prf (← textOf s)
  match k with
  | `ident | ``Parser.Term.dotIdent | ``Parser.Term.proj | ``Parser.Term.explicit | ``Parser.Term.explicitUniv => headApp s []
  | ``Parser.Term.app =>
    let as := args[1]!.getArgs.toList
    if as.any fun a => a.getKind == ``Parser.Term.namedArgument || a.getKind == ``Parser.Term.ellipsis then return ← code
    headApp args[0]! as (some s)
  | ``Parser.Term.cdot => return .cdot
  | ``Parser.Term.paren =>
    let t ← tm args[1]!
    if !cdotIn args[1]! then return t
    -- Lean reads `·` up to the nearest bracket, so no bracket may come between
    let flat (l : List Tm) := l.all fun a => a == .cdot || !a.hasCdot
    match t with
    | .bin _ a b => if flat [a, b] then return .sect t else code
    | .app f as => if !f.hasCdot && flat as then return .sect t else code
    | .sub f i => if !f.hasCdot && flat [i] then return .sect t else code
    | _ => code
  | `num => return .num (← textOf s)
  | ``Parser.Term.hole =>
    -- what Lean put there, where it has a notation
    let env := (← read).env
    for i in (← entries s).reverse do
      let r ← try metaAt i fun e => do
          if e.hasExprMVar || (← isProof e) || (← inferType e).isSort || (← isType e) then return none
          let t ← withEnv env (ofExpr e)
          return some t
        catch _ => pure none
      if let some t := r then if t.words then return .filled t
    return .hole
  | ``Parser.Term.arrow => return .bin (if ← isStmt s then "⇒" else "→") (← tm args[0]!) (← tm args[2]!)
  | ``Parser.Term.depArrow => return .quant (if ← isStmt s then .all else .pi) (← spread args[0]! (← binder args[0]!)) (← tm args[2]!)
  | ``Parser.Term.forall =>
    let ty ← match args[2]!.getArgs with | #[t] => some <$> tm t[1] | _ => pure none
    let bs ← looseBinders args[1]!.getArgs.toList ty true
    let b ← tm args[4]!
    return .quant (if ← isStmt s then .all else .pi) bs b
  | `«term∃_,_» =>
    let e := args[1]![0]
    let bs ← if e.getKind == ``Lean.unbracketedExplicitBinders then do
        let ty ← match e[1].getArgs with | #[_, t] => some <$> tm t | _ => pure none
        looseBinders (e[0].getArgs.toList.map (·[0])) ty true
      else e.getArgs.toList.flatMapM fun b => do
        looseBinders (b[1].getArgs.toList.map (·[0])) (some (← tm b[3])) false
    return .quant .ex bs (← tm args[3]!)
  | `Lean.«term∃__,_» =>
    unless args[2]!.getKind == `Lean.«binderPred∈_» do return ← code
    return .quant .ex [.mk [← textOf args[1]!] "m" (some (← tm args[2]![1]))] (← tm args[4]!)
  | `Lean.«term∀__,_» =>
    unless args[2]!.getKind == `Lean.«binderPred∈_» do return ← code
    return .quant .all [.mk [← textOf args[1]!] "m" (some (← tm args[2]![1]))] (← tm args[4]!)
  | ``Parser.Term.fun =>
    let f := args[1]!
    unless f.getKind == ``Parser.Term.basicFun do return ← code
    -- `fun x : X => …`
    let all? ← if f[1].isNone then pure none else match typeOf f[1] with | some t => some <$> tm t | none => return ← code
    let mut bs : List Bd := []
    for b in f[0].getArgs do
      match b.getKind with
      | `ident | ``Parser.Term.hole => bs := bs ++ [.mk [← textOf b] "" none]
      | ``Parser.Term.typeAscription =>
        let ns := if b[1].getKind == ``Parser.Term.app then b[1][0] :: b[1][1].getArgs.toList else [b[1]]
        unless ns.all (·.isIdent) do return ← code
        bs := bs ++ [.mk (← ns.mapM textOf) "" (some (← tm b[3][0]))]
      | ``Parser.Term.implicitBinder | ``Parser.Term.strictImplicitBinder => bs := bs ++ [← binder b]
      | _ => return ← code
    if let some t := all? then bs := bs.map fun | .mk n "" none => .mk n "" (some t) | b => b
    return .quant .lam bs (← tm f[3])
  | `«term{_:_//_}» =>
    let ty ← match args[2]!.getArgs with | #[_, t] => some <$> tm t | _ => pure none
    return .quant .set [.mk [← textOf args[1]!] "" ty] (← tm args[4]!)
  | `UniversalAlgebra.CompleteOrder.«term⊤» => return .voc "signTop" "" none []
  | `UniversalAlgebra.CompleteOrder.«term⊥» => return .voc "signBot" "" none []
  | ``Parser.Term.anonymousCtor => return .tup (← args[1]!.getSepArgs.toList.mapM tm)
  | ``Parser.Term.tuple => return .pair ((← tm args[1]![0]) :: (← args[1]![2].getSepArgs.toList.mapM tm))
  | ``Parser.Term.typeAscription => return .asc (← tm args[1]!) (← tm args[3]![0])
  | ``Parser.Term.letI =>
    let d := args[2]![0]
    unless d.getKind == ``Parser.Term.letIdDecl && d[0][0].getKind == hygieneInfoKind do return ← code
    return .letI (← tm d[4]) (← tm args[4]!)
  | ``Parser.Term.type | ``Parser.Term.prop | ``Parser.Term.sort => return .sort (← textOf s)
  | `«term[_]» => if args[1]!.getArgs.isEmpty then return .op "[]" else code
  | `«term¬_» => return .not (← tm args[1]!)
  | _ =>
    if let some n := k.components.getLast? then if n.toString.endsWith "_»" || n.toString.endsWith "_" || true then
      if args.size == 3 then if let some o := opOf args[1]! then return .bin o.lean (← tm args[0]!) (← tm args[2]!)
    code

/-- names with one set; where the source gives none, the set that Lean found -/
partial def looseBinders (xs : List Syntax) (ty : Option Tm) (fill : Bool) : M (List Bd) := do
  let mut out : List Bd := []
  for x in xs do
    let b ← if x.isIdent || x.getKind == ``Parser.Term.hole then do
        let t ← match ty with | some t => pure (some t) | none => if fill then guess x else pure none
        pure (Bd.mk [← textOf x] "" t)
      else binder x
    if b.ty.isNone && b.names.length ≥ 1 && !x.isIdent && fill then
      out := out ++ (← spread x b); continue
    match out.getLast?, b with
    | some (.mk ns k t), .mk ms k' t' => if k == k' && t == t' && k != "c" then out := out.dropLast ++ [.mk (ns ++ ms) k t] else out := out ++ [b]
    | none, _ => out := out ++ [b]
  return out
partial def guess (x : Syntax) : M (Option Tm) := do
  let nm ← textOf x
  for i in (← entries x) do
    let env := (← read).env
    let get (e : Expr) : MetaM (Option Tm) := do
      let .fvar f := e | return none
      unless (← f.getUserName).eraseMacroScopes.toString == nm do return none
      try
        let t ← withEnv env (do ofExpr (← inferType e))
        return some t
      catch _ => return none
    let r ← try metaAt i get catch _ => pure none
    if let some t := r then
      let rec ok : Tm → Bool | .app (.op _) _ => false | .op _ => false | _ => true
      if ok t then return some t
  return none
partial def binder (s : Syntax) : M Bd := do
  let names (n : Syntax) : M (List String) := n.getArgs.toList.mapM textOf
  let typ (t : Syntax) (_ : Syntax) : M (Option Tm) := do
    if t.getArgs.size ≥ 2 then some <$> tm t[1] else pure none
  match s.getKind with
  | ``Parser.Term.explicitBinder =>
    unless s[3].isNone do throw "a default value"
    return .mk (← names s[1]) "" (← typ s[2] s[1])
  | ``Parser.Term.implicitBinder => return .mk (← names s[1]) "i" (← typ s[2] s[1])
  | ``Parser.Term.strictImplicitBinder => return .mk (← names s[1]) "s" (← typ s[2] s[1])
  | ``Parser.Term.instBinder =>
    let n ← textOf s[1][0]
    return .mk (if s[1].isNone then [] else [n]) "c" (some (← tm s[2]))
  | k => throw s!"no words for the binder {k}"

/-- a binder without a set: the sets that Lean found, one group for each set -/
partial def spread (s : Syntax) (b : Bd) : M (List Bd) := do
  if b.ty.isSome || b.kind == "c" then return [b]
  let mut out : List Bd := []
  for x in s[1].getArgs do
    let t ← guess x
    let n ← textOf x
    match out.getLast? with
    | some (.mk ns k t') => if t' == t then out := out.dropLast ++ [.mk (ns ++ [n]) k t] else out := out ++ [.mk [n] b.kind t]
    | none => out := [.mk [n] b.kind t]
  return out

/-- a name with its arguments -/
partial def headApp (f : Syntax) (args : List Syntax) (whole : Option Syntax := none) : M Tm := do
  let whole := whole.getD f
  let mut explicit := false; let mut us := ""; let mut h := f
  if h.getKind == ``Parser.Term.explicit then explicit := true; h := h[1]
  if h.getKind == ``Parser.Term.explicitUniv then us := ← textOf h[2]; h := h[0]
  let code : M Tm := do return .code (← textOf whole)
  let as ← args.mapM tm
  -- `obj`: the object of `x.f`, the structure that it is an element of, and the name `f`
  let finish (c : Name) (obj : Option (Tm × Option Name × String)) (as : List Tm) (src : String) : M Tm := do
    -- where the object of `x.f` goes among the arguments
    let given := as; let env := (← read).env
    let (as, hidden) ← match obj with
      | none => pure (as, false)
      | some (o, ty, _) =>
        if explicit then return ← code
        let i? ← inEnv do
          let ps ← explicitParams c
          -- an abbreviation such as `Cut P` for a set `{x // …}`: from `Subtype.val x` Lean would find
          -- the set written out, from `x.val` it finds the abbreviation
          if ty.any (· != ``Subtype) && c.getPrefix == ``Subtype then return none
          return ps.findIdx? fun (_, t) => t.getAppFn.constName? == some (privateToUserName c).getPrefix
        let some i := i? | pure (o :: as, true)
        if as.length < i then return ← code
        let o := match ty with | some k => (pathUp env c.getPrefix k).foldl .up o | none => o
        pure (as.take i ++ [o] ++ as.drop i, false)
    let ex ← match rows.find? (fun r => !r.isVar && r.const == privateToUserName c && r.extra != "") with
      | none => pure none
      | some r =>
        -- in `p.quotient.toObj` the term `p.quotient` is a part of what stands here
        let has (e : Expr) : Option Expr := e.find? fun e => e.getAppFn.isConstOf c && e.getAppNumArgs > 0
        match ← exprAt whole fun e => (has e).isSome || e.isConstOf c with
        | none => pure none
        | some i =>
          let env := (← read).env
          metaAt i fun e => do
            let e := (has e).getD e
            let ns := (← withEnv env (getConstInfo c)).type.getForallBinderNames
            match ns.zip e.getAppArgs.toList |>.find? (·.1.toString == r.extra) with
            | some (_, a) => try some <$> withEnv env (ofExpr a) catch _ => pure none | none => pure none
    if let some t := vocab c explicit obj.isSome us ex as (dotOnly := hidden) (untyped := (← read).untyped) then return t
    if hidden then if let some (o, _, f) := obj then
      if us != "" then return ← code
      return if given.isEmpty then .dot o f else .app (.dot o f) given
    if explicit || us != "" then return ← code
    let hd := Tm.op (if obj.isSome then (privateToUserName c).toString else src)
    return if as.isEmpty then hd else .app hd as
  let loc (n : String) (i : ContextInfo × TermInfo) (as : List Tm) : M Tm := do
    let env := (← read).env
    metaAt i fun e => do let t ← inferType e; withEnv env (ofExpr.fvarApp (.v n) t as)
  match h.getKind with
  | `ident =>
    match ← headOf h with
    | some (.const c) =>
      -- inside its own body a name does not take the arguments that come from `variable`
      let own ← if c != (← read).cur || !rows.any (·.const == privateToUserName c) then pure [] else do
        match ← exprAt h (·.consumeMData.isFVar) with
        | none => pure []
        | some i =>
          let env := (← read).env
          metaAt i fun e => do
            let n (ty : Expr) : MetaM (List Name) := forallTelescope ty fun xs _ => xs.toList.filterMapM fun x => do
              let d ← x.fvarId!.getDecl; return if d.binderInfo == .default then some d.userName else none
            let mine ← n (← inferType e)
            let whole ← withEnv env (do n (← getConstInfo c).type)
            return (whole.take (whole.length - mine.length)).map fun x => Tm.auto (.v x.toString)
      finish c none (own ++ as) (← textOf h)
    | some (.loc n i) => if explicit || us != "" then code else loc n i as
    | none =>
      -- a chain of projections
      let cs := h.identComponents
      let some (_, stop) := rng h | code
      let _ := stop
      let mut cur : Option Tm := none; let mut k := 0
      let mut ty : Option Name := none
      let result (c : Name) : M (Option Name) := try inEnv do forallTelescope (← getConstInfo c).type fun _ b => structOf b catch _ => pure none
      let some first := cs.head? | code
      for n in List.range cs.length do
        let some a := first.getPos? | break
        let some b := (cs[n]!).getTailPos? | break
        let pre := Syntax.node (.synthetic a b) `x #[]
        match ← headOf pre with
        | some (.const c) => cur := some (← finish' c (← textOf pre)); ty ← result c; k := n + 1; break
        | some (.loc n' i) => cur := some (← loc n' i []); ty ← typeAt i; k := n + 1; break
        | none => pure ()
      let some start := cur | code
      let mut t := start
      let rest := cs.drop k
      for (x, j) in rest.zipIdx do
        let some (.const c) ← headOf x | return ← code
        t ← finish c (some (t, ty, ← textOf x)) (if j + 1 == rest.length then as else []) ""
        ty ← result c
      return t
  | ``Parser.Term.dotIdent =>
    let some (.const c) ← headOf h | code
    finish c none as ""  >>= fun t => pure (dotName c t)
  | ``Parser.Term.proj =>
    let some (.const c) ← headOf h[2] | code
    let ty ← match ← exprAt h[0] (!·.isMVar) with | some i => typeAt i | none => pure none
    finish c (some (← tm h[0], ty, ← textOf h[2])) as ""
  | ``Parser.Term.paren =>
    let t ← tm h[1]
    if as.isEmpty then return t
    return .app t as
  | ``Parser.Term.typeAscription => return .app (← tm h) as
  | _ => code
where
  typeAt (i : ContextInfo × TermInfo) : M (Option Name) := do
    let env := (← read).env
    try metaAt i fun e => do let t ← inferType e; withEnv env (structOf t) catch _ => pure none
  finish' (c : Name) (src : String) : M Tm := do
    return (vocab c false false "" none []).getD (.op src)
  dotName (c : Name) : Tm → Tm | .op "" => .op (privateToUserName c).toString | .app (.op "") as => .app (.op (privateToUserName c).toString) as | t => t
end

/-! ## Declarations -/

def bn (s : Syntax) : M (List Bn) := do
  let b ← binder s
  if b.ty.isNone then return (← spread s b).map fun b => { bd := b }
  -- an assumption is a binder whose set is a statement
  let ty? := match s.getKind with
    | ``Parser.Term.instBinder => none | _ => if s[2].getArgs.size ≥ 2 then some s[2][1] else none
  let hyp ← match ty? with | some t => isStmt t | none => pure false
  if hyp && b.names.length != 1 then throw "two assumptions in one binder"
  return [{ bd := b, role := if hyp then .hyp else .el }]

/-- the left side of a definition: the notation with the declared variables -/
def lhsOf (c : Name) (isInd : Bool := false) : M Tm := do
  let cx ← read
  let (names, dot) ← inEnv do
    let ps ← explicitParams c
    let _ := isInd
    return (ps.map (·.1), ps.head?.any fun (_, t) => t.getAppFn.constName? == some (privateToUserName c).getPrefix)
  let as := names.map fun n => if n.hasMacroScopes || n.isInternal then Tm.slot else .v n.toString
  let ex ← match rows.find? (fun r => !r.isVar && r.const == privateToUserName c && r.extra != "") with
    | none => pure none
    | some r => pure (some (Tm.v r.extra))
  -- arguments after the first unnamed one are left out
  let as := as.takeWhile (· != .slot) ++ (as.dropWhile (· != .slot)).map fun _ => .slot
  let nm := (privateToUserName c).replacePrefix cx.ns .anonymous |>.toString
  return (vocab c false dot "" ex as).getD (if as.isEmpty then .op nm else .app (.op nm) as)
/-- replace the dots of the left side by the patterns -/
def fillSlots (t : Tm) (ps : List Tm) : Tm := match t with
  | .voc m us ex as => .voc m us ex (go as ps).1 | .app f as => match f with
    | .voc m us ex bs => let (bs, ps) := go bs ps; .app (.voc m us ex bs) (go as ps).1
    | f => .app f (go as ps).1
  | t => t
where go : List Tm → List Tm → List Tm × List Tm
  | [], ps => ([], ps) | .slot :: as, p :: ps => let (x, r) := go as ps; (p :: x, r) | a :: as, ps => let (x, r) := go as ps; (a :: x, r)

partial def Tm.hasCode : Tm → Bool
  | .code _ => true
  | .voc _ _ _ as | .tup as | .pair as => as.any Tm.hasCode | .app f as => f.hasCode || as.any Tm.hasCode
  | .sub a b | .bin _ a b | .asc a b | .letI a b => a.hasCode || b.hasCode
  | .not a | .dot a _ | .up a _ | .sect a => a.hasCode | .quant _ bs b => b.hasCode || bs.any fun | .mk _ _ t => (t.map Tm.hasCode).getD false
  | _ => false

def docOf (s : Syntax) : M (Option String) := do
  if s.isNone then return none
  let t := (← textOf s).toList
  return some (String.ofList ((t.drop 3).take (t.length - 5))).trimAscii.toString
def programTypes (e : Expr) : Bool := e.getUsedConstants.any fun c => (`Lean).isPrefixOf c

partial def findNode (k : Name → Bool) (s : Syntax) : Option Syntax :=
  if k s.getKind then some s else s.getArgs.findSome? (findNode k)

/-- results that a proof names -/
partial def namesIn (s : Syntax) : List Syntax :=
  if s.isIdent || s.getKind == ``Parser.Term.dotIdent then [s] else s.getArgs.toList.flatMap namesIn
/-- how a proof goes, for the reader only: the induction and the results it names -/
def sketchOf (val : Syntax) : M String := do
  let env := (← read).env
  let src ← textOf val
  if src.trimAscii.toString == ":= rfl" then return "By definition."
  let mut used : List String := []
  for x in namesIn val do
    let cs := if x.isIdent then x :: x.identComponents else [x]
    for c in cs do
      if let some (.const n) ← headOf c then
        if (env.find? n matches some (.thmInfo _)) && (`UniversalAlgebra).isPrefixOf (privateToUserName n) && n != (← read).cur then
          let t := "\\leanuses{" ++ (privateToUserName n).toString ++ "}"
          unless used.contains t do used := used ++ [t]
  let ind := match findNode (· == ``Parser.Tactic.induction) val with
    | some i => (i.getArgs.toList.flatMap namesIn).head? | none => none
  let ind ← match ind with | some i => do pure s!"induction on ${varTex (← textOf i)}$" | none => pure ""
  let l := match used with | [] => "" | [a] => a | _ => ", ".intercalate used.dropLast ++ " and " ++ used.getLastD ""
  return match ind == "", l == "" with
    | true, true => "" | false, true => cap ind ++ "." | true, false => "From " ++ l ++ "." | _, _ => cap ind ++ ", with " ++ l ++ "."

structure DI where
  d : Syntax
  full : Name
  base : String → Body → Item
def tyOf (sig : Syntax) : M (Option Tm) := do
  match typeOf sig[1] with | some t => some <$> tm t | none => return none
def binders (s : Syntax) : M (List Bn) := s.getArgs.toList.flatMapM bn

def structField (f : Syntax) : M Fld := do
  unless f.getKind == ``Parser.Command.structSimpleBinder && f[3].isNone && f[2][0].isNone do throw "a field with no place in the format"
  let some t := typeOf f[2][1] | throw "a field without a type"
  let name ← textOf f[1]; let prop ← isStmt t; let val ← tm t; let doc ← docOf f[0][0]
  return { name, prop, val, doc }
def structItem (i : DI) : M Item := do
  let d := i.d
  let kind ← textOf d[0]
  let bs ← binders d[2][0]
  let ty ← tyOf d[2]
  let isP := ty == some (.sort "Prop")
  unless isP || ty.isNone do throw "a structure with a given universe"
  let ext ← match d[3].getArgs with | #[e] => e[1].getSepArgs.toList.mapM fun p => tm p[1] | _ => pure []
  let fs ← match d[4].getArgs with | #[_, _, f] => f[0].getArgs.toList.mapM structField | _ => pure []
  let l ← lhsOf i.full
  return i.base kind (.struct bs l ext isP fs)

def indRule (full : Name) (c : Syntax) : M Rule := do
  let bns ← binders c[4][0]
  let ty ← tyOf c[4]
  let nm := c[3].getId
  let l ← lhsOf (full ++ nm)
  let doc ← docOf c[2][0]
  return { name := nm.toString, bns, ty, shows := if ty.isSome then none else some l, doc }
def indItem (i : DI) : M Item := do
  let bs ← binders i.d[2][0]
  let ty ← tyOf i.d[2]
  let rs ← i.d[4].getArgs.toList.mapM (indRule i.full)
  let l ← lhsOf i.full
  return i.base "inductive" (.ind bs l ty rs)

def eqn (lhs : Tm) (a : Syntax) : M (List Tm × Tm × Tm) := do
  unless a[1].getArgs.size == 1 do throw "several patterns in one case"
  let ps ← a[1][0].getSepArgs.toList.mapM tm
  let r ← tm a[3]
  return (ps, fillSlots lhs ps, r)
/-- a field that is shown, or its Lean text -/
def whereField (f : Syntax) : M (Sum Fld String) := do
  let src ← textOf f
  let name ← textOf f[0]
  let v := f[1][2][2]
  let plain := f[1][0].getArgs.all fun a => a.isIdent || a.getKind == ``Parser.Term.hole
  unless f[1][2].getKind == ``Parser.Term.structInstFieldDef && f[1][1].isNone && plain do return .inr src
  if v.getKind == ``Parser.Term.byTactic then return .inr src
  if ← isPrf v then return .inr src
  let t ← tm v
  if t.hasCode then return .inr src
  let args ← f[1][0].getArgs.toList.mapM textOf
  return .inl { name, args, val := t }
def defItem (i : DI) (kind : String) (sig val : Syntax) : M Item := do
  let bs ← binders sig[0]
  let ty ← tyOf sig
  let lhs ← lhsOf i.full
  -- missing arguments of a function are shown only where equations fill them
  -- and one that comes from the type, not from the header (`def f (x) := g`), is not an argument of the left side
  let own := bs.flatMap (·.bd.names)
  let mine : Tm → Bool | .v n => own.contains n | _ => false
  let lhs := match lhs with
    | .voc "isIn" _ _ [h, a] => if mine a || val.getKind == ``Parser.Command.declValEqns then lhs else h
    | .voc "Axm" _ _ (h@(.voc ..) :: as) => if as.any mine || val.getKind == ``Parser.Command.declValEqns then lhs else h
    | .voc m us ex as => if val.getKind != ``Parser.Command.declValEqns && (rowM m).any (·.fn != "") then .voc m us ex ((as.reverse.takeWhile (!mine ·)).map (fun _ => Tm.slot) ++ as.reverse.dropWhile (!mine ·)).reverse else lhs
    | l => l
  let trim (voc : Bool) (as : List Tm) := if voc || as.any mine then (as.reverse.dropWhile (!mine ·)).reverse else as.filter (· != .slot)
  let lhs := if val.getKind == ``Parser.Command.declValEqns then lhs else match lhs with
    | .app h as => let as := trim (h matches .voc ..) as; if as.isEmpty then h else .app h as | l => l
  let src ← textOf val
  let raw := i.base kind (.raw bs lhs ty src)
  -- an instance that is a statement is a theorem
  if kind == "instance" then
    if let some t := typeOf sig[1] then if ← isStmt t then
      let sk ← sketchOf val
      return { i.base kind (.thm bs (ty.getD .hole) src) with sketch := sk }
  match val.getKind with
  | ``Parser.Command.declValSimple =>
    if val[1].getKind == ``Parser.Term.byTactic || !val[3].isNone then return raw
    let v ← withReader (fun c => { c with untyped := ty.isNone }) (tm val[1])
    if v.hasCode then return raw
    return i.base kind (.df bs lhs ty (ty == some (.sort "Prop")) v)
  | ``Parser.Command.declValEqns =>
    let es ← val[0][0][0].getArgs.toList.mapM (eqn lhs)
    if es.any fun (ps, _, r) => r.hasCode || ps.any Tm.hasCode then return raw
    return i.base kind (.eqs bs lhs ty es)
  | ``Parser.Command.whereStructInst =>
    let mut fs : List Fld := []; let mut rest := ""
    for f in val[1][0].getSepArgs do
      if f.isNone || f.getArgs.isEmpty then continue
      match ← whereField f with
      | .inl x => fs := fs ++ [x]
      | .inr t => rest := rest ++ (if rest == "" then "  " else "\n  ") ++ t
    if fs.isEmpty then return raw
    return i.base kind (.wher bs lhs ty fs rest)
  | k => throw s!"no words for {k}"

def declItem (stx : Syntax) : M Item := do
  let cx ← read
  let mods := stx[0]; let d := stx[1]
  let doc ← docOf mods[0]
  let attr ← match findNode (· == ``Parser.Term.attributes) mods with | some a => textOf a[1] | none => pure ""
  let vis ← textOf mods[2]
  unless vis == "" || vis == "private" do throw s!"no place for {vis}"
  unless (mods.getArgs.toList.drop 3).all (·.isNone) do throw "a modifier with no place in the format"
  let isInst := d.getKind == ``Parser.Command.instance
  if isInst && d[3].isNone then throw "an instance without a name"
  let idS := if isInst then d[3][0] else d[1]
  let short := idS[0].getId
  let some full := [cx.ns ++ short, mkPrivateName cx.env (cx.ns ++ short)].find? cx.env.contains | throw s!"{short} is not in the file"
  let some ci := cx.env.find? full | throw "?"
  if programTypes ci.type then throw "part of a program that writes Lean declarations"
  let i : DI := { d, full, base := fun kind body => { kind, name := short.toString, attr, priv := vis != "", doc, body } }
  -- `deriving`, the last part of a type or definition
  let last ← textOf ((d.getArgs.find? (·.isOfKind ``Parser.Command.optDeriving)).getD (d.getArgs.back?.getD .missing))
  let deriv := if last.startsWith "deriving" then (last.drop 8).trimAscii.toString else ""
  let i := { i with base := fun kind body => { i.base kind body with deriv } }
  withReader (fun c => { c with cur := full }) do
  match d.getKind with
  | ``Parser.Command.theorem =>
    let bs ← binders d[2][0]
    let some t := typeOf d[2][1] | throw "?"
    let co ← tm t
    let pr ← textOf d[3]
    let sk ← sketchOf d[3]
    return { i.base "theorem" (.thm bs co pr) with sketch := sk }
  | ``Parser.Command.definition => defItem i "def" d[2] d[3]
  | ``Parser.Command.abbrev => defItem i "abbrev" d[2] d[3]
  | ``Parser.Command.instance =>
    unless d[0][0].isNone && d[2].isNone do throw "an instance with a priority"
    defItem i "instance" d[4] d[5]
  | ``Parser.Command.structure => structItem i
  | ``Parser.Command.inductive => indItem i
  | k => throw s!"no words for {k}"

/-- the comments between two commands -/
partial def comments (s : List Char) : List Item :=
  match s.dropWhile Char.isWhitespace with
  | '-' :: '-' :: r =>
    let line := r.takeWhile (· != '\n')
    let l := (String.ofList (if line.head? == some ' ' then line.drop 1 else line)).trimAsciiEnd.toString
    let rest := r.drop line.length
    match comments rest with
    | { body := .remark "line" t, .. } :: is =>
      if ((rest.drop 1).dropWhile (· == ' ')).take 2 == ['-', '-'] then { body := .remark "line" (l ++ "\n" ++ t) } :: is
      else { body := .remark "line" l } :: { body := .remark "line" t } :: is
    | is => { body := .remark "line" l } :: is
  | '/' :: '-' :: r =>
    let t := (String.ofList r).splitOn "-/"
    { body := .remark "block" t.head!.trimAscii.toString } :: comments ("-/".intercalate t.tail).toList
  | _ => []

def command (stx : Syntax) : M (Item) := do
  let src ← textOf stx
  match stx.getKind with
  | ``Parser.Command.moduleDoc => return { body := .remark "module" (String.ofList ((src.toList.drop 3).take (src.length - 5))).trimAscii.toString }
  | ``Parser.Command.namespace => return { body := .scope "namespace" (← textOf stx[1]) }
  | ``Parser.Command.section => return { body := .scope "section" (← textOf stx[2]) }
  | ``Parser.Command.end => return { body := .scope "end" (←textOf stx[1]) }
  | ``Parser.Command.open | ``Parser.Command.universe => return { body := .cmd src }
  | ``Parser.Command.variable =>
    -- the binders come last; Lean 4.37 has a place for `public` or `private` before the word
    if stx.getNumArgs > 2 && !stx[0].isNone then return { body := .code "a variable line with a visibility" src }
    try return { body := .setting (← stx.getArgs.back!.getArgs.toList.flatMapM bn) }
    catch e => return { body := .code e src }
  | ``Parser.Command.declaration =>
    try declItem stx
    catch e => codeItem e (← docOf stx[0][0]) stx[0][0]
  | k =>
    let d := (findNode (· == ``Parser.Command.docComment) stx)
    codeItem (if k == ``Parser.Command.elab then "a command that writes Lean declarations" else s!"no words for {k}") (← match d with | some d => docOf d | none => pure none) (d.getD .missing)
where
  codeItem (why : String) (doc : Option String) (d : Syntax) : M Item := do
    let src ← textOf stx
    -- the comment is printed as text; the code follows it
    let src := match rng stx, rng d with
      | some (a, _), some (_, b) => if doc.isSome then (String.Pos.Raw.extract src ⟨b - a⟩ src.rawEndPos).trimAsciiStart.toString else src | _, _ => src
    return { doc, body := .code ((why.splitOn "\n").headD "") src }

structure Loaded where
  items : List Item
  env : Environment
  mod : Name

unsafe def loadFile (path : String) : IO (Cx × Array Syntax × Nat) := do
  let lp := ((← IO.getEnv "LEAN_PATH").getD "").splitOn ":"
  searchPathRef.set ((lp.map fun s => (⟨s⟩ : System.FilePath)) ++ [(← findSysroot) / "lib" / "lean"])
  enableInitializersExecution
  let src ← IO.FS.readFile path
  let ictx := Parser.mkInputContext src path
  let (hs, ps, ms) ← Parser.parseHeader ictx
  let opts := Elab.async.set {} false
  let (env, ms) ← processHeader hs opts ms ictx
  let s ← IO.processCommands ictx ps { Command.mkState env ms opts with infoState.enabled := true }
  for m in s.commandState.messages.toList do if m.severity == .error then throw (.userError (← m.toString))
  let mut infos : Infos := {}
  for t in s.commandState.infoState.trees do
    infos := t.foldInfo (init := infos) fun ci i acc => match i with
      | .ofTermInfo ti => match rng ti.stx with
        | some r => acc.insert r ((acc.getD r #[]).push (ci, ti)) | none => acc
      | _ => acc
  return ({ src, infos, env := s.commandState.env }, s.commands, ps.pos.byteIdx)

/-- a result of this file is cited by its number, another one by its name -/
def cites (items : List Item) : List Item := Id.run do
  let mut ns : List Name := []; let mut table : List (String × String × String) := []
  for i in items do
    match i.body with
    | .scope "namespace" n => ns := n.toName :: ns | .scope "section" _ => ns := .anonymous :: ns | .scope "end" _ => ns := ns.drop 1
    | _ => if i.name != "" then
      let full := (ns.foldr (fun l acc => acc ++ l) .anonymous) ++ i.name.toName
      table := table ++ [(full.toString, (if i.kind == "theorem" then "Lemma" else if i.kind == "instance" then "Proposition" else "Definition"), i.name)]
  return items.map fun i => { i with sketch := "\\lean".intercalate ((i.sketch.splitOn "\\leanuses{").zipIdx.map fun (p, k) =>
    if k == 0 then p else
    let n := (p.splitOn "}").headD ""; let r := "}".intercalate ((p.splitOn "}").drop 1)
    match table.lookup n with
    | some (w, s) => if (table.filter (·.2.2 == s)).length == 1 then "cite{" ++ w ++ "}{" ++ s ++ "}" ++ r else "name{" ++ s ++ "}" ++ r
    | none => "name{" ++ (if n.startsWith "UniversalAlgebra." then (n.drop "UniversalAlgebra.".length).toString else n) ++ "}" ++ r) }

unsafe def readLean (path : String) : IO (List Item × Cx) := do
  let (cx, cmds, start) ← loadFile path
  let text (a b : Nat) := String.Pos.Raw.extract cx.src ⟨a⟩ ⟨b⟩
  let mut pos := start
  let mut items : List Item := [{ body := .header (text 0 start).trimAscii.toString }]
  -- text between the header and the first command
  let mut ns : List (List Name) := []
  -- the models of the `variable` lines, for each open section
  let mut algs : List Style := [{}]
  for c in cmds do
    if Parser.isTerminalCommand c then continue
    let some (a, b) := rng c | continue
    items := items ++ comments (text pos a).toList
    pos := b
    let cur := ns.foldr (fun l acc => l.foldl (· ++ ·) acc) .anonymous
    let r ← ((command c).run { cx with ns := cur }).run
    match r with
    | .ok i =>
      let st := algs.headD {}
      items := items ++ [{ i with src := text a b, algs := st.algs, sets := st.sets }]
      if let .setting bs := i.body then
        let new := bs.flatMap fun b => b.bd.names.filterMap fun n => b.bd.ty.map fun t => (n, t)
        algs := { st.bind (bs.map (·.bd)) with sets := new.reverse ++ st.sets } :: algs.drop 1
    | .error e => items := items ++ [{ body := .code e (text a b) }]
    match c.getKind with
    | ``Parser.Command.namespace => ns := [c[1].getId] :: ns; algs := algs.headD {} :: algs
    | ``Parser.Command.section => ns := [] :: ns; algs := algs.headD {} :: algs
    | ``Parser.Command.end => ns := ns.drop 1; algs := algs.drop 1
    | _ => pure ()
  items := items ++ comments (text pos cx.src.utf8ByteSize).toList
  return (cites items, cx)
end TwoWay
