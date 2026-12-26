import Mathlib.Order.Lattice
import RoundTrip
/-! How far the trial's small grammar reaches: every theorem written in `Mathlib/Order/Lattice.lean`. -/
open Lean Elab Command RoundTrip

run_cmd do
  let some root ← IO.getEnv "MATHLIB" | throwError "set MATHLIB"
  let env ← getEnv
  let some idx := env.getModuleIdx? `Mathlib.Order.Lattice | throwError "?"
  let mut names : Array Name := #[]
  for n in env.header.moduleData[idx.toNat]!.constNames do
    let some c := env.find? n | continue
    unless c matches .thmInfo _ do continue
    if n.isInternal then continue
    try discard <| source root n; names := names.push n catch _ => pure ()
  let mut stmtOk := 0; let mut full := 0; let mut lines : Array String := #[]
  let mut why : Std.HashMap String Nat := {}
  let mut noExtra := 0
  let mut good : Array (Nat × String) := #[]
  let mut withKinds := 0; let mut withOrder := 0
  for n in names do
    let r : Except String (Bool × List String × Extra) ← try
        let (tex, _) ← toTex root n
        match ofTex tex with
        | .error e => pure (Except.error s!"own LaTeX not read: {e}")
        | .ok (st, ex) => match toLean st ex "Back." with
          | .error e => pure (Except.error s!"own LaTeX not read: {e}")
          | .ok src =>
            let s ← get
            let es ← runLean src
            let orig := (← getConstInfo n)
            let new := (← getEnv).find? (`Back ++ n)
            -- the statement alone, with the proof left out
            let mut stOk := false
            if let some b := new then stOk := (compare orig b).ok
            set s
            if !stOk then
              let es2 ← runLean (← match toLean st { ex with attr := "", proof := ":= sorry" } "Back." with
                | .ok s => pure s | .error e => throwError e)
              if let some b := (← getEnv).find? (`Back ++ n) then stOk := (compare orig b).ok
              set s
              if !stOk then lines := lines.push s!"  statement differs: {n}: {es2}"
            pure (Except.ok (stOk, es, ex))
      catch e => pure (Except.error (← e.toMessageData.toString))
    match r with
    | .error e =>
      let key := ((e.splitOn "\n").head!)
      why := why.insert key ((why.getD key 0) + 1)
      lines := lines.push s!"  outside: {n}: {key}"
    | .ok (stOk, es, ex) =>
      if stOk then stmtOk := stmtOk + 1
      if stOk && es.isEmpty then
        full := full + 1
        let line := ((← findDeclarationRanges? n).map (·.range.pos.line)).getD 0
        good := good.push (line, (← toTex root n).1)
      unless es.isEmpty do lines := lines.push s!"  proof or attribute: {n}: {((es.head!).splitOn "\n").head!}"
      if ex.implicit.isEmpty && ex.explicit.isEmpty && ex.order.isEmpty then noExtra := noExtra + 1
      unless ex.implicit.isEmpty && ex.explicit.isEmpty do withKinds := withKinds + 1
      unless ex.order.isEmpty do withOrder := withOrder + 1
  IO.println s!"theorems written in Mathlib/Order/Lattice.lean: {names.size}"
  IO.println s!"statement comes back identical: {stmtOk}"
  IO.println s!"of these, attributes and proof are also accepted by Lean: {full}"
  IO.println s!"needed no note on binder kind or order: {noExtra}; a note on kinds: {withKinds}; a note on order: {withOrder}"
  for l in lines.qsort (· < ·) do IO.println l
  if let some out ← IO.getEnv "TEXOUT" then
    IO.FS.writeFile out ("\n".intercalate ((good.qsort (·.1 < ·.1)).toList.map (·.2)))
