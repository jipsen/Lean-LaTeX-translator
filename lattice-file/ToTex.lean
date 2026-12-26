import Sketch
/-! Lean → LaTeX for a whole file. The compiled file is looked up as MODULE, its source as SOURCE.
Every item is read back before it is written; an item that has no sentence is shown as Lean code. -/
open Lean Elab Command TwoWay

def toTex (mod : Name) (source out : String) : CommandElabM Unit := do
  let text ← IO.FS.readFile source
  let (start, cmds) ← match ← commands (← getEnv) text with | .ok c => pure c | .error e => throwError e
  let mut items : List Item := [{ kind := "header", body := .header (trimLines (String.Pos.Raw.extract text 0 start)) }]
  let mut pos := start; let mut st : List (Option Name) := []
  let mut count : List (String × Nat) := []; let mut noted := 0; let mut stated := 0
  for c in cmds do
    let cs := comments (String.Pos.Raw.extract text pos (c.getPos?.getD pos)).toList
    pos := c.getTailPos?.getD pos
    let ns := (st.reverse.filterMap id).foldl (· ++ ·) Name.anonymous
    match c.getKind with
    | ``Parser.Command.namespace => st := some c[1].getId :: st
    | ``Parser.Command.end => st := st.drop 1
    | ``Parser.Command.section => st := none :: st
    | _ => if (srcOf text c).endsWith "public section" then pure () else pure ()
    let fallback (why : String) : Item :=
      let id := (findNode (· == ``Parser.Command.declId) c).map (·[0].getId)
      { kind := "code", name := match id with | some n => (ns ++ n).toString | none => "", body := .code why (srcOf text c) }
    let i ← try
        let i ← item text mod ns c
        match readFile i.tex with
        | .error e => pure (fallback s!"its own sentence is not read: {e}")
        | .ok [j] => pure (if j.core.tex == i.core.tex && j.body == i.body && j.doc == i.doc then i else fallback "the sentence reads back differently")
        | .ok _ => pure (fallback "reads back as several items")
      catch e => pure (fallback (← e.toMessageData.toString))
    if let .code why _ := i.body then
      let src := (srcOf text c).splitOn "\n"
      IO.println s!"NO SENTENCE: {i.name} {if i.name == "" then src.head! else ""}\n    {why}"
    if let .st s _ := i.body then
      stated := stated + 1
      unless s.options.isEmpty do noted := noted + 1
    items := items ++ cs ++ [i]
  items := items ++ comments (String.Pos.Raw.extract text pos text.rawEndPos).toList
  for i in items do count := (i.kind, (count.lookup i.kind).getD 0 + 1) :: count.filter (·.1 != i.kind)
  IO.println s!"commands in the source: {cmds.length}"
  IO.println s!"printed: {count.reverse}"
  IO.println s!"statements that needed a note beside the sentence: {noted} of {stated}"
  let refs := refsOf items
  items ← items.mapM fun i => do
    let t ← try liftTermElabM (sketch refs i) catch _ => pure ""
    return { i with sketch := t }
  IO.println s!"proof sketches: {(items.filter (·.sketch != "")).length} of {(items.filter fun i => i.kind == "theorem").length} lemmas"
  IO.FS.writeFile out ("\n".intercalate (items.map Item.tex) ++ "\n" ++ stampsTex items)
