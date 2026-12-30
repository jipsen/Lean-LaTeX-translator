import FromLean
import Read
import Write
/-! `ToLinked.lean Library Title out.tex sources-url File1.lean File2.lean …`: one LaTeX document for several files.
Symbols, phrases and references are links, and each item lists what its proof or definition uses and where it is used.
The dependencies come from the compiled library, not from the source text. Constants of the library that are not in
the document link to `sources-url/File.lean#Lline`. -/
open Lean TwoWay

/-- where a constant is shown -/
inductive Place where
  /-- section, number, the word for the item -/
  | item (sec num : Nat) (word : String)
  | src (file : String) (line : Nat) (name : String)
  deriving BEq, Hashable, Inhabited

structure Lib where
  env : Environment
  /-- top-level name of the library -/
  root : Name
  /-- lines of the items of the document: module, first line, last line -/
  pages : Std.HashMap Name (Array (Nat × Nat × Place))

def Lib.inLib (l : Lib) (c : Name) : Option Name := do
  let k ← l.env.getModuleIdxFor? c
  let m := l.env.header.moduleNames[k.toNat]!
  if l.root.isPrefixOf m then some m else none

/-- The place of a constant; a part of a structure or a constant that Lean makes belongs to its parent. -/
partial def Lib.place (l : Lib) (c : Name) : Option Place := do
  let m ← l.inLib c
  let up : Option Place := match c with | .str p _ | .num p _ => if l.env.contains p then l.place p else none | .anonymous => none
  let made := c.isInternalDetail || l.env.isProjectionFn c || (l.env.find? c).any fun | .ctorInfo _ | .recInfo _ => true | _ => false
  if made then return ← up
  let some r := declRangeExt.find? (level := .server) l.env c | up
  let line := r.range.pos.line
  match (l.pages.getD m #[]).find? fun (a, b, _) => a ≤ line && line ≤ b with
  | some (_, _, p) => return p
  | none => return .src ("/".intercalate (m.components.map toString) ++ ".lean") line ((privateToUserName c).replacePrefix l.root .anonymous).toString

def used (ci : ConstantInfo) (type value : Bool) : Array Name :=
  (if type then ci.type.getUsedConstants else #[]) ++ (if value then (ci.value? (allowOpaque := true)).elim #[] (·.getUsedConstants) else #[]) ++
  (match ci with | .inductInfo i => i.ctors.toArray | _ => #[])

/-- The places that a constant uses directly. Helpers without a place, such as `foo._proof_1`, are looked through. -/
partial def Lib.uses (l : Lib) (own : Place) (start : Array Name) : Array (Name × Place) := Id.run do
  let mut seen : NameSet := {}; let mut todo := start; let mut out := #[]
  while !todo.isEmpty do
    let c := todo.back!; todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if (l.inLib c).isNone then continue
    let helper := c.isInternalDetail || (l.place c).isNone || l.place c == some own
    if helper then if let some ci := l.env.find? c then todo := todo ++ used ci true true
    if let some p := l.place c then if p != own then out := out.push (c, p)
  return out

/-- All constants of the library that the meaning of `c` rests on: its type, and its value if it is not a theorem. -/
partial def Lib.meaning (l : Lib) (c : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}; let mut todo := #[c]
  while !todo.isEmpty do
    let d := todo.back!; todo := todo.pop
    if seen.contains d || (l.inLib d).isNone then continue
    seen := seen.insert d
    if let some ci := l.env.find? d then todo := todo ++ used ci true (!ci.isTheorem)
  return seen

unsafe def main (a : List String) : IO UInt32 := do
  let root :: title :: out :: url :: files := a | IO.eprintln "usage: ToLinked.lean Library Title out.tex sources-url File.lean …"; return 2
  if files.isEmpty then IO.eprintln "no files"; return 2
  -- 1. the pages
  let mut pages : Std.HashMap Name (Array (Nat × Nat × Place)) := {}
  let mut secs : Array (String × Array (Item × Option Place)) := #[]
  for (f, s) in files.zipIdx 1 do
    let (is, cx) ← readLean f
    let mut n := 0; let mut pos : String := ""; let mut rest := cx.src; let mut line := 1
    let mut ps := #[]; let mut its := #[]
    for i in is do
      let i := match readTex i.tex with
        | .ok [j] => if i.lean {} == j.lean {} then i else { i with body := .code "the sentence would not read back" (i.lean {}), kind := "", name := "", attr := "", doc := none }
        | _ => { i with body := .code "the sentence would not read back" (i.lean {}), kind := "", name := "", attr := "", doc := none }
      -- the items that `twoway.sty` numbers
      let env := Body.env i
      let numbered := ["leanlemma", "leandefinition", "leaninstance", "leanclass", "leaninductive", "leannosentence"].contains env
      let src := if i.src != "" then i.src else match i.body with | .code _ t => t | _ => ""
      let mut p : Option Place := none
      if numbered then
        n := n + 1
        let word := match env with | "leanlemma" => "Lemma" | "leaninstance" => "Proposition" | "leannosentence" => "Lean code" | _ => "Definition"
        p := some (.item s n word)
      if src != "" then
        match rest.splitOn src with
        | b :: r@(_ :: _) =>
          let first := line + (b.splitOn "\n").length - 1
          let last := first + (src.splitOn "\n").length - 1
          line := last; rest := src.intercalate r; pos := b
          if let some q := p then ps := ps.push (first, last, q)
        | _ => IO.eprintln s!"{f}: the source of {i.name} was not found"
      its := its.push (i, p)
    let m := ((f.dropEnd 5).toString.splitOn "/").foldl (fun n s => Name.str n s) Name.anonymous
    pages := pages.insert m ps; secs := secs.push (f, its)
  -- 2. the library
  searchPathRef.set ((((← IO.getEnv "LEAN_PATH").getD "").splitOn ":").map (fun s => (⟨s⟩ : System.FilePath)) ++ [(← findSysroot) / "lib" / "lean"])
  enableInitializersExecution
  let env ← importModules #[{ module := root.toName }] {} (loadExts := true)
  let l : Lib := { env, root := root.toName, pages }
  -- the constants of each item
  let mut consts : Std.HashMap Place (Array Name) := {}
  for (m, _) in pages do
    let some k := env.getModuleIdx? m | IO.eprintln s!"{m} is not in the library"; return 1
    for c in env.header.moduleData[k.toNat]!.constNames do
      if c.isInternalDetail then continue
      if let some p@(.item ..) := l.place c then consts := consts.insert p ((consts.getD p #[]).push c)
  -- 3. what the page of an item already shows: its symbols, phrases and references
  let mut priv : Std.HashMap Name Name := {}
  for d in env.header.moduleData do for n in d.constNames do if isPrivateName n then priv := priv.insert (privateToUserName n) n
  let mut rowPlace : Std.HashMap String Place := {}
  for r in rows do
    let c := if r.isVar then r.on else r.const
    let c := if env.contains c then c else priv.getD c c
    if let some p := l.place c then rowPlace := rowPlace.insert r.m p
  let macros (t : String) : List String := (t.splitOn "\\").drop 1 |>.map fun s =>
    if s.startsWith "leanword{" then ((s.drop 9).toString.splitOn "}").headD "" else
      let w := (s.takeWhile Char.isAlpha).toString
      ((rowOf w).map (·.m)).getD w
  -- 4. uses
  let mut full : Std.HashMap Place (Array (Name × Place)) := {}
  for (_, its) in secs do for (_, p) in its do
    if let some p := p then
      full := full.insert p (l.uses p ((consts.getD p #[]).flatMap fun c => (env.find? c).elim #[] (used · true true)))
  let num : Place → String | .item s n _ => s!"{s}.{n}" | .src .. => ""
  let key : Place → Nat | .item s n _ => 100000 * s + n | .src .. => 0
  let link : Place → String
    | .item s n w => s!"\\leanitemlink\{{w}}\{{s}.{n}}"
    | .src f n c => s!"\\leanext\{{url}/{f}\\#L{n}}\{{c}}"
  let list (ps : Array Place) : String :=
    let here := (ps.filter fun | .item .. => true | _ => false).qsort (fun a b => key a < key b)
    let ext := ps.filter fun | .src .. => true | _ => false
    ", ".intercalate ((["Lemma", "Proposition", "Definition", "Lean code"].filterMap fun w =>
      let l := here.toList.filter fun | .item _ _ v => v == w | _ => false
      match l with
      | [] => none
      | [p] => some (link p)
      | l => some ((match w with | "Lemma" => "Lemmas " | "Lean code" => "Lean code " | w => w ++ "s ") ++ ", ".intercalate (l.map fun p => "\\leannum{" ++ num p ++ "}"))) ++ ext.toList.map link)
  -- 5. the document
  let mut t := "\\documentclass[11pt]{article}\n\\usepackage[margin=1in]{geometry}\n\\usepackage[T1]{fontenc}\n\\usepackage[utf8]{inputenc}\n\\usepackage{lmodern}\n\\usepackage{twoway,links}\n"
  for (m, p) in rowPlace.toArray.qsort (·.1 < ·.1) do
    t := t ++ "\\leantarget{" ++ m ++ "}{" ++ (match p with
      | .item s n _ => s!"\\hyperlink\{leanitem.{s}.{n}}" | .src f n _ => s!"\\href\{{url}/{f}\\#L{n}}") ++ "}\n"
  t := t ++ "\\title{" ++ title ++ "}\n\\author{}\n\\date{}\n\\begin{document}\n\\maketitle\n\\leanguide\n\\tableofcontents\n"
  let mut nl := 0; let mut inner := 0; let mut outer := 0; let mut named := 0; let mut implied := 0; let mut lost : List String := []
  -- the text of each item, and the places that it shows, cites and uses besides
  let mut done : Std.HashMap Place (String × Bool × Array Place) := {}
  let mut usedBy : Std.HashMap Place (Array Place) := {}
  let mut cache : Std.HashMap Name NameSet := {}
  let mut ahead : List String := []; let mut marked := 0
  for (_, its) in secs do for (i, p) in its do
    let some p := p | continue
    let us := full.getD p #[]
    let places := us.foldl (fun a (_, q) => if a.contains q then a else a.push q) #[]
    -- without the marks it is the text of the unlinked page
    if dropMarks (i.tex (links := true)) != i.tex then marked := marked + 1
    for q in places do if key q > key p then ahead := s!"{num p} → {num q}" :: ahead
    let mut x := i.tex (links := true); let mut cited : List Place := []
    -- names in the sketch become links
    let parts := x.splitOn "\\leanname{"
    let mut y := parts.headD ""
    for q in parts.drop 1 do
      let n := (q.splitOn "}").headD ""; let r := "}".intercalate ((q.splitOn "}").drop 1)
      let plain := n.replace "\\_" "_"
      let fits (c : Name) : Bool := let u := (privateToUserName c).toString; u == plain || u == root ++ "." ++ plain || u.endsWith ("." ++ plain)
      let place := match us.find? (fits ·.1) with
        | some (_, q') => some q'
        -- a tactic may name a constant that the proof does not keep
        | none => if env.contains (root ++ "." ++ plain).toName then l.place (root ++ "." ++ plain).toName else none
      match place with
      | some q' => named := named + 1; cited := q' :: cited
                   y := y ++ (match q' with | .src f k _ => s!"\\leanext\{{url}/{f}\\#L{k}}\{{plain}}" | _ => link q') ++ r
      | none => lost := s!"{num p} {plain}" :: lost; y := y ++ "\\leanname{" ++ n ++ "}" ++ r
    -- references inside the file, by the name of the item
    let parts := y.splitOn "\\leancite{"
    let mut z := parts.headD ""
    for q in parts.drop 1 do
      match q.splitOn "}{" with
      | w :: v =>
        let v := "}{".intercalate v; let n := (v.splitOn "}").headD ""; let r := "}".intercalate ((v.splitOn "}").drop 1)
        match its.findSome? (fun (j, q) => if j.name == n.replace "\\_" "_" then q else none) with
        | some q' => cited := q' :: cited; z := z ++ link q' ++ r
        | none => z := z ++ "\\leancite{" ++ w ++ "}{" ++ n ++ "}" ++ r
      | [] => z := z ++ "\\leancite{" ++ q
    x := z
    let shown := ((macros x).filterMap (rowPlace[·]?)) ++ cited
    -- a definition is left out if something that the item shows, cites or uses already rests on it
    let mut under : Std.HashMap Name (List Place) := {}
    for (c, q) in us do
      let m ← match cache[c]? with | some m => pure m | none => pure (l.meaning c)
      cache := cache.insert c m
      for d in m do if let some q' := l.place d then if q' != q then
        unless (under.getD d []).contains q do under := under.insert d (q :: under.getD d [])
    let more := places.filter fun q => !shown.contains q && us.any fun (c, q') => q' == q &&
      ((env.find? c).any (·.isTheorem) || (under.getD c []).isEmpty)
    implied := implied + (places.filter fun q => !shown.contains q && !more.contains q).size
    for q in places do if shown.contains q || more.contains q then usedBy := usedBy.insert q ((usedBy.getD q #[]).push p)
    inner := inner + (more.filter fun | .item .. => true | _ => false).size; outer := outer + (more.filter fun | .src .. => true | _ => false).size; nl := nl + 1
    done := done.insert p (x, cited.isEmpty, more)
  let mut index := ""
  for (f, its) in secs do
    let short := "/".intercalate (((f.dropEnd 5).toString.splitOn "/").drop 1)
    t := t ++ "\n\\newpage\n\\section{" ++ esc short ++ "}\n\\renewcommand{\\leanunit}{" ++ esc short ++ "}\n\\leanfrom{" ++ s!"{url}/{f}" ++ "}{" ++ esc f ++ "}\n"
    for (i, p) in its do
      let some p := p | t := t ++ i.tex (links := true) ++ "\n"; continue
      let some (x, plain, more) := done[p]? | continue
      let by' := usedBy.getD p #[]
      t := t ++ x ++ (if more.isEmpty then "" else (if plain then "\\leanuses{" else "\\leanalso{") ++ list more ++ "}\n")
      if by'.size > 30 then
        t := t ++ s!"\\leanmany\{{num p}}\{{by'.size}}\n"
        index := index ++ s!"\\leanentry\{{num p}}\{" ++ link p ++ "}{" ++ esc i.name ++ "}{" ++ list by' ++ "}\n"
      else if !by'.isEmpty then t := t ++ "\\leanusedby{" ++ list by' ++ "}\n"
      t := t ++ "\n"
  if index != "" then t := t ++ "\n\\newpage\n\\section*{Items used in more than 30 places}\n\\addcontentsline{toc}{section}{Items used in more than 30 places}\n" ++ index
  t := t ++ "\\end{document}\n"
  IO.FS.writeFile out t
  IO.println s!"{nl} items; further uses in the document {inner}, outside {outer}, left out as part of another {implied}; names in sketches linked {named}, not found {lost.length}: {lost.reverse.take 12}"
  IO.println s!"items that differ from the unlinked page: {marked}; uses of a later item: {ahead.length} {ahead.reverse.take 8}"
  return if marked == 0 then 0 else 1
