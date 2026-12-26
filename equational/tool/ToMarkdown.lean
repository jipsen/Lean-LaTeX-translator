import FromLean
/-! `ToMarkdown.lean File.lean out.md`: Lean → Markdown with formulas between dollar signs. For reading: this direction only. -/
open Lean TwoWay

/-- comments of the Lean files are Markdown already; headings go one level down -/
def docMd (s : String) : String := "\n".intercalate ((s.splitOn "\n").map fun l => if l.startsWith "# " then "#" ++ l else l)
def quote (s : String) : String := "\n".intercalate ((docMd s).splitOn "\n" |>.map ("> " ++ ·))
def fold (title code : String) : String := s!"<details><summary>{title}</summary>\n\n```lean\n{code}\n```\n\n</details>\n"
/-- the source without its comment, which is printed above -/
def noDoc (i : Item) : String := if i.doc.isSome then (("-/".intercalate ((i.src.splitOn "-/").drop 1)).trimAscii).toString else i.src
/-- `Lemma 7` → a link to it; the sketch was made for LaTeX -/
def sketchMd (nums : List (String × Nat)) (s : String) : String := Id.run do
  let mut out := ""
  for (p, i) in (s.splitOn "\\lean").zipIdx do
    if i == 0 then out := out ++ p; continue
    let args := p.splitOn "{"
    let a (k : Nat) := (((args.drop k).headD "").splitOn "}").headD ""
    if p.startsWith "cite{" then
      let r := "}".intercalate ((p.splitOn "}").drop 2)
      out := out ++ s!"[{a 1} {(nums.lookup (a 2)).getD 0}](#{a 2})" ++ r
    else out := out ++ "`" ++ a 1 ++ "`" ++ "}".intercalate ((p.splitOn "}").drop 1)
  -- formulas of the sketch, spelled as in the text
  return String.join ((out.splitOn "$").zipIdx.map fun (p, i) => if i % 2 == 0 then p else mdMath p)

unsafe def main (a : List String) : IO UInt32 := do
  let [src, out] := a | IO.eprintln "usage: ToMarkdown.lean File.lean out.md"; return 2
  let (is, cx) ← readLean src
  let _ := cx
  let mut n := 0; let mut nums : List (String × Nat) := []
  for i in is do if i.name != "" then n := n + 1; nums := nums ++ [(i.name, n)]
  let mut parts : List String := []
  for i in is do
    let label := match i.kind with | "theorem" => "Lemma" | "instance" => "Proposition" | _ => "Definition"
    match i.body with
    | .cmd _ | .header _ => pure ()
    | .remark _ t => parts := parts ++ [docMd t]
    | .scope w nm => if w != "end" then parts := parts ++ [s!"### {if w == "section" then "Section" else "Names in"} `{nm}`"] else parts := parts ++ [s!"*End of* `{nm}`"]
    | .setting _ => let (s, _) := (i.words).run { md := true }; parts := parts ++ ["**Setting.** " ++ s.trimAscii.toString]
    | .code why t => parts := parts ++ [(match i.doc with | some d => quote d ++ "\n\n" | none => "") ++ s!"*Shown as code: {why}.*\n\n```lean\n{t}\n```"]
    | _ =>
      let (s, fs) := (i.words).run { md := true }
      let head := s!"<a id=\"{i.name}\"></a>**{label} {(nums.lookup i.name).getD 0}** (`{i.name}`)"
      let l := "\n".intercalate (fs.map fun (n, d, t) => "- " ++ (if n == "" then "" else s!"`{n}`: ") ++ t ++ (match d with | some d => " *" ++ d ++ "*" | none => ""))
      let sk := if i.sketch == "" then "" else "\n\n*Proof sketch.* " ++ sketchMd nums i.sketch
      parts := parts ++ [head ++ "\n\n" ++ (match i.doc with | some d => quote d ++ "\n\n" | none => "") ++ s.trimAscii.toString ++ (if l == "" then "" else "\n\n" ++ l) ++ sk ++ "\n\n" ++ fold "Lean" (noDoc i)]
  IO.FS.writeFile out ("\n\n".intercalate parts ++ "\n")
  return 0
