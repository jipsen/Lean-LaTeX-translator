# Equational library: Lean to LaTeX and back, and a Markdown sample

December 25, 2026; notation revised December 26, 2026. Adapted on December 28 to version 0.17.0 of the library and Lean 4.37.1; see "Version 0.17.0" below, which holds where an older section differs. Input of the first run: the 16 Lean files Peter attached, which are byte for byte the same as the copies in the project zip. The zip supplied the modules they import. Nothing in the project was changed. It pins Lean 4.37.1; everything here was run with Lean 4.34.0, which compiles these files as they stand.

- `Equational.pdf`: all 16 PDFs in one file, 46 pages. `pdf/` has them one by one.
- `pdf/Ordered-structures.pdf`: 16 modules on ordered structures and polarities, 39 pages.
- `pdf/Varieties-and-quasivarieties.pdf`: 28 modules on varieties, quasivarieties, congruences and term conditions, 69 pages.
- `pdf/Universal-classes.pdf`: the seven modules in `Universal/`, 12 pages.
- `pdf/Linked-varieties-and-universal-classes.pdf`: 16 modules in one document with links, 41 pages. See "Links" below.
- `pdf/BandGenerated.pdf`: the 86 declarations that `equational class Band` writes, as statements. For reading only.
- `latex/`: the LaTeX that Lean reads back, with `twoway.sty` (layout) and `words.sty` (notation).
- `lean-returned/UniversalAlgebra/`: the Lean files made from that LaTeX.
- `markdown/`: two samples, Closure and Quotient, with formulas between plain dollar signs. For reading only.
- `tool/`: the tool, written in Lean. The notation table is `Voc.lean`, one line for each notation.
- `notation/notation-sheet.pdf`: the notation in use, what changed on December 26, and the notation for ordered structures, clauses and theories added on December 27 and 28.

## File by file

"Same" means: the returned file compiles, and every declaration has the same type, value or proof, argument names, kinds of brackets, universe names and docstring as the original, with the same number of recorded attributes (`Compare.lean`).

| File | Returned | In sentences | Value or construction left in Lean | Shown as Lean code | Names compared |
|---|---|---|---|---|---|
| Core | same | 21 | 0 | 0 | 86 |
| Bridge | same | 8 | 0 | 0 | 27 |
| Closure | same | 7 | 2 | 0 | 13 |
| Deduction | same | 13 | 0 | 0 | 30 |
| Theory | same | 7 | 0 | 0 | 7 |
| Quotient | same | 34 | 1 | 0 | 76 |
| Category | same | 16 | 0 | 1 | 61 |
| Free | same | 18 | 2 | 0 | 25 |
| Compactness | same | 9 | 0 | 0 | 28 |
| Presentation | same | 21 | 0 | 0 | 22 |
| SICatalogue | same | 19 | 1 | 0 | 54 |
| DeriveAlgebra | same | 2 | 0 | 11 | 14 |
| DeriveFree | same | 0 | 0 | 6 | 8 |
| DeriveInduction | same | 0 | 0 | 1 | 1 |
| DerivePresented | same | 1 | 0 | 1 | 2 |
| Generate | same | 0 | 0 | 11 | 17 |

The last five are mostly programs that write Lean declarations, so they appear as code with their comments as text. For them "same" says little about the format.

## Version 0.17.0

December 28, 2026, commit `1d1a1c7` of the library. The library is now called `UniversalAlgebra` and its modules are grouped by subject. All 122 files (102 with declarations or commands, 20 with imports only) come back the same under Lean 4.37.1, and all are typeset without errors.

The 16 files keep their short names here. In the library they are: Core = `Basic/Core`, Bridge = `Basic/Bridge`, Closure = `Basic/Closure`, Deduction = `Logic/Deduction`, Theory = `Logic/Theory`, Quotient = `Congruence/Quotient`, Category = `Morphism/Category`, Free = `Free/Basic`, Compactness = `Logic/Compactness`, Presentation = `Free/Presentation`, SICatalogue = `Finite/SICatalogue`, DeriveAlgebra = `Derive/Algebra`, DeriveFree = `Derive/Free`, DeriveInduction = `Derive/Induction`, DerivePresented = `Derive/Presented`, Generate = `Derive/Generate`.

- Titles show the folder, as in "Free/Basic", because many modules are called `Basic`.
- Eight rows follow constants with longer names: `RelativelySubdirectlyIrreducible` (for `Horn` and for `Quasi`), `RelativelyCongruenceDistributive`, `StructurallyComplete`, `AlmostStructurallyComplete`, `EquationalPart`, `freeOfRank`, `IndexFilter.cones`.
- 39 new rows: universal clauses and classes, 𝕌, quantifier-free formulas and their normal form, `diagramHom`, `Quasi.Realizes`. A set of universal clauses has members, c ∈ T, like the other sets of clauses.
- A definition whose meaning is an implication shows it as a formula, "We say that A ⊨ c[ρ] if (…) ⇒ (…)", and not "if if …".
- `Compare.lean` also compares the imports, and accepts a file that has nothing else.

No row became superfluous in this version. The constants behind all rows exist, and the five rows that no module uses are the ones named under version 0.15.0.

`universal class`, `quasiequational class` and the other commands that declare a class are shown as Lean code.

## Version 0.15.0

December 28, 2026. All 90 modules in `Equational/` of version 0.15.0 come back the same under Lean 4.37.1, the version that the library pins, and all are typeset without errors. Of the 16 files, `Core`, `Deduction`, `DeriveFree` and `Generate` changed; the others print as before.

For Lean 4.37.1:

- A `variable` line has a new place for `public` or `private` before the word, and `inductive` has one after `deriving`. `FromLean.lean` now finds both parts by what they are and not by position.
- `Compare.lean` lists the constants of a module from its own data.

For the library:

- `FCon S` is now short for `InvCon (omegaTerms S)` and `PairBasis C A` for `FactBasis C (A × A)`. To find the projections that a page hides, the tool looks through such abbreviations.
- `e.1` goes back to Lean as `e.1`, no longer as `Prod.fst e`, because Lean fills in the types differently.
- There are 24 new rows for the shared foundations (`PositiveClause`, `FactBasis`, `PredicateClosure`, `satisfaction`, `Horn.Algebraic`). A quasi-identity c as a Horn clause is printed with an upper index H, and back with Q.
- `Atom : Nat → Type u` in `PositiveClause` is printed as a family of sets and not as a signature.

Rows that are no longer needed, 13 in all, are gone from `Voc.lean`:

- `H`, `Sub`, `P` and `HSP` of `Birkhoff`: the library defines ℍ, 𝕊, ℙ, 𝕍 directly.
- `FCon.toCongruence`, `FCon.inv`, `InvCon.term`, `FCon.intersection`: fully invariant congruences have one form.
- `assumptions`, `goal` and `n` of `Quasi.Clause`: the rows for `PositiveClause` serve both kinds of clause.
- `@Ops.act _ _ o _ f x` and `@eval _ _ _ o ρ t`: never used, since every place names the algebra.

Eight rows moved to the new names of their constants. Five rows are not used in any module and stay, because they complete a set: ≤, ∧, ∨ of a residuated lattice, and the two residuals of a residuated frame.

`Generated.lean` had stopped working for most declarations on December 27, when the tool began to refuse variables without a name. It works again and writes the same `BandGenerated.tex`.

## The rest of the library

December 27, 2026. `tool/check.sh` takes a file through the whole trip, Lean to LaTeX to Lean, and compares the result with the original. All 82 modules in `Equational/` of version 0.14.1 come back the same; before the changes of that day 60 did. This run used Lean 4.34.0 as well.

- In five modules (`Extension/Atomic`, `Horn/Basic`, `Horn/Subdirect`, `Horn/Universal`, `TermConditions`) some types or proofs are the same only up to the order of universes in `max`, or a universe name that Lean makes up from the text of the file. The comparison says where.
- `Closure.tex` changed in how it writes the inclusion of a subset; its page did not. The other LaTeX files, the PDFs of the 16 files and the returned Lean files are as before.
- Constants without a row in `Voc.lean` are still printed with their Lean name, and some lines are too wide for the page. In `Horn/` and `Extension/` this happens 170 times: 147 times with one of 45 constants, and 23 times with the name of a field. On December 26 it was 1,698 times. The 45 constants are parts of programs (finite tables, rows of diagrams, the parser) and constants of Lean itself, and keep their names on purpose.

## Notation for ordered structures

December 27, 2026. Rows in `Voc.lean` for pomonoids, frames, nuclei, completions, polarities, canonical extensions, bounded morphisms and relational structures, listed on the last pages of `notation/notation-sheet.pdf`. Four things needed more than a row:

- **Index of an operation.** `P.le x y` is printed x ≤ y. The index appears if the structure is constructed (`(completion P).mul`), or if a second structure on the same set, or Lean's own order on it, occurs in the same statement. The principal downset ↓x follows the same rule, so `embed` reads: define ↓x as ↓x taken in Fr(P). The macro has the ending `At` then, as in `\pomLeAt{M}{x}{y}`. The structure is an argument in both forms, so Lean gets the same term from either.
- **"and", "or" inside formulas** are words (`\leanand`, `\leanor`), because ∧ and ∨ are now operations on elements. `\land` and `\lor` are still read.
- **Suprema over a subset**, `iSup fun x : {x // p x} => f x`, are printed ⋁{f(x) | p(x)} (`\bigSupSet{x}{p}{f}`), and `{x // p x}` as a set.
- **Elements of a subset**: `x.val` is printed x. The LaTeX has `\leanval{x}` or `\Incl{x}`.

A macro with the ending `Fn` is a notation without its last argument: a for the predicate `a.mem`, next to x ∈ a. `\leanauto{B}` marks an argument that the page shows and the Lean source leaves out.

Inside the definition of a class or structure its fields keep their names, as in `le(x, y)`.

## Words for clauses, theories and structures

December 28, 2026. Most of these are phrases (`sg`, `pl`, `say`, `inst` in `Voc.lean`): "let T be a set of Horn clauses over L", "l is inconsistent with U". What needed more than a row:

- **Bounded quantifiers.** `∀ x, a.mem x → p x` is printed ∀x ∈ a: p(x), for every row that has a set form (`fn`) and a membership sign. The LaTeX is `\leanbd[X]{…}`; the set in brackets is the type of x, which the page leaves out.
- **Fields in the definition of an algebra or a frame** have the sign of the operation with the new algebra as index: a ·_Q b := …, 1_Q := … (`\leanfld`, `\leanfldsign`, `\leanfldR`). The index is only for the page; Lean gets the name of the field. `P.mul` without arguments is `\leansign{mul}{P}`.
- **`[LE X] [CompleteOrder X]`** is one phrase: let ≤ be a complete lattice order on X.
- **Sets in an ultrafilter**, `U.mem fun i => p i`, are printed {i | p(i)} ∈ U (`\inFilterSet`).
- **A structure read as another kind** (`P.toObj`, `orderedReduct X`) is printed as the structure. So that no definition reads "P as P", the definition of such a reading keeps the Lean name (`\leannamed`) or says "read as a pomonoid".

`Deduction` is the one published file that changed: `TermOn.ops` is printed ops.

## Quasi-identities and classes of algebras

December 28, 2026. 39 constants for algebras (`Quasi.Clause`, `Quasi.ModelsOf`, `Birkhoff.ℙ`, `Ultra.product` and others) say what a constant of `Horn` says for structures. They have the same symbols and words, with "quasi-identity" for `Quasi.Clause` and "equation" for `Quasi.Eqn`. The rows are at the end of `Voc.lean`; two rows cannot share a phrase, so these name the kind of object: "the relative congruence d is completely meet irreducible".

- The definition of a statement that has a phrase reads "We say that … if …".
- The left side of a definition shows the arguments of the header. An argument that comes only from the type (`def consequence (T) := Laws (ModelsOf T)`) is left out, and one after a symbol is no longer lost (`Laws K c`, `fixHead`). `Quotient` changed in one line for this reason.
- Lean takes the name of a declaration from its label, not from the symbol on the left side of the definition. A wrong symbol there is not noticed when the file is read back.

In the 46 modules outside `Horn` and `Extension` that are not published here, a Lean name is still printed in 1,412 places (1,871 before).

## Varieties, quasivarieties and congruences

December 28, 2026. 178 more constants have a notation: varieties and equational theories, fully invariant congruences, quasivarieties, admissible quasi-identities, term conditions, dualities. Pages 8 to 10 of the notation sheet list them.

- Membership in a class or in a set of clauses is written A ∈ K and c ∈ T, on all pages. One macro does this, `\isIn{K}{A}`. `applied` in `Mid.lean` uses it where a row that stands for a class (`setRows` in `Voc.lean`) gets one more argument, and `isSetAfter` in `FromLean.lean` where a variable has such a type. A theory with three more arguments gives l ≈ r ∈ T in the same way.
- Some maps are not shown: a subvariety W is printed like its variety `W.obj`. Where the page would then say nothing, as in "Assume that W = U. Then W = U", it names the map: "Assume that obj(W) = obj(U)". `saysNothing` in `Mid.lean` decides this by comparing what the reader would see. It happens in four lemmas.
- "We say that … if …" is now also used where the source says `: Prop`. The empty macro `\leanprop{}` keeps the difference for Lean. Definitions of a relation written with a sign (A ∈ 𝕊(K), T ⊨ c) start with "We say that" as well.
- The variables x, y, z of the term conditions are printed in sans serif, and the value of a term as t(x, y, z) with the algebra as upper index.

In the same 46 modules a Lean name is now printed in 397 places: programs, the parser, rows of a diagram, constants of Lean, and names of fields. All 82 modules come back the same, and all are typeset without errors.

## Notations for general Lean files

Notations that came with this:

| Lean | On the page | In the LaTeX |
|---|---|---|
| `P.le x y`, where `le` is a field of a class | le with index P, applied to x, y | `\leandot{P}{le}(x, y)` |
| `θ.quotientModel`, where θ is an `InvCon`, which extends `Congruence` | as for a congruence θ | `\leanup{θ}{toCongruence}` |
| `(· ∈ l)` | (· ∈ l) | `\leansect{\leancdot{}\in l}` |
| `deriving Inhabited` | not shown | option `deriving={Inhabited}` |

## What the format does not carry or say

- Proofs travel as unprinted Lean. The sketch under a lemma only names the induction and the library results that the proof mentions.
- Proof fields of a structure are not shown. A check mark stands for a proof inside a term.
- Layout of the Lean file, and short names: the returned files write some names in full (`Equational.Model T A`). Comments inside a declaration's statement would be lost; those inside proofs stay.
- Universe levels and kinds of brackets are in the .tex file and not on the page.
- In SICatalogue, Lemma 5 has one term in Lean code (`@decide _ (D.sameTest E c)`).
- Some of the notation is invented here, such as `ν_θ` for the quotient map and `N_{<n}` for `Fin n`.

## Links

`tool/ToLinked.lean` writes several files as one LaTeX document whose logical structure can be followed by clicking. The sample has nine modules of `Variety/` and seven of `Universal/`, 254 items.

- A symbol or phrase links to its definition. Blue goes to an item in the document, green to the line of the Lean source on GitHub, at a fixed commit.
- So do the names and numbers in a proof sketch.
- "Uses" (or "Also uses") lists what the checked proof or definition rests on and the text above does not already link. It is read from the compiled library, so it includes what tactics and instances brought in. A definition that is only part of another one in the item is left out; without this rule the lists of the sample would have 1292 more entries.
- "Used by" lists the items of the document that use this one. If there are more than 30, the list is at the end of the document.

In the sample, all 1961 links inside the document lead to an existing place, and the 533 different places in the Lean source were checked against the source at that commit: wherever the link shows a name, it is the name declared there. The links are added only in this document: without them its items are the text of the unlinked pages, and all 122 files still come back unchanged.

Not covered: the document cannot be read back into Lean itself. A symbol whose printed form has no part that can stand alone has no link (148 of 991 uses of the table's symbols in the sample), nor has a notion without a word in the table. "Uses" does not name Lean's own library. The whole library in one document (102 files) needed more memory than the test machine had.

    bash tool/linked.sh UniversalAlgebra "Title" out.tex https://github.com/…/blob/<commit> UniversalAlgebra/Variety/HSP.lean UniversalAlgebra/Variety/Basic.lean

## The letter for an algebra

A variable for a model on the set `A` is printed as a bold **A**, whatever its Lean name, and a second one on the same set as **A′**. The LaTeX reads `\alg{A}{a}`: the page shows the first part, Lean takes the second. The rule is `algSet` and `Style.bind` in `tool/Mid.lean`, and the notation sheet states it in full. A model that a function binds without its type (`fun a => …`) keeps its plain Lean name.

After the notation was revised, the returned Lean text of all 16 files is the same as before, byte for byte, and `Compare.lean` gives the numbers in the table above again.

## Edits tried on Quotient.tex

A renamed bound variable and a changed comment came through and were reported by `Compare.lean`. A false statement, and the two sides of an equivalence swapped, were rejected by Lean because the old proof no longer fits. A missing brace, an unknown phrase and an unknown symbol were refused by the reader. Another letter in the first part of `\alg` left the Lean file as it was; `\alg` with one part missing was refused.

## Formulas in Markdown

Formulas stand between single dollar signs, `$...$`. An earlier version put backticks inside the dollar signs, a form that GitHub documents and most other viewers do not know. With plain dollar signs many viewers read the Markdown before the formula, so the printer avoids what Markdown would change: `\lbrack` and `\rbrack` for square brackets (otherwise `[σ](ρ)` is a link), `\lbrace` and `\rbrace` for `\{` and `\}`, `\vert` for `|`, a space after `<`, and spaces around `_` after a bracket (otherwise it can start italics).

Tried on the pages of 11 files, 1214 formulas: commonmark.js, markdown-it and marked left every formula as written; KaTeX, MathJax, the KaTeX plugin made for VS Code and the one for marked accepted all of them. Pandoc also turned the two samples into PDF, without their Lean blocks. Not tried: GitHub, its phone app, and the VS Code, Obsidian and Typora programs themselves.

## Commands

    export LEAN_PATH=<folder with the compiled UniversalAlgebra modules>
    bash tool/lean2tex.sh UniversalAlgebra/Basic/Core.lean Core Core.tex
    bash tool/tex2lean.sh Core.tex New/Core.lean                        # Lean checks the result
    bash tool/tex2lean.sh Core.tex New/Core.lean UniversalAlgebra/Basic/Core.lean   # and compares it with the original
    bash tool/check.sh UniversalAlgebra/Basic/Core.lean UniversalAlgebra/Horn/Orders.lean            # the whole trip, one line for each file
    bash tool/lean2md.sh UniversalAlgebra/Basic/Core.lean Core.md

Run them from the folder that contains `UniversalAlgebra/`. The first one compiles the tool. This tool is separate from the one for Mathlib's lattice file, in `../lattice-file`, whose words it does not have yet.

`check.sh` and `tex2lean.sh` with an original end with exit code 0 only if nothing differs. The comparison covers names, types, values and proofs, argument names, kinds of brackets, universe names, docstrings and the number of recorded attributes.

Not translated: the project's examples and its tests. The Python tools were not run.
