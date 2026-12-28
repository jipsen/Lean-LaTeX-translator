# Equational library: Lean to LaTeX and back, and a Markdown sample

December 25, 2026; notation revised December 26, 2026. Input: the 16 Lean files Peter attached, which are byte for byte the same as the copies in the project zip. The zip supplied the modules they import. Nothing in the project was changed. It pins Lean 4.37.1; everything here was run with Lean 4.34.0, which compiles these files as they stand.

- `Equational.pdf`: all 16 PDFs in one file, 46 pages. `pdf/` has them one by one.
- `pdf/BandGenerated.pdf`: the 86 declarations that `equational class Band` writes, as statements. For reading only.
- `latex/`: the LaTeX that Lean reads back, with `twoway.sty` (layout) and `words.sty` (notation).
- `lean-returned/Equational/`: the Lean files made from that LaTeX.
- `markdown/`: two samples, Closure and Quotient, with formulas between plain dollar signs. For reading only.
- `tool/`: the tool, written in Lean. The notation table is `Voc.lean`, one line for each notation.
- `notation/notation-sheet.pdf`: the notation in use, and what changed on December 26.

## File by file

"Same" means: the returned file compiles, and every declaration has the same type, value or proof, argument names, kinds of brackets, universe names and docstring as the original, with the same number of recorded attributes (`Compare.lean`).

| File | Returned | In sentences | Value or construction left in Lean | Shown as Lean code | Names compared |
|---|---|---|---|---|---|
| Core | same | 15 | 0 | 0 | 79 |
| Bridge | same | 8 | 0 | 0 | 27 |
| Closure | same | 7 | 2 | 0 | 13 |
| Deduction | same | 17 | 0 | 0 | 64 |
| Theory | same | 7 | 0 | 0 | 7 |
| Quotient | same | 34 | 1 | 0 | 74 |
| Category | same | 16 | 0 | 1 | 61 |
| Free | same | 18 | 2 | 0 | 25 |
| Compactness | same | 9 | 0 | 0 | 28 |
| Presentation | same | 21 | 0 | 0 | 22 |
| SICatalogue | same | 19 | 1 | 0 | 52 |
| DeriveAlgebra | same | 2 | 0 | 11 | 14 |
| DeriveFree | same | 0 | 0 | 6 | 8 |
| DeriveInduction | same | 0 | 0 | 1 | 1 |
| DerivePresented | same | 1 | 0 | 1 | 2 |
| Generate | same | 0 | 0 | 16 | 23 |

The last five are mostly programs that write Lean declarations, so they appear as code with their comments as text. For them "same" says little about the format.

## The rest of the library

December 27, 2026. `tool/check.sh` takes a file through the whole trip, Lean to LaTeX to Lean, and compares the result with the original. All 82 modules in `Equational/` of version 0.14.1 come back the same; before the changes of that day 60 did. This run used Lean 4.34.0 as well.

- In four modules (`Extension/Atomic`, `Horn/Basic`, `Horn/Subdirect`, `TermConditions`) some types or proofs are the same only up to the order of universes in `max`, or a universe name that Lean makes up from the text of the file. The comparison says where.
- The LaTeX and PDFs in this folder are still those of the 16 files above; the changes left their LaTeX and Lean text as it was.
- Notation covers the 16 files. In the other modules, constants without a row in `Voc.lean` are printed with their full Lean name, and some lines are too wide for the page.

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

## The letter for an algebra

A variable for a model on the set `A` is printed as a bold **A**, whatever its Lean name, and a second one on the same set as **A′**. The LaTeX reads `\alg{A}{a}`: the page shows the first part, Lean takes the second. The rule is `algSet` and `Style.bind` in `tool/Mid.lean`, and the notation sheet states it in full. A model that a function binds without its type (`fun a => …`) keeps its plain Lean name.

After the notation was revised, the returned Lean text of all 16 files is the same as before, byte for byte, and `Compare.lean` gives the numbers in the table above again.

## Edits tried on Quotient.tex

A renamed bound variable and a changed comment came through and were reported by `Compare.lean`. A false statement, and the two sides of an equivalence swapped, were rejected by Lean because the old proof no longer fits. A missing brace, an unknown phrase and an unknown symbol were refused by the reader. Another letter in the first part of `\alg` left the Lean file as it was; `\alg` with one part missing was refused.

## Formulas in Markdown

Formulas stand between single dollar signs, `$...$`. An earlier version put backticks inside the dollar signs, a form that GitHub documents and most other viewers do not know. With plain dollar signs many viewers read the Markdown before the formula, so the printer avoids what Markdown would change: `\lbrack` and `\rbrack` for square brackets (otherwise `[σ](ρ)` is a link), `\lbrace` and `\rbrace` for `\{` and `\}`, `\vert` for `|`, a space after `<`, and spaces around `_` after a bracket (otherwise it can start italics).

Tried on the pages of 11 files, 1214 formulas: commonmark.js, markdown-it and marked left every formula as written; KaTeX, MathJax, the KaTeX plugin made for VS Code and the one for marked accepted all of them. Pandoc also turned the two samples into PDF, without their Lean blocks. Not tried: GitHub, its phone app, and the VS Code, Obsidian and Typora programs themselves.

## Commands

    export LEAN_PATH=<folder with the compiled Equational modules>
    bash tool/lean2tex.sh Equational/Core.lean Core Core.tex
    bash tool/tex2lean.sh Core.tex New/Equational/Core.lean                        # Lean checks the result
    bash tool/tex2lean.sh Core.tex New/Equational/Core.lean Equational/Core.lean   # and compares it with the original
    bash tool/check.sh Equational/Core.lean Equational/Horn/Orders.lean            # the whole trip, one line for each file
    bash tool/lean2md.sh Equational/Core.lean Core.md

Run them from the folder that contains `Equational/`. The first one compiles the tool. This tool is separate from the one for Mathlib's lattice file, in `../lattice-file`, whose words it does not have yet.

`check.sh` and `tex2lean.sh` with an original end with exit code 0 only if nothing differs. The comparison covers names, types, values and proofs, argument names, kinds of brackets, universe names, docstrings and the number of recorded attributes.

Not translated: the project's examples and its tests. The Python tools were not run.
