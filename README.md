# Lean-LaTeX translator

A two-way translator between Lean 4 and LaTeX, written in Lean. It prints a Lean file as mathematics that a reader without Lean can follow, as LaTeX and PDF, and reads the same LaTeX back into Lean.

To see what it produces, open one of these:

- [`lattice-file/lattice.pdf`](lattice-file/lattice.pdf): Mathlib's `Order/Lattice.lean`, 20 pages
- [`lattice-file/sample/Sample.pdf`](lattice-file/sample/Sample.pdf): two pages on residuated lattices, filters, sublattices and homomorphisms
- [`equational/Equational.pdf`](equational/Equational.pdf): 16 files of [Universal Algebra in Lean](https://github.com/jipsen/Universal-Algebra-in-Lean), 46 pages

## What is here

| Folder | Contents |
|---|---|
| [`equational/`](equational/README.md) | The newest tool, in `equational/tool/`, for the Equational library, with its LaTeX, PDF, returned Lean files and two Markdown samples |
| [`lattice-file/`](lattice-file/README.md) | The tool for Mathlib files, tested on the whole of `Order/Lattice.lean` |
| [`semilattice-section/`](semilattice-section/README.md) | An earlier step: the semilattice section of that file |
| [`TRIAL.md`](TRIAL.md) and the files beside it | The first step: single lemmas, starting with `sup_le` |
| [`equational/notation/`](equational/notation/README.md) | The notation that the Equational tool prints, with the changes of December 26, 2026 |

The two tools are separate and each has its own table of words and symbols: `equational/tool/Voc.lean` and `lattice-file/Words.lean`. Each folder's README gives its results and its limits.

## Running it

You need Lean (`lean` on the PATH) and, for PDFs, `pdflatex`. The Mathlib tool was run with Lean 4.34.0, the Equational tool with Lean 4.37.1.

### Files that use Mathlib

Use a Mathlib checkout at commit `5ed2965` with the modules you import already built.

    export MATHLIB=/path/to/mathlib4
    cd lattice-file/sample
    bash ../lean2tex.sh Sample.lean               # Lean to LaTeX and PDF
    bash ../tex2lean.sh Sample.tex SampleBack.lean # LaTeX to Lean, checked by Lean

`bash lattice-file/mathlib-lattice.sh` repeats the whole test on `Order/Lattice.lean`.

### Files of the Equational library

The tool is for version 0.17.0 of the library, with the Lean version that it pins, 4.37.1. Build the library with `lake build`. Then, in the folder that contains `UniversalAlgebra/`:

    export LEAN_PATH=$PWD/.lake/build/lib/lean
    T=/path/to/this/repository/equational/tool
    bash $T/lean2tex.sh UniversalAlgebra/Basic/Core.lean Core Core.tex
    bash $T/tex2lean.sh Core.tex CoreBack.lean UniversalAlgebra/Basic/Core.lean   # Lean checks the result and compares
    bash $T/check.sh UniversalAlgebra/*/*.lean                           # the whole trip for many files
    bash $T/lean2md.sh UniversalAlgebra/Basic/Core.lean Core.md

For a PDF, put `twoway.sty` and `words.sty` from `equational/tool/` beside `Core.tex` and run `pdflatex` twice.

## License

Apache License 2.0, see [LICENSE](LICENSE). Some files are translations of other work under the same license, listed in [NOTICE](NOTICE).
