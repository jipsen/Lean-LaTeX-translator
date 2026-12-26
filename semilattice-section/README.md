# Second trial: Mathlib's whole semilattice section, both ways (Dec 25, 2026)

A Lean program prints lines 62 to 354 of Mathlib's Order/Lattice.lean as one LaTeX
document, reads the LaTeX back, and puts the result in place of the original lines.
Lean accepts the whole file, and the program compares it with Mathlib's.

- section.pdf / section.tex: the document. The .tex holds the sentences, the options and,
  unprinted, the Lean proofs.
- section-returned.lean: the Lean code read back from section.tex.
- Lattice-returned.lean: Mathlib's file with that section in it.
- TwoWay.lean: tables of symbols, nouns and adjectives, the LaTeX printer and reader, the Lean printer.
- Print.lean: from Lean declarations to items. ToTex.lean and ToLean.lean: the two directions.
- Compare.lean, Attributes.lean, compare-output.txt: the comparison with Mathlib.
- control-output.txt: the same comparison after deliberate changes to the .tex. All of them were reported.
- Refuse.lean, refuse-output.txt: ten faulty edits, all refused with a message.
- twoway.sty, preamble.tex: page layout. \leandocsfalse hides Mathlib's remarks.
- run.sh: repeats the printing, reading, compiling and comparing.

## Results
- 59 items: 43 lemmas, 2 classes, 2 constructions, 5 instances, 2 pairs of names,
  4 attribute commands, 1 heading. None was left out.
- 120 named declarations (with duals and helpers Lean makes) have the same type, binders,
  argument names, universe names, value or proof, protected, reducibility and docstring.
  Simp marks, instance priorities and duals agree name by name.
- 9 of 50 statements needed an unprinted option about binders, order or universes.
- Three tables internal to Lean's compiler have one entry fewer, because the returned
  file writes `sup a b := a ⊔ b` where Mathlib writes `(· ⊔ ·)`.

## Not kept
- Three Lean comments (one note, two FIXME blocks), blank lines, and the lines
  `section`, `variable` and `end`. Each returned lemma carries its own variables.

## Not tested
- The rest of the lattice file, subsets, maps, other structures, proofs in sentences.
- Free prose between items is refused.

## Rerunning
Lean 4.34.0 and Mathlib at commit 5ed2965, after `lake build Mathlib.Order.Lattice`:

    MATHLIB=/path/to/mathlib4 bash run.sh
    pdflatex section.tex   (twice)
