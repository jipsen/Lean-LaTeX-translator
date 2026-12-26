# Third trial: Mathlib's whole lattice file, both ways (Dec 25, 2026)

Lean prints Mathlib's Order/Lattice.lean as one LaTeX document, reads the LaTeX back and
writes the whole Lean file again. Lean accepts it, and the comparison with Mathlib finds
no differences in the declarations.

- lattice.pdf / lattice.tex: the document (20 pages)
- Lattice-returned.lean: the Lean file written from lattice.tex alone
- sample/: a two-page sample on residuated lattices, filters, sublattices and homomorphisms,
  written to test the format

## Using it
Lean 4.34.0 and a Mathlib checkout at commit 5ed2965, with the modules you import built.

    export MATHLIB=/path/to/mathlib4
    bash lean2tex.sh File.lean            # File.tex and File.pdf
    bash tex2lean.sh File.tex New.lean    # back to Lean, checked by Lean
    bash whichside.sh File.lean File.tex  # which items changed, and on which side
    bash mathlib-lattice.sh               # repeats the whole test on Order/Lattice.lean

- Words.lean holds every symbol, noun and adjective. Add a line for a class of your own.
  `squareSymbols` switches the printed joins and meets between ∨, ∧ and ⊔, ⊓; both are read.
- Your own text goes between \begin{leanremark} and \end{leanremark}. It may hold formulas
  in dollar signs, and comes back as a Lean comment.
- In the .tex file, \leandocsfalse hides docstrings, \leansketchesfalse hides proof sketches,
  \leanattrstrue prints Lean's attributes.

## Results on Order/Lattice.lean
- 231 commands: 149 statements printed as sentences (105 lemmas, 19 constructions, 25 instances),
  4 classes, 4 pairs of names, 10 headings, 58 unprinted set-up or attribute commands.
- 5 lemmas have no sentence and appear as Lean code with the reason: the two theorems on
  maxDefault and minDefault, Subtype.coe_sup, Subtype.mk_sup_mk, and the theorem that two
  constructions give the same order.
- All 518 names of the compiled file have the same type, binder kinds (also inside hypotheses),
  variable names, universe names, value or proof, protected, reducibility and docstring; simp
  marks, instance priorities and duals agree name by name.
- 56 of the 149 statements needed an unprinted option, mostly about binders and their order.
- control-output.txt: four deliberate changes to the .tex, all reported by the comparison.
- refuse-output.txt: 17 faulty edits, all refused with a message.
- Some tables internal to Lean's compiler and build system differ by one entry.

The first control run showed that the comparison looked only at the outermost binders. It now
looks at all of them. The semilattice section, tested earlier with the weaker comparison, is
part of this file and passes the stronger one.

## What stays outside the format
- Proofs travel as unprinted Lean. The sketch is computed from the Lean proof: the results it
  names, the kind of argument, and the steps of a `calc`. It is skipped on the way back.
- For 16 constructions and instances the sentence says that a structure exists, and the PDF notes that
  its operations are defined in the Lean code only.
- Layout: blank lines and line breaks are not kept, `lemma` comes back as `theorem`, and
  `variable` lines come back only where a declaration without a sentence needs them.
- Comments between items come back; a comment inside a list of fields does not.

## Files of the tool
Words.lean (tables), Form.lean (middle form and LaTeX printer), Read.lean (LaTeX reader),
Write.lean (Lean printer), Print.lean (from compiled Lean), Sketch.lean (proof sketches),
ToTex.lean, ToLean.lean, Sync.lean (which side changed), Compare.lean, Attributes.lean, Refuse.lean.
