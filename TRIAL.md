# Trial of a two-way Lean and LaTeX format (Dec 25, 2026)

A small Lean program prints lemmas of Mathlib as LaTeX sentences, reads the LaTeX
back, and has Lean compare the result with the original. It is a trial for the plan,
not the finished tool.

- trial.pdf / trial.tex: the 49 lemmas that make the trip, as a reader sees them.
  Lemma 3, sup_le, is the lemma chosen for the trial.
- RoundTrip.lean: the program. One table of symbols and one of nouns serve both directions.
- Trial.lean, trial-output.txt: sup_le in both directions, five edits of its LaTeX, and a control.
- Sweep.lean, sweep-output.txt: the same trip for all 102 declarations that
  Mathlib/Order/Lattice.lean writes with the word "theorem".
- roundtrip.sty: the page layout. \leandetailstrue prints what the options carry.

## Results
- sup_le and its dual le_inf come back with the same type, binder kinds, argument
  names and universe; Lean checks both and no axioms are used.
- 49 of 102 theorems make the trip, with attributes and proof. 46 need no note on
  binders; 3 need one (sup_le_sup_left, sup_le_sup_right, inf_sup_self).
- The other 53 are refused with a reason, mostly functions, predicates, order duals,
  negation, existence statements and max/min.
- Editing the LaTeX changes the Lean statement. When the old proof no longer fits, Lean says so.

## Limits
- Each lemma is read by itself, not a whole file. Definitions, instances, aliases,
  comments, sections and `variable` lines are not handled.
- Proofs travel as unprinted Lean text. No sketch is printed.
- A dual is printed only when the attribute names it.

## Versions and rerunning
Lean 4.34.0, compiled from the official source (tag v4.34.0), and Mathlib at commit
5ed2965. The earlier PDFs used the newer Mathlib commit d39fa88. sup_le is the same in both.

In a Mathlib checkout where `lake build Mathlib.Order.Lattice` has run:

    export MATHLIB=/path/to/mathlib4
    cp RoundTrip.lean Trial.lean Sweep.lean $MATHLIB && cd $MATHLIB
    lake env lean -o RoundTrip.olean RoundTrip.lean
    LEAN_PATH=$(lake env printenv LEAN_PATH):. lean Trial.lean
    LEAN_PATH=$(lake env printenv LEAN_PATH):. TEXOUT=lemmas.body.tex lean Sweep.lean
