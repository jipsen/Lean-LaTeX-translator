#!/bin/bash
# The whole trip for Mathlib's Order/Lattice.lean, and the comparison with Mathlib.
# MATHLIB=/path/to/mathlib4 bash mathlib-lattice.sh   (after: lake build Mathlib.Order.Lattice)
# Works in ./out and changes nothing in the Mathlib folder.
cd "$(dirname "${BASH_SOURCE[0]}")"; source ./build.sh || exit 1
set -e
mkdir -p out/farm; out=$TOOL/out; O=$MATHLIB/.lake/build/lib/lean; src=$MATHLIB/Mathlib/Order/Lattice.lean
printf 'import Mathlib.Order.Lattice\nimport ToTex\nrun_cmd toTex `Mathlib.Order.Lattice "%s" "%s"\n' "$src" "$out/body.tex" > out/print.lean
lean out/print.lean | tee out/print-output.txt
{ cat preamble.tex out/body.tex; echo '\end{document}'; } > out/lattice.tex
lean --run ToLean.lean out/lattice.tex out/Lattice.lean
# Mathlib's compiled files, with only Order/Lattice replaced by the returned one
[ -d out/farm/Mathlib ] || cp -rs "$O/." out/farm/
rm -f out/farm/Mathlib/Order/Lattice.*
(cd "$MATHLIB" && lean --setup .lake/build/ir/Mathlib/Order/Lattice.setup.json \
  -o "$out/farm/Mathlib/Order/Lattice.olean" -i "$out/farm/Mathlib/Order/Lattice.ilean" "$out/Lattice.lean") && echo "Lean accepts the returned file"
rest=${LEAN_PATH#"$O"}; core=$(lean --print-prefix)/lib/lean
lean --run Compare.lean "$O$rest:$core" "$out/farm$rest:$core" 1 100000 | tee out/compare-output.txt
LEAN_PATH=$O$rest:$core lean Attributes.lean > out/attr.a; LEAN_PATH=$out/farm$rest:$core lean Attributes.lean > out/attr.b
{ echo "attributes, name by name (simp, instance and priority, dual, reducibility):"; tail -1 out/attr.a
  cmp -s out/attr.a out/attr.b && echo "  no differences" || diff out/attr.a out/attr.b; } | tee -a out/compare-output.txt
cp twoway.sty out/; cd out; for i in 1 2; do pdflatex -interaction=nonstopmode lattice.tex > /dev/null; done
grep -E '^!|Overfull|undefined|Output written' lattice.log
