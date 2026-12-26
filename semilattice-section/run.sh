#!/bin/bash
# usage: MATHLIB=/path/to/mathlib4 bash run.sh   (after: lake build Mathlib.Order.Lattice)
# Prints the section, reads it back, compiles the returned file and compares it with Mathlib's.
# Works in ./build and changes nothing in the Mathlib folder.
set -e
: "${MATHLIB:?set MATHLIB to a Mathlib checkout}"
B=$(cd "$(dirname "$0")" && pwd)/build
mkdir -p "$B/back" "$B/farm"; cp "$B"/../*.lean "$B"/../preamble.tex "$B"/../twoway.sty "$B/"; cd "$B"
O=$MATHLIB/.lake/build/lib/lean
rest=""; for p in "$MATHLIB"/.lake/packages/*/.lake/build/lib/lean; do rest=$rest:$p; done
core=$(lean --print-prefix)/lib/lean
export MATHLIB LEAN_PATH=$O$rest:$B MODULE=Mathlib.Order.Lattice FIRST=62 LAST=354 TEXOUT=section.body.tex
lean -o TwoWay.olean TwoWay.lean; lean -o Print.olean Print.lean
lean ToTex.lean | tee print-output.txt
{ cat preamble.tex section.body.tex; echo '\end{document}'; } > section.tex
lean --run ToLean.lean section.tex "$MATHLIB/Mathlib/Order/Lattice.lean" 62 354 back/Lattice.lean
# farm: Mathlib's compiled files, with only Order/Lattice replaced by the returned one
cp -rs "$O/." farm/ 2>/dev/null || true
rm -f farm/Mathlib/Order/Lattice.*
(cd "$MATHLIB" && lean --setup .lake/build/ir/Mathlib/Order/Lattice.setup.json \
  -o "$B/farm/Mathlib/Order/Lattice.olean" -i "$B/farm/Mathlib/Order/Lattice.ilean" "$B/back/Lattice.lean")
lean --run Compare.lean "$O$rest:$core" "$B/farm$rest:$core" 62 354 | tee compare-output.txt
LEAN_PATH=$O$rest:$core lean Attributes.lean > attr.a
LEAN_PATH=$B/farm$rest:$core lean Attributes.lean > attr.b
tail -1 attr.a; cmp attr.a attr.b && echo "attributes: no differences"
