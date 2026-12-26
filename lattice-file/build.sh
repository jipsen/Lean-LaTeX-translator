#!/bin/bash
# Compiles the tool. Set MATHLIB to a Mathlib checkout first; `source build.sh` also sets LEAN_PATH.
: "${MATHLIB:?set MATHLIB to a Mathlib checkout}"
export TOOL=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
LEAN_PATH=$MATHLIB/.lake/build/lib/lean
for p in "$MATHLIB"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH=$LEAN_PATH:$p; done
export LEAN_PATH=$LEAN_PATH:$TOOL
for f in Words Form Read Write Print Sketch ToTex; do
  if [ ! -f "$TOOL/$f.olean" ] || [ -n "$(find "$TOOL" -name '*.lean' -path "$TOOL/[WFRPST]*" -newer "$TOOL/$f.olean" | grep -E '/(Words|Form|Read|Write|Print|Sketch|ToTex).lean$')" ]; then
    lean -o "$TOOL/$f.olean" "$TOOL/$f.lean" || return 1 2>/dev/null || exit 1
  fi
done
