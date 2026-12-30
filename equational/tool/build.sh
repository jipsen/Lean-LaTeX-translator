#!/bin/bash
# Compile the tool with Lean. Needs `lean` on the PATH, and LEAN_PATH naming the folder with the compiled UniversalAlgebra modules.
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd); export TOOL_OUT=${TOOL_OUT:-$(mktemp -d)}
export LEAN_PATH=$LEAN_PATH:$TOOL_OUT
( cd "$HERE" && for f in Voc Mid FromLean Read Write; do lean -o "$TOOL_OUT/$f.olean" $f.lean || exit 1; done )
