#!/bin/bash
# tex2lean.sh File.tex New.lean                          LaTeX -> Lean, and Lean checks the result
# tex2lean.sh File.tex New.lean UniversalAlgebra/File.lean     also compares it with the original, see compare.sh
HERE=$(cd "$(dirname "$0")" && pwd); [ -n "$TOOL_OUT" ] || . "$HERE/build.sh"
lean --run "$HERE/ToLean.lean" "$1" "$2" || exit 2
if [ -n "$3" ]; then bash "$HERE/compare.sh" "$3" "$2"; else lean "$2" && echo "Lean accepts $2"; fi
