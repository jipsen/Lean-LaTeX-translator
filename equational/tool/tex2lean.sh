#!/bin/bash
# tex2lean.sh File.tex New.lean     LaTeX -> Lean; compile the result with Lean to check it
HERE=$(cd "$(dirname "$0")" && pwd); [ -n "$TOOL_OUT" ] || . "$HERE/build.sh"
lean --run "$HERE/ToLean.lean" "$@"
