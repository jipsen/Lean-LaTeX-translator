#!/bin/bash
# lean2tex.sh File.lean Title out.tex     Lean -> LaTeX; run pdflatex twice on the result, with twoway.sty and words.sty beside it
HERE=$(cd "$(dirname "$0")" && pwd); [ -n "$TOOL_OUT" ] || . "$HERE/build.sh"
lean --run "$HERE/ToTex.lean" "$@"
