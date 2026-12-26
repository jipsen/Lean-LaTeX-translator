#!/bin/bash
# Lean → LaTeX and PDF for one file: bash lean2tex.sh Sample.lean   (makes Sample.tex and Sample.pdf)
# The Lean file must compile, and needs `import Mathlib…` or its own imports on LEAN_PATH.
source "$(dirname "${BASH_SOURCE[0]}")/build.sh" || exit 1
set -e
f=$1; m=$(basename "$f" .lean); out=${2:-$m.tex}
export LEAN_PATH=$LEAN_PATH:$PWD
[ -f twoway.sty ] || cp "$TOOL/twoway.sty" .
lean -o "$m.olean" "$f"
printf 'import %s\nimport ToTex\nrun_cmd toTex `%s "%s" "%s"\n' "$m" "$m" "$f" "$m.body.tmp" > "$m.print.tmp.lean"
lean "$m.print.tmp.lean" | tee "$m.print.txt"
{ sed "s/\\\\title{.*}/\\\\title{$(echo "$m" | tr _ ' ')}/; s/\\\\date{.*}/\\\\date{Printed from $m.lean by Lean}/" "$TOOL/preamble.tex"; cat "$m.body.tmp"; echo '\end{document}'; } > "$out"
rm "$m.body.tmp" "$m.print.tmp.lean"
[ -n "$NOPDF" ] || { pdflatex -interaction=nonstopmode "$out" > /dev/null; pdflatex -interaction=nonstopmode "$out" | grep -E '^!|Output written' ; }
