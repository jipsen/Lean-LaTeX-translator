#!/bin/bash
# Which side changed since the LaTeX was printed: bash whichside.sh Sample.lean Sample.tex
source "$(dirname "${BASH_SOURCE[0]}")/build.sh" || exit 1
set -e
NOPDF=1 bash "$TOOL/lean2tex.sh" "$1" fresh.tmp.tex > /dev/null
lean --run "$TOOL"/Sync.lean fresh.tmp.tex "$2"; rm fresh.tmp.tex
