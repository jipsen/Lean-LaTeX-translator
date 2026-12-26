#!/bin/bash
# LaTeX → Lean: bash tex2lean.sh Sample.tex SampleBack.lean   (writes the Lean file and has Lean check it)
source "$(dirname "${BASH_SOURCE[0]}")/build.sh" || exit 1
set -e
lean --run "$TOOL"/ToLean.lean "$1" "$2"
lean -o "$(basename "$2" .lean).olean" "$2" && echo "Lean accepts $2"
