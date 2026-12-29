#!/bin/bash
# check.sh UniversalAlgebra/Basic/Core.lean UniversalAlgebra/Morphism/Hom.lean ...     Lean -> LaTeX -> Lean for each file, and the comparison.
# One line for each file; exit code 1 if one of them does not come back the same. KEEP=folder keeps the files made.
HERE=$(cd "$(dirname "$0")" && pwd); [ -n "$TOOL_OUT" ] || . "$HERE/build.sh"
K=${KEEP:-$(mktemp -d)}; bad=0; mkdir -p "$K"
for f in "$@"; do
  f=${f#./}; n=${f%.lean}; o=$K/${n//\//_}
  if ! lean --run "$HERE/ToTex.lean" "$f" "${n#*/}" "$o.tex" > "$o.txt" 2>&1; then r="NOT PRINTED"
  else
    bash "$HERE/tex2lean.sh" "$o.tex" "$o.lean" "$f" >> "$o.txt" 2>&1
    case $? in 0) r=same;; 1) r=DIFFERS;; *) r="NOT ACCEPTED";; esac
  fi
  [ "$r" = same ] || bad=1
  echo "$r: $f"; [ "$r" = same ] || grep -E 'differs: (#\[\(|[0-9])|only in the .*: \[.+\]|error|exception|not understood' "$o.txt" | sort -u | cut -c1-240 | sed 's/^ */    /'
done
exit $bad
