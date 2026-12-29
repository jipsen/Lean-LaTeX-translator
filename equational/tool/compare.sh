#!/bin/bash
# compare.sh UniversalAlgebra/Basic/Core.lean New.lean     Lean compiles New.lean in place of the original and compares every declaration.
# Exit code: 0 the same, 1 something differs, 2 Lean does not accept New.lean.
# Run it from the folder that contains UniversalAlgebra/, with LEAN_PATH naming the folder with the compiled modules.
HERE=$(cd "$(dirname "$0")" && pwd)
old=$1; new=$2; path=${old%.lean}; path=${path#./}; mod=${path//\//.}
core=$(lean --print-prefix)/lib/lean
IFS=: read -ra dirs <<< "$LEAN_PATH"
for d in "${dirs[@]}"; do [ -f "$d/$path.olean" ] && lib=$(cd "$d" && pwd) && break; done
[ -n "$lib" ] || { echo "no compiled $mod on LEAN_PATH"; exit 2; }
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
mkdir -p "$W/src/$(dirname "$path")" "$W/lib"; cp "$new" "$W/src/$path.lean"
# the library, with only this module replaced
cp -rs "$lib/." "$W/lib/"; rm -f "$W/lib/$path".*
lean -R "$W/src" -o "$W/lib/$path.olean" "$W/src/$path.lean" > "$W/lean.txt" 2>&1 || {
  echo "Lean does not accept $new:"; grep -A4 'error' "$W/lean.txt" | sed "s#$W/src/##" | head -20; exit 2; }
lean --run "$HERE/Compare.lean" "$lib:$core" "$W/lib:$core" 1 1000000 "$mod" "$mod"
