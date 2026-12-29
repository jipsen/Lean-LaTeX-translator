#!/bin/bash
# linked.sh Library Title out.tex sources-url File1.lean File2.lean …
# One LaTeX document with links for several files, given in the order in which they build on each other.
# Run it from the folder that contains the library; LEAN_PATH must hold its compiled modules.
HERE=$(cd "$(dirname "$0")" && pwd); [ -n "$TOOL_OUT" ] || . "$HERE/build.sh"
lean --run "$HERE/ToLinked.lean" "$@" && cp "$HERE"/{twoway,words,links}.sty "$(dirname "$3")"/
