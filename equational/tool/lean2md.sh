#!/bin/bash
# lean2md.sh File.lean out.md     Lean -> Markdown with formulas between dollar signs, for reading only
HERE=$(cd "$(dirname "$0")" && pwd); [ -n "$TOOL_OUT" ] || . "$HERE/build.sh"
lean --run "$HERE/ToMarkdown.lean" "$@"
