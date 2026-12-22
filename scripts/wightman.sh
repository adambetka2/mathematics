#!/bin/sh
set -eu
[ "$#" -le 1 ] || { echo "usage: $0 [path/to/OpenAI-YM-20261104/lean]" >&2; exit 2; }
src=; if [ "$#" -eq 1 ]; then src=$(cd "$1" && pwd); fi
cd "$(dirname "$0")/.."
mkdir -p .scratch
work=$(mktemp -d "$PWD/.scratch/wilson-check.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
mkdir "$work/YangMills"
rev=c1bb5a5566b2bad9d593980d470439f815895317
source_file() {
  file=YangMills/"$1".lean
  if [ -n "$src" ]; then cp "$src/$file" "$work/$file"
  else curl -fsSL --proto '=https' --proto-redir '=https' \
    "https://raw.githubusercontent.com/yang-mills-group/OpenAI-YM-20261104/$rev/lean/$file" -o "$work/$file"
  fi
  [ "$(git hash-object --no-filters "$work/$file")" = "$2" ] || { echo "Unexpected source for $file at $rev" >&2; exit 1; }
}
source_file Geometry a0df1b6f50f915ac09918664d84fb6887de57d1f
source_file Wightman 8d9b0211bd08a476c6df0be1ec1643deec585883
lake build +MassGap.Final Mathlib.Analysis.Distribution.TestFunction Mathlib.Topology.Algebra.Star.Unitary
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
lean_cmd=$(lake env which lean)
for f in Geometry Wightman; do
  "$lean_cmd" --root="$work" -o "$work/YangMills/$f.olean" "$work/YangMills/$f.lean"
done
cp yang-mills/lean/Wightman/WightmanGap.lean "$work/WightmanGap.lean"
"$lean_cmd" --root="$work" -DwarningAsError=true -o "$work/WightmanGap.olean" \
  "$work/WightmanGap.lean" > "$work/log" || { cat "$work/log"; exit 1; }
cat "$work/log"
uv run python scripts/audit.py axioms "$work/WightmanGap.lean" "$work/log"
roots=$(awk '/^#print axioms / { print $3 }' "$work/WightmanGap.lean")
"$("$lean_cmd" --print-prefix)/bin/leanexport" WightmanGap -- $roots > "$work/export"
test -s "$work/export"
lake check --from-export "$work/export" --paranoid
