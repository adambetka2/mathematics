#!/bin/sh
# Usage from the checkout root: sh conjectures/lean/wave3/homotopy_classes/verify.sh
set -eu
cd "$(dirname "$0")/../../../.."
module=wave3.homotopy_classes.proof
root=Wave3.Classes.deLeo
lake build "+$module"
lake env lean -DwarningAsError=true conjectures/lean/wave3/homotopy_classes/audit.lean
mkdir -p .scratch
work=$(mktemp -d .scratch/homotopy-classes.XXXXXX)
trap 'rm -f "$work/export"; rmdir "$work"' EXIT
lake env "$(lean --print-prefix)/bin/leanexport" "$module" -- "$root" > "$work/export"
test -s "$work/export"
lake check --from-export "$work/export" --paranoid
