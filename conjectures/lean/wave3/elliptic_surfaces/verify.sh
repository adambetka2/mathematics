#!/bin/sh
# Usage from the checkout root: sh conjectures/lean/wave3/elliptic_surfaces/verify.sh
set -eu
cd "$(dirname "$0")/../../../.."
module=wave3.elliptic_surfaces.bolza
root=Wave3.Elliptic.bolza
lake build "+$module"
lake env lean -DwarningAsError=true conjectures/lean/wave3/elliptic_surfaces/audit.lean
mkdir -p .scratch
work=$(mktemp -d .scratch/elliptic-surfaces.XXXXXX)
trap 'rm -f "$work/export"; rmdir "$work"' EXIT
lake env "$(lean --print-prefix)/bin/leanexport" "$module" -- "$root" > "$work/export"
test -s "$work/export"
lake check --from-export "$work/export" --paranoid
