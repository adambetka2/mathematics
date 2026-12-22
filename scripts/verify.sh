#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
targets() { uv run --with pyarrow python -B scripts/targets.py "$@"; }
case "${1:-}" in
  "") ./scripts/bootstrap.sh; set -- base ;;
  build)
    set -- +Gromov.Curved.Region.Program $(targets modules)
    exec lake build "$@" ;;
  list) targets names; printf '%s\n' build integration wightman; exit ;;
  dp-coloring) uv run python -B conjectures/solved/kaul-mudrock-dp-coloring/experiments/compile_cube.py ;;
  integration|wightman) name=$1; shift; exec "./scripts/$name.sh" "$@" ;;
esac
row=$(targets show "$1") || { echo "Unknown check. Run sh scripts/verify.sh list" >&2; exit 2; }
tab=$(printf '\t')
IFS=$tab read -r modules dir statements <<END
$row
END
exec ./scripts/run.sh "$modules" "$dir" "$statements"
