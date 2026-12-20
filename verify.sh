#!/bin/sh
# Registry columns are key, Lean module, audit directory and statement location.
set -eu
cd "$(dirname "$0")"
case "${1:-}" in
  "") ./bootstrap.sh; set -- base ;;
  build)
    # Include the regional project, which has no separate audit file.
    set -- +gromov.curved.region.program
    while read -r name lib dir statements; do
      set -- "$@" "+$lib"
    done < checks/targets.tsv
    exec lake build "$@" ;;
  list) cut -f1 checks/targets.tsv; printf '%s\n' build integration crossover wightman; exit ;;
  dp-coloring) python3 -B coloring/compile_cube.py ;;
  integration|crossover|wightman) name=$1; shift; exec "./checks/$name.sh" "$@" ;;
esac
while read -r name lib dir statements; do
  if [ "$name" = "$1" ]; then
    exec ./checks/run.sh "$lib" "$dir" "$statements" </dev/null
  fi
done < checks/targets.tsv
echo "Unknown check. Run ./verify.sh list" >&2
exit 2
