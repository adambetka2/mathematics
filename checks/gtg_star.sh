#!/bin/sh
# Check the algebraic part of the spatial GTG estimate in isolation.
set -eu
mkdir -p .scratch
work=$(mktemp -d "$PWD/.scratch/gtg-star-check.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cp ym/lean/ym_mass_gap/shift/gtg_star.lean "$work/GTGStar.lean"
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
lean_cmd=$(lake env which lean)
"$lean_cmd" --root="$work" -DwarningAsError=true -o "$work/GTGStar.olean" \
    "$work/GTGStar.lean" > "$work/log" || { cat "$work/log"; exit 1; }
cat "$work/log"
set --
for name in gaussSum star face collective; do
    root="YMMassGap.Shift.GTGStar.$name"
    grep -Fxq "'$root' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/log"
    set -- "$@" "$root"
done
"$("$lean_cmd" --print-prefix)/bin/leanexport" GTGStar -- "$@" > "$work/export"
python3 - "$work/export" "$@" <<'PY'
import json
import sys
missing = set(sys.argv[2:])
names = {0: ""}
with open(sys.argv[1], "rb") as stream:
    for line in stream:
        if line.startswith(b'{"in":'):
            obj = json.loads(line)
            part = obj.get("str")
            if part and part["pre"] in names:
                parent = names[part["pre"]]
                names[obj["in"]] = (parent + "." if parent else "") + part["str"]
        elif line.startswith(b'{"thm":'):
            missing.discard(names.get(json.loads(line)["thm"]["name"]))
if missing:
    raise SystemExit(f"Missing exported theorem roots {sorted(missing)}")
print("Confirmed all four GTG star roots.")
PY
lake check --from-export "$work/export" --paranoid
