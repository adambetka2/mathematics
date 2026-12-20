#!/bin/sh
# Replay the direct GTG files after building the repository dependencies.
# With no argument this runs everything. Pass core, heat, budget or action for a smaller check.
set -eu
cd "$(dirname "$0")/.."
mkdir -p .scratch
work=$(mktemp -d "$PWD/.scratch/gtg-direct-check.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
export LEAN_NUM_THREADS=2
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
lean_cmd=$(lake env which lean)
root=ym_mass_gap/quantum_rigidity
core="gtg_wilson_interaction gtg_signed_response gtg_projected_scale gtg_stress_packing
      gtg_temporal_plaquettes gtg_curl_competition"
case ${1-all} in
    core) modules="$core" ;;
    heat) modules=gtg_heat_kernel ;;
    budget) modules=gtg_crossing_budget ;;
    action) modules="gtg_mixed_action gtg_marked_slab gtg_weighted_price" ;;
    all) modules="$core gtg_heat_kernel gtg_crossing_budget gtg_mixed_action gtg_marked_slab gtg_weighted_price" ;;
    *) echo "Use sh checks/gtg_direct.sh [core|heat|budget|action|all]" >&2; exit 2 ;;
esac
if [ "${1-all}" = all ] || [ "${1-all}" = action ]; then
    lake build +ym_mass_gap.quantum_rigidity.gtg_marked_slab \
        +ym_mass_gap.quantum_rigidity.master_loop_polchinski_push \
        +ym_mass_gap.volume_gap.rect_wilson > "$work/build.log" 2>&1 ||
        { tail -60 "$work/build.log"; exit 1; }
fi
for file in $modules; do
    echo "Checking $file"
    "$lean_cmd" --root="ym/lean/$root" -DwarningAsError=true -o "$work/$file.olean" \
        "ym/lean/$root/$file.lean"
    # Later modules import these canonical versions. Avoid loading
    # the same declarations under two module paths in a joint replay.
    case "${1-all}/$file" in
        all/gtg_wilson_interaction|*/gtg_mixed_action|*/gtg_marked_slab) ;;
        *) echo "import $file" >> "$work/DirectChecks.lean" ;;
    esac
    python3 - "ym/lean/$root/$file.lean" >> "$work/roots" <<'PY'
from pathlib import Path
import re
import sys
src = Path(sys.argv[1]).read_text()
ns, = re.findall(r"^namespace ([\w.]+)$", src, re.M)
names = re.findall(r"^(?:@\[.*\] )?(?:theorem|lemma) +([\w'.]+)", src, re.M)
if not names or len(set(names)) != len(names):
    raise SystemExit(f"Review theorem names in {sys.argv[1]}")
for name in names:
    print(f"{ns}.{name}")
PY
done
echo "set_option pp.width 100000" >> "$work/DirectChecks.lean"
set --
while read -r name; do
    echo "#print axioms $name" >> "$work/DirectChecks.lean"
    set -- "$@" "$name"
done < "$work/roots"
"$lean_cmd" --root="$work" -DwarningAsError=true -o "$work/DirectChecks.olean" \
    "$work/DirectChecks.lean" > "$work/log" || { cat "$work/log"; exit 1; }
python3 - "$work/log" "$@" <<'PY'
import re
import sys
allowed = {"propext", "Classical.choice", "Quot.sound"}
roots = set(sys.argv[2:])
report = re.sub(r",\s+", ", ", open(sys.argv[1]).read())
for line in report.splitlines():
    m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line.strip())
    if not m or m[1] not in roots:
        raise SystemExit(f"Unexpected axiom report {line}")
    extra = set(m[2].split(", ")) - allowed if m[2] else set()
    if extra:
        raise SystemExit(f"Unexpected axioms {extra} for {m[1]}")
    roots.remove(m[1])
if roots:
    raise SystemExit(f"Missing axiom reports {sorted(roots)}")
print(f"Checked {len(sys.argv)-2} theorem roots for standard axioms.")
PY
"$("$lean_cmd" --print-prefix)/bin/leanexport" DirectChecks -- "$@" > "$work/export"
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
print(f"Confirmed {len(sys.argv)-2} exported theorem roots.")
PY
lake check --from-export "$work/export" --paranoid
