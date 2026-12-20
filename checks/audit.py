"""Shared Lean axiom, theorem-root, kernel-export, and interface-patch helper."""
import json
from pathlib import Path
import re
import sys

STD = {"propext", "Classical.choice", "Quot.sound"}
AX_RE = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")


def check_axioms(log_path, expected):
    if not expected:
        raise SystemExit("No expected theorem roots")
    obs = AX_RE.findall(re.sub(r",\s+", ", ", Path(log_path).read_text()))
    if sorted(expected) != sorted(n for n, _ in obs):
        raise SystemExit(f"Audit mismatch: expected {len(expected)}, observed {len(obs)}")
    for name, raw in obs:
        bad = {a.strip() for a in raw.split(",") if a.strip()} - STD
        if bad:
            raise SystemExit(f"{name} uses extra axioms {bad}")
    print(f"Checked {len(expected)} theorem roots")


def check_export(export_path, expected):
    missing = set(expected)
    if not missing:
        raise SystemExit("No requested theorem roots")
    names = {0: ""}
    with open(export_path, "rb") as stream:
        for line in stream:
            if line.startswith(b'{"in":'):
                obj = json.loads(line)
                part = obj.get("str")
                if part and part["pre"] in names:
                    pre = names[part["pre"]]
                    names[obj["in"]] = f"{pre}.{part['str']}" if pre else part["str"]
            elif line.startswith(b'{"thm":'):
                missing.discard(names.get(json.loads(line)["thm"]["name"]))
    if missing:
        raise SystemExit(f"Missing exported theorem roots {sorted(missing)}")
    print(f"Confirmed {len(expected)} exported theorem roots.")


def extract_roots(lean_path):
    src = Path(lean_path).read_text()
    (ns,) = re.findall(r"^namespace ([\w.]+)$", src, re.M)
    names = re.findall(r"^(?:@\[.*\] )?(?:theorem|lemma) +([\w'.]+)", src, re.M)
    if not names or len(set(names)) != len(names):
        raise SystemExit(f"Review theorem names in {lean_path}")
    for name in names:
        print(f"{ns}.{name}")


def patch_multilinear(ym_dir):
    for name, count in (("FreeFields", 1), ("OPECoefficientLaws", 1), ("VacuumReconstruction", 3)):
        f = Path(ym_dir) / f"{name}.lean"
        s = f.read_text()
        if s.count("MultilinearMap ℂ ") != count:
            raise SystemExit(f"Unexpected multilinear interface in {name}")
        f.write_text(s.replace("MultilinearMap ℂ ", "MultilinearMap (RingHom.id ℂ) "))


cmd, *args = sys.argv[1:]
if cmd == "axioms":
    check_axioms(args[1], re.findall(r"^#print axioms (\S+)", Path(args[0]).read_text(), re.M))
elif cmd == "list":
    check_axioms(args[0], args[1:])
elif cmd == "export":
    check_export(args[0], args[1:])
elif cmd == "roots":
    extract_roots(args[0])
elif cmd == "patch":
    patch_multilinear(args[0])
else:
    raise SystemExit(f"Unknown audit subcommand: {cmd}")
