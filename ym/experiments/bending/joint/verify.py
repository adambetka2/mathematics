#!/usr/bin/env -S uv run python
"""Verify the composition of the two independent Lean projects.

Pass the directory containing QuantitativeRFLean and YMSpin.
The external trees stay read-only. Source names such as Local.lean
occur in both projects, so each group gets its own Lean search path.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess as sp
import tempfile

here = Path(__file__).resolve().parent
repo = here.parents[3]
adapters = repo / "ym/lean/joint"
pins = repo / "ym/pins/bending/joint/pins.json"
allowed = {"propext", "Classical.choice", "Quot.sound"}


def audit(log, roots):
    matches = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log)
    if not roots or sorted(roots) != sorted(name for name, _ in matches):
        raise RuntimeError("Missing or unexpected axiom checks")
    for decl, raw in matches:
        bad = {a.strip() for a in raw.split(",") if a.strip()} - allowed
        if bad:
            raise RuntimeError(f"{decl} has extra dependencies {bad}")


def verify(project, data, tmp, outputs, lean, base, replay):
    dest = tmp / project
    dest.mkdir()
    env = dict(os.environ, LEAN_PATH=str(dest)+os.pathsep+base)
    for name, pin in data["modules"].items():
        src = outputs / project / (name+".lean")
        buf = src.read_bytes()
        if hashlib.sha256(buf).hexdigest() != pin:
            raise RuntimeError(f"Pin differs for {src}")
        (dest / src.name).write_bytes(buf)
    for name in data["adapters"]:
        buf = (adapters / (re.sub(r"(?<!^)([A-Z])", r"_\1", name).lower()+".lean")).read_bytes()
        (dest / (name+".lean")).write_bytes(buf)

    def build(name):
        run = sp.run([lean/"lean", "-j2", "-DwarningAsError=true", "-o",
                      name+".olean", name+".lean"], cwd=dest, env=env,
                     text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
        if run.returncode:
            print(run.stdout)
            run.check_returncode()
        return run.stdout

    for name in data["modules"]:
        build(name)
    roots = []
    for name in data["adapters"]:
        logs = build(name)
        code = (dest / (name+".lean")).read_text()
        names = re.findall(r"^#print axioms (\S+)", code, re.M)
        if len(names) != len(re.findall(r"^theorem ", code, re.M)):
            raise RuntimeError(f"Update the audit in {name}")
        audit(logs, names)
        roots += names
    print(f"{project} · {len(data['modules'])} pinned inputs, {len(roots)} joint theorem roots checked",
          flush=True)
    if replay:
        top = "Joint"+project
        (dest / (top+".lean")).write_text("".join(f"import {n}\n" for n in data["adapters"]))
        build(top)
        target = dest/"export"
        with target.open("wb") as stream:
            sp.run([lean/"leanexport", top, "--", *roots], cwd=dest, env=env, stdout=stream, check=True)
        sp.run(["lake", "check", "--from-export", target, "--paranoid"], cwd=repo, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("outputs", type=Path)
    parser.add_argument("--replay", action="store_true", help="replay both joint exports")
    opts = parser.parse_args()
    groups = json.loads(pins.read_text())
    sp.run(["lake", "build", "+ym_mass_gap.bending"], cwd=repo, check=True)
    lean = Path(sp.check_output(["lean", "--print-prefix"], cwd=repo, text=True).strip())/"bin"
    base = sp.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=repo, text=True).strip()
    with tempfile.TemporaryDirectory(prefix="ym-joint-") as work:
        for project, data in groups.items():
            verify(project, data, Path(work), opts.outputs.resolve(), lean, base, opts.replay)


if __name__ == "__main__":
    main()
