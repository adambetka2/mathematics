"""Track reviewed mathematical claims alongside the full paper inventory.

uv run python checks/paper_claims.py           # check references and summarize
uv run python checks/paper_claims.py --queue   # every section, including unflagged ones
"""
import argparse, csv, re, sys
from collections import Counter, defaultdict
from paper_inventory import ROOT, rows

FIELDS = "source section status claim target theorem scope".split()
STATES = {"proved", "conditional", "refuted", "open", "pending"}
SHIFT = {k: ("window", "eighth") if k == "window" else (k,)
         for k in "shell window bits register innovation packing response transverse block single odd".split()}


def load_claims(inventory):
    targets = {f"CHECK_SHIFT={m}": [ROOT / f"ym/lean/wightman/shift_{n}.lean" for n in ns]
               for m, ns in SHIFT.items()}
    for line in (ROOT / "checks/targets.tsv").read_text().splitlines():
        if line and not line.startswith("#"):
            key, _, directory, _ = line.split("\t")
            if key in targets:
                raise ValueError(f"duplicate target {key}")
            targets[key] = [ROOT / directory / "audit.lean"]
    sections = Counter((p, t) for p, _, _, t, _, _ in inventory)
    seen = set()
    with (ROOT / "checks/paper_claims.tsv").open(newline="") as stream:
        table = csv.reader(stream, delimiter="\t")
        if next(table) != FIELDS:
            raise ValueError("incorrect claim header")
        for line, row in enumerate(table, 2):
            def req(ok, msg):
                if not ok:
                    raise ValueError(f"paper_claims.tsv line {line}: {msg}")
            req(len(row) == len(FIELDS) and all(x.strip() for x in row), "incomplete row")
            src, sec, status, claim, target, thm, scope = row
            req(sections[src, sec] == 1, "missing or ambiguous section")
            req(status in STATES, "unknown status")
            req((src, sec, claim) not in seen, "duplicate claim")
            seen.add((src, sec, claim))
            if status in {"open", "pending"}:
                req(target == thm == "-", "unproved claim has a proof reference")
            else:
                req(target in targets, "unknown verification target")
                roots = {r for p in targets[target] for r in re.findall(r"^#print axioms\s+(\S+)", p.read_text(), re.M)}
                req(thm in roots, f"{thm} missing from audit for {target}")
                req(scope != "-", "state the scope of the proof")
            yield row


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--queue", action="store_true")
    args = p.parse_args()
    inv = list(rows())
    claims = list(load_claims(inv))
    counts = defaultdict(Counter)
    for src, sec, status, *_ in claims:
        counts[src, sec][status] += 1
    if args.queue:
        out = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
        out.writerow(["source", "line", "section", "lead", *sorted(STATES)])
        for path, start, _, title, flag, _ in inv:
            out.writerow([path, start, title, flag, *(counts[path, title][s] for s in sorted(STATES))])
        return
    tally = Counter(r[2] for r in claims)
    flagged = [r for r in inv if r[4]]
    remaining = [r for r in inv if (r[0], r[3]) not in counts]
    print(f"{len({r[0] for r in inv})} source files, {len(inv)} sections")
    print(f"{len(flagged)} keyword leads in {len({r[0] for r in flagged})} files")
    print(f"{len(claims)} reviewed claims in {len(counts)} sections of {len({r[0] for r in claims})} files")
    for s in sorted(STATES):
        print(s, tally[s])
    print("Sections with no recorded claim", len(remaining))
    print("Of those, flagged for review", sum(bool(r[4]) for r in remaining))
    print("A recorded claim does not imply complete section coverage.")


if __name__ == "__main__":
    main()
