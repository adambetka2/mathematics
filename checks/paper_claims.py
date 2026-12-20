"""Track individual mathematical claims alongside the full paper inventory.

python3 checks/paper_claims.py             # check references and report reviewed claims
python3 checks/paper_claims.py --queue     # every section, including unflagged ones

A row records one reviewed proposition, not a whole section. A theorem
reference is checked against the selected target's audit roots. This does
not run Lean or certify that the theorem matches the prose. Replay the named
target with ./verify.sh. For CHECK_SHIFT=... targets, run that assignment
before sh checks/openai_continuum.sh. Keep premises in 'scope' even when the proof checks.
Use 'refuted' only for an explicitly negated implication or counterexample.
"""
import argparse
from collections import Counter, defaultdict
import csv
import re
import sys
from paper_inventory import ROOT, rows

FIELDS = "source section status claim target theorem scope".split()
STATES = {"proved", "conditional", "refuted", "open", "pending"}


def load_claims(inventory):
    shift = {'shell': ('shell',), 'window': ('window', 'eighth'), 'bits': ('bits',), 'register': ('register',),
             'innovation': ('innovation',), 'packing': ('packing',), 'response': ('response',),
             'transverse': ('transverse',), 'block': ('block',), 'single': ('single',), 'odd': ('odd',)}
    targets = {f'CHECK_SHIFT={mode}': [ROOT / f'ym/lean/wightman/shift_{name}.lean'
                                      for name in names] for mode, names in shift.items()}
    for line in (ROOT / 'checks/targets.tsv').read_text().splitlines():
        if line and not line.startswith('#'):
            key, _, directory, _ = line.split('\t')
            if key in targets:
                raise ValueError(f'duplicate target {key}')
            targets[key] = [ROOT / directory / 'audit.lean']
    sections = Counter((path, title) for path, _, _, title, _, _ in inventory)
    seen = set()
    with (ROOT / 'checks/paper_claims.tsv').open(newline='') as stream:
        table = csv.reader(stream, delimiter='\t')
        if next(table) != FIELDS:
            raise ValueError('incorrect claim header')
        for line, row in enumerate(table, 2):
            def require(ok, message):
                if not ok:
                    raise ValueError(f'paper_claims.tsv line {line}: {message}')
            require(len(row) == len(FIELDS) and all(x.strip() for x in row), 'incomplete row')
            source, section, status, claim, target, theorem, scope = row
            require(sections[source, section] == 1, 'missing or ambiguous section')
            require(status in STATES, 'unknown status')
            key = source, section, claim
            require(key not in seen, 'duplicate claim')
            seen.add(key)
            if status in {'open', 'pending'}:
                require(target == theorem == '-', 'unproved claim has a proof reference')
            else:
                require(target in targets, 'unknown verification target')
                roots = {root for path in targets[target] for root in
                         re.findall(r'^#print axioms\s+(\S+)', path.read_text(), re.M)}
                require(theorem in roots, f'{theorem} missing from audit for {target}')
                require(scope != '-', 'state the scope of the proof')
            yield row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--queue', action='store_true')
    args = parser.parse_args()
    inventory = list(rows())
    claims = list(load_claims(inventory))
    counts = defaultdict(Counter)
    for source, section, status, *_ in claims:
        counts[source, section][status] += 1
    out = csv.writer(sys.stdout, delimiter='\t', lineterminator='\n')
    if args.queue:
        out.writerow(['source', 'line', 'section', 'lead', *sorted(STATES)])
        for path, start, _, title, flag, _ in inventory:
            out.writerow([path, start, title, flag, *(counts[path, title][s] for s in sorted(STATES))])
    else:
        tally = Counter(row[2] for row in claims)
        docs = {r[0] for r in inventory}
        flagged = [r for r in inventory if r[4]]
        print(f'{len(docs)} source files, {len(inventory)} sections')
        print(f'{len(flagged)} keyword leads in {len({r[0] for r in flagged})} files')
        print(f'{len(claims)} reviewed claims in {len(counts)} sections of {len({r[0] for r in claims})} files')
        for status in sorted(STATES):
            print(status, tally[status])
        remaining = [r for r in inventory if (r[0], r[3]) not in counts]
        print('Sections with no recorded claim', len(remaining))
        print('Of those, flagged for review', sum(bool(r[4]) for r in remaining))
        print('A recorded claim does not imply complete section coverage.')


if __name__ == '__main__':
    main()
