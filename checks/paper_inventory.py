"""List live paper sections and proof leads.

uv run python checks/paper_inventory.py > .scratch/paper-sections.tsv
uv run python checks/paper_inventory.py --summary
"""
import csv, re, subprocess, sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
HEADING = re.compile(r"^ {0,3}#{1,6}\s+(.+)")
FENCE = re.compile(r"^ {0,3}(`{3,}|~{3,})")
FLAG = re.compile(
    r"on paper|paper (?:result|proof|argument|derivation|calculation)|"
    r"not (?:yet )?(?:in Lean|formal[izs]+ed|machine.checked)|"
    r"remains? (?:to be )?(?:formal|analytic)|outside Lean", re.I,
)
LINK = re.compile(r"\]\(([^)\s]*\.lean)(?:#[^)]*)?\)")


def sections(lines):
    first, title, fence = 1, "(front matter)", ""
    for i, line in enumerate(lines, 1):
        m = FENCE.match(line)
        if fence:
            if m and m[1].startswith(fence) and not line[m.end():].strip():
                fence = ""
            continue
        if m:
            fence = m[1]
            continue
        if h := HEADING.match(line):
            if i > first:
                yield first, i - 1, title
            first, title = i, h[1]
    if first <= len(lines):
        yield first, len(lines), title


def rows():
    raw = subprocess.check_output(
        ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"], cwd=ROOT
    )
    for name in sorted(set(raw.decode().split("\0"))):
        path = ROOT / name
        if path.suffix.lower() not in {".md", ".tex", ".typ", ".org", ".rst"} or not path.is_file():
            continue
        lines = path.read_text().splitlines()
        for start, end, title in sections(lines):
            text = "\n".join(lines[start - 1 : end])
            leads = sorted(set(LINK.findall(text)))
            yield name, start, end, title, "paper" if FLAG.search(text) else "", " ".join(leads)


if __name__ == "__main__":
    out = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    if sys.argv[1:] == ["--summary"]:
        docs, count, marked = set(), Counter(), Counter()
        for name, _, _, _, flag, _ in rows():
            area = name.split("/")[0]
            docs.add(name); count[area] += 1; marked[area] += bool(flag)
        sizes = Counter(n.split("/")[0] for n in docs)
        out.writerow(["area", "sources", "sections", "keyword leads"])
        for area in sorted(count):
            out.writerow([area, sizes[area], count[area], marked[area]])
        out.writerow(["total", len(docs), sum(count.values()), sum(marked.values())])
    elif len(sys.argv) == 1:
        out.writerow(["path", "start", "end", "section", "lead", "Lean links in section"])
        out.writerows(rows())
    else:
        raise SystemExit(__doc__)
