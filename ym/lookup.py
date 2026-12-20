"""Find a Lean declaration, its references, or a research note in the working tree.

uv run python ym/lookup.py <query> [--uses | --notes]
"""
import argparse, re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DECL = re.compile(
    r"^(?:@\[.*?\]\s+)?(?:(?:noncomputable|private|protected|public|unsafe) +)*"
    r"(?:theorem|lemma|def|structure|class|inductive|abbrev|instance) +([\w'.₀-₉]+)"
)
COMMENT = re.compile(r"/-.*?-/|--[^\n]*", re.S)


def hits(query, mode):
    suffix, q = ("*.md" if mode == "notes" else "*.lean"), query.casefold()
    token = re.compile(rf"(?<!\w){re.escape(query)}(?!\w)")
    for folder in ("docs", "ym", "quantum", "conjectures"):
        for path in sorted((ROOT / folder).rglob(suffix)):
            if "history" in path.parts or path.name.endswith("audit.lean"):
                continue
            src = path.read_text()
            if q not in src.casefold():
                continue
            if mode != "notes":
                src = COMMENT.sub(lambda m: "\n" * m[0].count("\n"), src)
            lines = src.splitlines()
            for i, line in enumerate(lines):
                loc = f"{path.relative_to(ROOT)}:{i + 1}"
                if mode == "notes":
                    if q in line.casefold():
                        yield loc, lines[0].lstrip("# "), ""
                        break
                elif mode == "uses":
                    decl = DECL.match(line)
                    if token.search(line) and not (decl and decl[1] == query):
                        yield loc, line.strip(), ""
                elif (decl := DECL.match(line)) and q in decl[1].casefold():
                    end = i + 1
                    while end < len(lines) and lines[end].startswith(" "):
                        end += 1
                    yield loc, decl[1], "\n".join(lines[i:end]).split(":= by", 1)[0].rstrip()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("query", help="declaration name or substring")
    g = p.add_mutually_exclusive_group()
    g.add_argument("--uses", action="store_const", const="uses", dest="mode")
    g.add_argument("--notes", action="store_const", const="notes", dest="mode")
    args = p.parse_args()
    matches = list(hits(args.query, args.mode))
    if not matches:
        p.exit(1, "No matches. Use the local declaration name without its namespace.\n")
    for loc, name, snippet in matches:
        print(f"{loc}\n{snippet}" if snippet and (len(matches) == 1 or name == args.query) else f"{loc}  {name}")


if __name__ == "__main__":
    main()
