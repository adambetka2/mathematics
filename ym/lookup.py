"""Find a declaration, its references or a research note in the live working tree."""
import argparse
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
DECL = re.compile(
    r"^(?:@\[.*?\]\s+)?(?:(?:noncomputable|private|protected|public|unsafe) +)*"
    r"(?:theorem|lemma|def|structure|class|inductive|abbrev|instance) +([\w'.₀-₉]+)"
)
COMMENT = re.compile(r"/-.*?-/|--[^\n]*", re.S)


def hits(query, mode):
    suffix = "*.md" if mode == "notes" else "*.lean"
    token = re.compile(r"(?<!\w)" + re.escape(query) + r"(?!\w)")
    for folder in ("docs", "ym", "quantum", "conjectures"):
        for path in sorted((ROOT / folder).rglob(suffix)):
            if "history" in path.parts or path.name.endswith("audit.lean"):
                continue
            src = path.read_text()
            if query.casefold() not in src.casefold():
                continue
            if mode != "notes":
                src = COMMENT.sub(lambda m: "\n" * m[0].count("\n"), src)
            lines = src.splitlines()
            for i, line in enumerate(lines):
                loc = f"{path.relative_to(ROOT)}:{i+1}"
                if mode == "notes":
                    if query.casefold() in line.casefold():
                        yield loc, lines[0].lstrip("# "), ""
                        break
                    continue
                decl = DECL.match(line)
                if mode == "uses":
                    if token.search(line) and not (decl and decl[1] == query):
                        yield loc, line.strip(), ""
                elif decl and query.casefold() in decl[1].casefold():
                    end = i + 1
                    while end < len(lines) and lines[end].startswith(" "):
                        end += 1
                    snippet = "\n".join(lines[i:end]).split(":= by", 1)[0].rstrip()
                    yield loc, decl[1], snippet


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("query", help="declaration name or substring, for example glued_half")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--uses", action="store_const", const="uses", dest="mode",
                       help="textual Lean references, excluding comments and audits")
    group.add_argument("--notes", action="store_const", const="notes", dest="mode",
                       help="first text match in each research note")
    args = parser.parse_args()
    matches = list(hits(args.query, args.mode))
    if not matches:
        parser.exit(1, "No matches. Use the local declaration name without its namespace.\n")
    for loc, name, snippet in matches:
        if snippet and (len(matches) == 1 or name == args.query):
            print(f"{loc}\n{snippet}")
        else:
            print(f"{loc}  {name}")


if __name__ == "__main__":
    main()
