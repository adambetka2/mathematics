import hashlib, re, subprocess
from pathlib import Path
import pyarrow as pa, pyarrow.parquet as pq

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(__file__).with_suffix(".parquet")
TEXT = {".lean", ".md", ".py", ".sh", ".c", ".cpp", ".h", ".mm", ".metal", ".txt", ".tsv", ".json", ".toml"}
DECL = re.compile(r"^(?:@\[.*?\]\s*)?(?:(?:public|private|protected|noncomputable|partial|unsafe) +)*"
                  r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance) +([^\s({:]+)", re.M)
IMPORT = re.compile(r"^(?:(?:public|private|meta) +)*import +([\w.]+)", re.M)


def rows():
    listed = subprocess.run(["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"],
                            cwd=ROOT, capture_output=True, check=True).stdout.decode().split("\0")
    for name in sorted(set(filter(None, listed))):
        path = ROOT / name
        if not path.is_file() or path == OUT:
            continue
        data = path.read_bytes()
        text = data.decode(errors="replace") if path.suffix in TEXT else ""
        lean = path.suffix == ".lean"
        yield {"path": name, "kind": path.suffix.lstrip("."), "bytes": len(data),
               "lines": len(text.splitlines()), "sha256": hashlib.sha256(data).hexdigest(),
               "declarations": DECL.findall(text) if lean else [], "imports": IMPORT.findall(text) if lean else []}


table = pa.Table.from_pylist(list(rows()))
pq.write_table(table, OUT, compression="zstd")
print(table.num_rows, OUT.relative_to(ROOT))
