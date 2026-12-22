import sys
from pathlib import Path

import pyarrow as pa
import pyarrow.parquet as pq

PATH = Path(__file__).with_suffix(".parquet")
TEXT = pa.string()
SCHEMA = pa.schema([("name", TEXT), ("modules", pa.list_(TEXT)), ("folder", TEXT),
                    ("statements", TEXT), ("theorems", pa.list_(TEXT))])


def load():
    return pq.read_table(PATH).to_pylist()


def save(rows):
    for key in ("name", "folder"):
        if len({r[key] for r in rows}) != len(rows):
            raise SystemExit(f"Repeated {key}")
    for r in rows:
        if r["statements"] not in ("here", "root", "none") or not r["modules"]:
            raise SystemExit(f"Invalid row {r['name']}")
        if len(set(r["theorems"])) != len(r["theorems"]):
            raise SystemExit(f"Repeated theorem in {r['name']}")
    rows = sorted(rows, key=lambda r: r["name"])
    pq.write_table(pa.Table.from_pylist(rows, schema=SCHEMA), PATH, compression="zstd")


def find(key, value):
    row = next((r for r in load() if r[key] == value), None)
    if row is None:
        raise SystemExit(f"No target with {key} {value}")
    return row


def show(name):
    r = find("name", name)
    print(" ".join(r["modules"]), r["folder"], r["statements"], sep="\t")


def audit(folder):
    r = find("folder", folder.rstrip("/"))
    if not r["theorems"]:
        raise SystemExit(f"No theorems listed for {folder}")
    print("\n".join([f"import {m}" for m in r["modules"]] + [f"#print axioms {t}" for t in r["theorems"]]))


def put(name, modules, folder, statements, *theorems):
    row = {"name": name, "modules": modules.split(), "folder": folder.rstrip("/"),
           "statements": statements, "theorems": list(theorems)}
    save([r for r in load() if r["name"] != name] + [row])


def forget(names_file):
    gone = set(Path(names_file).read_text().split())
    kept = []
    for r in load():
        theorems = [t for t in r["theorems"] if t not in gone]
        if theorems or not r["theorems"]:
            kept.append(r | {"theorems": theorems})
    save(kept)


def rename(pairs_file):
    new = dict(line.split() for line in Path(pairs_file).read_text().splitlines() if line.strip())
    save([r | {"modules": [new.get(m, m) for m in r["modules"]], "folder": new.get(r["folder"], r["folder"]),
               "theorems": [new.get(t, t) for t in r["theorems"]]} for r in load()])


def drop(*names):
    save([r for r in load() if r["name"] not in names])


cmd, *args = sys.argv[1:]
if cmd == "names":
    print("\n".join(r["name"] for r in load()))
elif cmd == "modules":
    print("\n".join(dict.fromkeys(f"+{m}" for r in load() for m in r["modules"])))
elif cmd in (commands := {"show": show, "audit": audit, "put": put, "forget": forget, "rename": rename, "drop": drop}):
    commands[cmd](*args)
else:
    raise SystemExit(f"Unknown targets subcommand: {cmd}")
