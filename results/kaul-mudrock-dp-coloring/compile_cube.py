import ast, math, sys
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent.parent / "docs/results/dp"))
import cube

edges = cube.graph()
idof = {(a, b): i for i, (a, b, _) in enumerate(edges)}
assert len(idof) == 64
comp, tree = list(range(20)), set()
for i, (a, b, t) in enumerate(edges):
    if not t and comp[a] != comp[b]:
        tree.add(i)
        comp = [comp[a] if v == comp[b] else v for v in comp]
assert len(tree) == 19 and len(set(comp)) == 1

index = lambda a, b: idof[min(a, b), max(a, b)]
label = lambda a, b: 0 if (i := index(a, b)) in tree else (i + 1) * (1 if a < b else -1)
loop = lambda c: list(zip(c, c[1:] + c[:1]))
word = lambda c: [label(a, b) for a, b in reversed(loop(c)) if label(a, b)]
parity = lambda c: sum(edges[index(a, b)][2] for a, b in loop(c)) % 2
support = lambda c: frozenset(index(a, b) for a, b in loop(c))

cycles = lambda k: [
    (vs[0],) + rest
    for vs in combinations(range(20), k)
    for rest in permutations(vs[1:])
    if rest[0] < rest[-1] and all((min(a, b), max(a, b)) in idof for a, b in loop((vs[0],) + rest))
]

tri, square = cycles(3), cycles(4)
diamonds = [
    ((x,) + tuple(v for v in a if v != x), (x,) + tuple(v for v in b if v != x))
    for a, b in combinations(tri, 2)
    if len(shared := set(a) & set(b)) == 2 and (x := min(shared)) >= 0
]
assert len(tri) == 48 and not any(map(parity, tri)) and len(diamonds) == 96
assert Counter(map(parity, square)) == {0: 108, 1: 84}

ts = {tuple(64 if index(u, v) in tree else index(u, v) for u, v in ((a, b), (b, c), (a, c))) for a, b, c in tri}
s = (ROOT / "lean/DPColoring/Parity.lean").read_text()
assert len(ts) == 48 and set(ast.literal_eval(s.split("def triangles : List Tri :=")[1].split("def active")[0].strip())) == ts
assert ast.literal_eval(s.split("def active : List (Fin 65) :=")[1].splitlines()[0].strip()) == sorted(set(range(65)) - tree)
assert ast.literal_eval(s.split("def twisted : List (Fin 65) :=")[1].splitlines()[0].strip()) == [i for i, (_, _, t) in enumerate(edges) if t]

sets = set()
for basis in combinations(range(64), 3):
    root = list(range(20))
    for i in basis:
        a, b, _ = edges[i]
        if root[a] == root[b]:
            break
        root = [root[a] if v == root[b] else v for v in root]
    else:
        extras = [i for i, (a, b, _) in enumerate(edges) if root[a] == root[b] and i not in basis]
        for k in range(len(extras) + 1):
            sets.update(frozenset(basis + more) for more in combinations(extras, k))
coded = ([support(c) | {i} for c in tri for i in range(64) if i not in support(c)]
         + [support(c) for c in square] + [support(a) | support(b) for a, b in diamonds])
assert len(coded) == len(set(coded)) and set(coded) == {t for t in sets if len(t) > 3}
assert sum(len(t) == 3 for t in sets) == math.comb(64, 3) - 48 == 41616 and math.comb(64, 2) - 48 == 1968

table = lambda name, typ, rows: f"def {name} : List {typ} := [\n  " + ",\n  ".join(rows) + "]\n\n"
neutral = lambda c: f"neutral {word(c)} (by decide)"
odd = [f"essential {word(c)} (by decide)" for c in square if parity(c)]
text = (
    "import DPColoring.Cube\nnamespace DP.Cube\nnoncomputable section\n"
    "set_option maxHeartbeats 6000000\nset_option maxRecDepth 8192\n\n"
    + table("edges", "Edge", [str((a, b, label(a, b))) for a, b, _ in edges])
    + table("trianglePlusEdge", "Term", list(map(neutral, tri)))
    + table("untwistedSquares", "Term", [neutral(c) for c in square if not parity(c)])
    + table("diamonds", "Term", [f"diamond {word(a)} {word(b)} (by decide) (by decide)" for a, b in diamonds])
    + table("remainingSquares", "OddBlock", odd[1:])
    + f"def cube : Expansion :=\n  assemble edges trianglePlusEdge untwistedSquares diamonds\n"
    + f"    ({odd[0]}) remainingSquares\n\n"
    + "theorem cube_not_eventually_polynomial : ¬ EventuallyPolynomial cube :=\n"
    + "  not_eventually_polynomial cube\n\nend\nend DP.Cube\n"
)
path = ROOT / "lean/DPColoring/Expansion.lean"
if "--write" in sys.argv:
    path.write_text(text)
else:
    assert text == path.read_text()
print("Rank-three edge sets by size:", sorted(Counter(map(len, sets)).items()))


def red(*parts):
    out = []
    for part in parts:
        for i in part:
            if i == 0:
                continue
            if out and i == -out[-1]:
                out.pop()
            else:
                out.append(i)
    return tuple(out)


inverse = lambda w: tuple(-i for i in reversed(w))


def verify(indices, rank, cycles_at_root):
    f = [(v, ()) for v in range(20)]
    def bridge(i):
        u, v, _ = edges[i]
        a, x = f[u]; b, y = f[v]
        return a, b, red(inverse(y), [label(u, v)], x)
    for i in sorted(indices):
        a, b, w = bridge(i)
        if a != b:
            f = [(a, red(x, w)) if v == b else (v, x) for v, x in f]
    tests = {i: set() for i, (r, _) in enumerate(f) if i == r}
    for i in sorted(indices):
        a, b, w = bridge(i)
        assert a == b
        if w:
            tests[a].add(w)
    assert len(tests) == 20 - rank
    if cycles_at_root:
        u = cycles_at_root[0][0]; a, x = f[u]
        assert all(c[0] == u for c in cycles_at_root)
        based = {red(inverse(x), word(c), x) for c in cycles_at_root}
        got = tests.pop(a)
        def span(ws):
            gens, known = ws | {inverse(w) for w in ws}, {()}
            for _ in range(3):
                known |= {red(v, w) for v in known for w in gens}
            return known
        assert got <= span(based) and based <= span(got)
    assert not any(tests.values())


for k in range(3):
    for ids in combinations(range(64), k):
        verify(ids, k, [])
for c in tri:
    verify(support(c), 2, [c])
    for i in range(64):
        if i not in support(c):
            verify(support(c) | {i}, 3, [c])
for c in square:
    verify(support(c), 3, [c])
for a, b in diamonds:
    verify(support(a) | support(b), 3, [a, b])
for ids in sets:
    if len(ids) == 3:
        verify(ids, 3, [])
print("Compared joint root tests for", len(sets) + len(tri) + 1 + 64 + 2016, "edge subsets of rank at most three.")
