from argparse import ArgumentParser
from itertools import combinations_with_replacement
from pathlib import Path
from textwrap import fill

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix


NODES = range(7)
CYCLIC = (126, 116, 120, 114, 0, 0, 0)
BLOCK = (124, 124, 120, 0, 0, 0, 0)
PATTERNS = [
    [
        tuple(m for m in range(128) if m.bit_count() == k and not (m >> i & 1))
        for k in NODES
    ]
    for i in NODES
]
INCREMENTS = [sum((m >> j & 1) << (3 * j) for j in NODES) for m in range(128)]
ELEMENTS = [tuple(j for j in NODES if m >> j & 1) for m in range(128)]


def diagrams(degrees, prior=(), counts=0):
    i = len(prior)
    if i == 7:
        if all((counts >> (3 * j) & 7) != 1 for j in NODES):
            yield prior
        return
    avoid = sum((v >> i & 1) << j for j, v in enumerate(prior))
    ties = sum(
        1 << j
        for j in range(i + 1, 6)
        if degrees[j] == degrees[j + 1] and all((v >> j & 3) in (0, 3) for v in prior)
    )
    for m in PATTERNS[i][degrees[i]]:
        if not (m & avoid or ties & ~m & (m >> 1)):
            yield from diagrams(degrees, prior + (m,), counts + INCREMENTS[m])


def code(a, b, t):
    return 112 * a + 16 * b + t


def constraints(rows):
    for b in NODES:
        for a in ELEMENTS[rows[b]]:
            for k in ELEMENTS[rows[b]]:
                if k == a:
                    continue
                for d in NODES:
                    m = rows[d]
                    if d == b or not (m >> a & 1):
                        continue
                    cost = 3 if k == d else max(0, 3 + (m >> b & 1) + (m >> k & 1) - m.bit_count())
                    gap = rows[b].bit_count() - m.bit_count()
                    cost *= 4 + (gap > 0) - (gap < 0)
                    yield (
                        cost,
                        code(a, b, 0),
                        code(a, b, 2 + k),
                        code(a, b, 9 + d),
                        code(a, b, 1),
                        code(k, b, 2 + a),
                        code(a, d, 9 + b),
                    )


def certificate(rows):
    if rows in (CYCLIC, BLOCK):
        return []
    order = sum(m.bit_count() for m in rows)
    quota = 5 if order == 17 else (4 * order - 48) // 3
    costs = list(constraints(rows))
    lower = {}
    for cost, arc, *_ in costs:
        lower[arc] = min(lower.get(arc, cost), cost)
    direct = [k for k, n in sorted(lower.items(), key=lambda p: -p[1]) for _ in range(n)]
    if len(direct) >= quota:
        return direct[:quota]
    variables = sorted({t for v in costs for t in v[1:]})
    columns = {t: j for j, t in enumerate(variables)}
    entries = [
        (r, columns[t], 1 if j < 3 else -1)
        for r, v in enumerate(costs)
        for j, t in enumerate(v[1:])
    ]
    entries.extend(
        (len(costs), j, -1 if t % 16 == 0 else 1)
        for t, j in columns.items()
        if t % 16 < 2
    )
    r, c, weight = zip(*entries)
    mat = coo_matrix((weight, (r, c)), shape=(len(costs) + 1, len(variables))).tocsc()
    bound = [v[0] for v in costs] + [-quota]
    fit = milp(
        np.ones(len(variables)),
        integrality=1,
        bounds=Bounds(0, 16),
        constraints=LinearConstraint(mat, -np.inf, bound),
    )
    if not fit.success:
        raise ValueError((rows, fit.message))
    weights = np.rint(fit.x).astype(int)
    if not np.all(mat @ weights <= bound):
        raise ValueError(rows)
    return np.repeat(variables, weights).tolist()


def produce():
    sequences = sorted(
        d[::-1]
        for d in combinations_with_replacement((0, 2, 3, 4, 5, 6), 7)
        if 13 <= sum(d) <= 21 and (2 not in d or sum(d) == 21)
    )
    return [(list(d), [certificate(r) for r in diagrams(d)]) for d in sequences]


def array(items):
    return fill(str(items).replace(", ", ",").replace("],[", "], ["),
                width=98, initial_indent="    ", subsequent_indent="     ",
                break_long_words=False)


def lean(data):
    yield """module

public import Conway99.DiagramCosts

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false

namespace Conway99.Axis

private def HasCosts (ds : List ℕ) := ∃ cs, checked ds cs = true

private def Ready (L : List (List ℕ)) := ∀ ds ∈ L, HasCosts ds

private lemma includeCosts {ds : List ℕ} {L : List (List ℕ)}
    (p : HasCosts ds) (q : Ready L) : Ready (ds :: L) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | m
  · exact p
  · exact q _ m
"""
    for d, c in data:
        name = "".join(map(str, d))
        yield f"private theorem degree{name} : HasCosts {d} := by"
        yield "  refine ⟨"
        yield array(c)
        yield "    , ?_⟩"
        yield "  decide +kernel\n"
    yield "private theorem packed : Ready casesByDegree := by"
    yield "  have eq : casesByDegree ="
    yield array([d for d, _ in data])
    yield "    := by decide +kernel"
    yield "  rw [eq]"
    for d, _ in data:
        yield "  refine includeCosts degree" + "".join(map(str, d)) + " ?_"
    yield """  simp [Ready]

theorem certificates {ds : List ℕ} (h : ds ∈ casesByDegree) :
    ∃ cs, checked ds cs = true := packed ds h

end Conway99.Axis"""


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = produce()
    print(len(data), "sequences,", sum(len(z) for _, z in data), "labelled diagrams")
    if args.write:
        path = Path(__file__).resolve().parents[1] / "lean" / "Conway99" / "DegreeCertificates.lean"
        path.write_text("\n".join(lean(data)) + "\n")
