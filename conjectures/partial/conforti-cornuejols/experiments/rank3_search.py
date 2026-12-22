import itertools
import numpy as np
from z3 import Solver, Bool, Int, Sum, If, And, Or, Not, sat
from verify import (
    clutter_minimal, tau_star_and_tau, check_ideal_quick, has_packing_property_exact
)

def find_linear_even_degree_triples(n, num_triples_range, max_models=200, triangle_free=True):
    triples = list(itertools.combinations(range(n), 3))
    x = [Bool(f"t_{i}") for i in range(len(triples))]
    s = Solver()

    v_inc = [[] for _ in range(n)]
    p_inc = {(i, j): [] for i in range(n) for j in range(i+1, n)}
    for idx, (a, b, c) in enumerate(triples):
        v_inc[a].append(idx)
        v_inc[b].append(idx)
        v_inc[c].append(idx)
        p_inc[(a, b)].append(idx)
        p_inc[(a, c)].append(idx)
        p_inc[(b, c)].append(idx)

    for pair, idxs in p_inc.items():
        s.add(Sum([If(x[i], 1, 0) for i in idxs]) <= 1)

    t_map = {t: i for i, t in enumerate(triples)}
    if n >= 9:
        s.add(x[t_map[(0, 1, 2)]])
        s.add(x[t_map[(0, 3, 4)]])
        s.add(x[t_map[(0, 5, 6)]])
        s.add(x[t_map[(0, 7, 8)]])

    degs = []
    for v in range(n):
        dv = Int(f"d_{v}")
        s.add(dv == Sum([If(x[i], 1, 0) for i in v_inc[v]]))
        max_d = (n - 1) // 2
        even_vals = [k for k in range(2, max_d + 1, 2)]
        s.add(Or([dv == k for k in even_vals]))
        degs.append(dv)

    total_t = Sum([If(x[i], 1, 0) for i in range(len(triples))])
    s.add(Or([total_t == m for m in num_triples_range]))


    found = []
    seen_canonical = set()
    attempts = 0
    while len(found) < max_models and attempts < max_models * 4:
        attempts += 1
        if s.check() != sat:
            break
        m = s.model()
        chosen = [i for i in range(len(triples)) if m.evaluate(x[i])]
        T = [frozenset(triples[i]) for i in chosen]

        has_tri = False
        tri_witness = None
        if triangle_free:
            for i in range(len(chosen)):
                for j in range(i+1, len(chosen)):
                    ij = T[i] & T[j]
                    if len(ij) != 1: continue
                    for k in range(j+1, len(chosen)):
                        jk = T[j] & T[k]
                        ki = T[k] & T[i]
                        if len(jk) == 1 and len(ki) == 1 and ij != jk and jk != ki and ki != ij:
                            has_tri = True
                            tri_witness = (chosen[i], chosen[j], chosen[k])
                            break
                    if has_tri: break
                if has_tri: break
        if has_tri:
            i1, i2, i3 = tri_witness
            s.add(Not(And(x[i1], x[i2], x[i3])))
            continue

        s.add(Not(And([x[i] for i in chosen])))

        deg_seq = tuple(sorted(sum(1 for t in T if v in t) for v in range(n)))
        w = [sum(1 for t in T if v in t) // 2 for v in range(n)]
        ts, ti, ni, _ = tau_star_and_tau(n, T, w)
        ideal_ok = check_ideal_quick(n, T, trials=25)
        gap = ti - ni
        found.append((T, w, deg_seq, ts, ti, ni, ideal_ok))
        if ideal_ok and gap > 0:
            print(f"  !!! IDEAL NON-MFMC LINEAR EVEN-DEGREE HYPERGRAPH n={n}, |T|={len(T)} !!!")
            print(f"      deg={deg_seq}, w={w}, tau*={ts:.3f}, tau={ti}, nu={ni}")
            pack_ok, wit = has_packing_property_exact(n, T)
            print(f"      EXACT PACKING PROPERTY = {pack_ok}!!!")
            if pack_ok:
                print(f"      *** COUNTEREXAMPLE TO CONFORTI-CORNUEJOLS FOUND ***")
                print(f"      T = {[sorted(list(e)) for e in T]}")
                return found
    return found

def run_rank3_experiment():
    print("=== ATTACK A: RANK-3 LINEAR EVEN-DEGREE TRIPLE FAMILIES (n = 9..13) ===")
    for n in [9, 10, 11, 12, 13]:
        min_m = (2*n + 2 + 2) // 3
        if min_m % 2 == 1: min_m += 1
        max_m = min(n * (n - 1) // 6, min_m + 8)
        m_range = list(range(min_m, max_m + 1, 2))
        for tf in [True, False]:
            res = find_linear_even_degree_triples(n, m_range, max_models=60, triangle_free=tf)
            n_ideal = sum(1 for r in res if r[6])
            n_gap = sum(1 for r in res if r[4] > r[5])
            n_both = sum(1 for r in res if r[6] and r[4] > r[5])
            print(f"n={n:2d}, m in {m_range}, tri_free={str(tf):5s}: found={len(res):2d}, gap(tau>nu)={n_gap:2d}, ideal={n_ideal:2d}, BOTH={n_both}")
            if n_ideal > 0:
                for r in res:
                    if r[6]:
                        print(f"   IDEAL example: |T|={len(r[0])}, deg={r[2]}, tau*={r[3]:.2f}, tau={r[4]}, nu={r[5]}")

if __name__ == "__main__":
    run_rank3_experiment()
