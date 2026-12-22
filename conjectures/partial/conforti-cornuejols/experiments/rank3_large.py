import itertools
import numpy as np
from z3 import Solver, Bool, Int, Sum, If, And, Or, Not, sat
from verify import (
    clutter_minimal, tau_star_and_tau, check_ideal_quick, has_packing_property_exact
)

def test_triangle_free_rank3_n15_to_18():
    print("=== TESTING EXPLICIT TRIANGLE-FREE EVEN-DEGREE LINEAR HYPERGRAPHS (n=15..19) ===")
    u1, u2, u3, u4 = 9, 10, 11, 12
    v1, v2, v3, v4 = 13, 14, 15, 16
    H17 = [
        (0, 1, 2), (0, 3, 4), (0, 5, 6), (0, 7, 8),
        (1, u1, u2), (2, v1, v2),
        (3, u2, u3), (4, v3, v4),
        (5, u3, u4), (6, v2, v3),
        (7, u4, u1), (8, v4, v1),
    ]
    H17_fs = [frozenset(t) for t in H17]
    w17 = [2] + [1]*16
    ts, ti, ni, x_lp = tau_star_and_tau(17, H17_fs, w17)
    ideal_ok = check_ideal_quick(17, H17_fs, trials=60)
    print(f"H17 (C4 U C4 twisted): n=17, |T|=12, tau*_w={ts:.4f}, tau_w={ti}, nu_w={ni}, ideal={ideal_ok}")
    if not ideal_ok:
        print(f"  x_lp at w17 = {np.round(x_lp, 4)}")
        ts1, ti1, ni1, x1 = tau_star_and_tau(17, H17_fs, [1]*17)
        print(f"  at w=1: tau*={ts1:.4f}, tau={ti1}, nu={ni1}")

    graphs_M = {
        "C4_U_C4 (n=17)": (8, [(0,1),(1,2),(2,3),(3,0),(4,5),(5,6),(6,7),(7,4)]),
        "C8 (n=17)": (8, [(i, (i+1)%8) for i in range(8)]),
        "C4+C4_share1 (n=16)": (7, [(0,1),(1,2),(2,3),(3,0),(0,4),(4,5),(5,6),(6,0)]),
        "K24 (n=15)": (6, [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5)]),
        "C5+C3_no": (0, []),
    }
    for name, (m, edges) in graphs_M.items():
        if m == 0: continue
        n = 9 + m
        def get_pairings(rem):
            if not rem:
                yield []
                return
            first = rem[0]
            for idx in range(1, len(rem)):
                second = rem[idx]
                if not (set(edges[first]) & set(edges[second])):
                    rest = rem[1:idx] + rem[idx+1:]
                    for p in get_pairings(rest):
                        yield [(edges[first], edges[second])] + p
        pairings = list(get_pairings(list(range(8))))
        n_gap = 0
        n_ideal = 0
        n_both = 0
        for pairing in pairings:
            T = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (0, 7, 8)]
            for k, (e1, e2) in enumerate(pairing):
                T.append((2*k+1, 9+e1[0], 9+e1[1]))
                T.append((2*k+2, 9+e2[0], 9+e2[1]))
            T_fs = [frozenset(t) for t in T]
            w = [sum(1 for t in T_fs if v in t) // 2 for v in range(n)]
            ts, ti, ni, _ = tau_star_and_tau(n, T_fs, w)
            if ti > ni:
                n_gap += 1
                id_ok = check_ideal_quick(n, T_fs, trials=40)
                if id_ok:
                    n_ideal += 1
                    n_both += 1
                    print(f"  *** FOUND IDEAL + NON-MFMC in {name}!! tau*={ts:.3f}, tau={ti}, nu={ni} ***")
                    print(f"      T = {T}")
                    ts1, ti1, ni1, _ = tau_star_and_tau(n, T_fs, [1]*n)
                    print(f"      at w=1: tau*={ts1:.3f}, tau={ti1}, nu={ni1}")
                    if ni1 == ti1:
                        print("      PACKS AT w=1!! Checking random minors...")
                        rng = np.random.default_rng(0)
                        failed = False
                        for _ in range(500):
                            D = [v for v in range(n) if rng.random() < 0.25]
                            K = [v for v in range(n) if v not in D and rng.random() < 0.25]
                            rem = [e - frozenset(K) for e in T_fs if not (e & frozenset(D))]
                            rem = clutter_minimal(rem)
                            if not rem or any(len(e) == 0 for e in rem): continue
                            vs = sorted(set().union(*rem))
                            mp = {v: i for i, v in enumerate(vs)}
                            rm = [frozenset(mp[v] for v in e) for e in rem]
                            _, mt, mn, _ = tau_star_and_tau(len(vs), rm, [1]*len(vs))
                            if mn < mt:
                                failed = True
                                break
                        print(f"      500 random minors failed? {failed}")
        print(f"  [{name}]: {len(pairings)} triangle-free pairings -> gap(tau_w>nu_w)={n_gap}, IDEAL+gap={n_both}")

def test_signed_graphs_and_q6_extensions():
    print("\n=== TESTING NON-BINARY IDEAL CLUTTERS AT n=11, 12 (Q_6-FREE RANK-3 & GENERAL) ===")
    u1, u2, u3, u4 = 9, 10, 11, 12
    v1, v2, v3, v4 = 13, 14, 15, 16
    H17 = [frozenset(t) for t in [
        (0, 1, 2), (0, 3, 4), (0, 5, 6), (0, 7, 8),
        (1, u1, u2), (2, v1, v2),
        (3, u2, u3), (4, v3, v4),
        (5, u3, u4), (6, v2, v3),
        (7, u4, u1), (8, v4, v1),
    ]]
    cur = H17
    verts = list(range(17))
    for v in verts:
        c_del = [e for e in cur if v not in e]
        if c_del and not check_ideal_quick(17, c_del, trials=30):
            cur = c_del
            continue
        c_con = clutter_minimal([e - {v} for e in cur])
        if c_con and not any(len(e)==0 for e in c_con) and not check_ideal_quick(17, c_con, trials=30):
            cur = c_con
            continue
    print(f"Minimal non-ideal minor of H17 ({len(cur)} edges): {[sorted(list(e)) for e in cur]}")

if __name__ == "__main__":
    test_triangle_free_rank3_n15_to_18()
    test_signed_graphs_and_q6_extensions()
