import itertools
import numpy as np
from verify import clutter_minimal, tau_star_and_tau, check_ideal_quick, has_packing_property_exact

def check_no_2plus1_indep(adj):
    for a, b in itertools.combinations(range(4), 2):
        if adj[a][b]:
            continue
        for c in (4, 5):
            if not adj[a][c] and not adj[b][c]:
                return False
    return True

def test_all_6v_half_integral():
    print("=== ENUMERATING ALL 6-EDGE HALF-INTEGRAL tau_w=3, nu_w=2 OBSTRUCTIONS ===")
    pairs_in = list(itertools.combinations(range(4), 2))
    pairs_cr = [(i, j) for i in range(4) for j in (4, 5)]
    all_pairs = pairs_in + pairs_cr

    valid_H = []
    for mask in range(1 << 14):
        edges_H = [all_pairs[k] for k in range(14) if (mask >> k) & 1]
        if len(edges_H) < 6 or len(edges_H) > 10:
            continue
        adj = [[0]*6 for _ in range(6)]
        for a, b in edges_H:
            adj[a][b] = adj[b][a] = 1
        if not check_no_2plus1_indep(adj):
            continue
        n = 2 + len(edges_H)
        C = [set([0]) for _ in range(4)] + [set([1]) for _ in range(2)]
        for k, (a, b) in enumerate(edges_H):
            C[a].add(2 + k)
            C[b].add(2 + k)
        C_fs = [frozenset(e) for e in C]
        if len(clutter_minimal(C_fs)) != 6:
            continue
        valid_H.append((n, C_fs, edges_H))

    print(f"Found {len(valid_H)} valid clutter skeletons (n in 8..12) with no 2+1 indep set.")
    seen = set()
    n_tested = 0
    n_gap = 0
    n_ideal_gap = 0
    for n, C_fs, edges_H in valid_H:
        sig = (n, tuple(sorted(len(e) for e in C_fs)),
               tuple(sorted(sum(1 for a,b in edges_H if a==i or b==i) for i in range(4))),
               tuple(sorted(sum(1 for a,b in edges_H if a==i or b==i) for i in (4,5))))
        if sig in seen:
            continue
        seen.add(sig)
        n_tested += 1
        w = [2] + [1]*(n - 1)
        ts, ti, ni, _ = tau_star_and_tau(n, C_fs, w)
        if ti > ni:
            n_gap += 1
            if check_ideal_quick(n, C_fs, trials=50):
                n_ideal_gap += 1
                pack_ok, wit = has_packing_property_exact(n, C_fs)
                print(f"  IDEAL+GAP n={n}: tau*={ts:.2f}, tau={ti}, nu={ni}, packing={pack_ok}")
                if pack_ok:
                    print("  *** COUNTEREXAMPLE TO CONFORTI-CORNUEJOLS FOUND!! ***")
                    print("  C =", [sorted(list(e)) for e in C_fs])
                    return
    print(f"Tested {n_tested} distinct signatures: gap={n_gap}, ideal+gap={n_ideal_gap}\n")

if __name__ == "__main__":
    test_all_6v_half_integral()
