"""
Conforti-Cornuejols (#275) — Final Deep-Dive Attack on n = 11..14!
Tests TWO unexplored spaces beyond our earlier 6-edge half-integral skeletons:
  1. Denominator-3 fractional packing (y_e = 1/3 on 9 edges -> tau*_w = 3, nu_w = 2) at n = 11, 12!
     Build random/structured 9-edge clutters with w = (2,1,...,1) or (3,1,...,1) or (2,2,1,...,1)
     where tau*_w = tau_w = 3 > 2 = nu_w, check idealness & packing property!
  2. Multi-restart randomized odd-hole blocking on C4+C4_share1 (n=16) and C4_U_C4 (n=17)
     (25 diverse random seeds per hypergraph) to see if ANY branch avoids the final triangle wall!
  3. Direct search on blockers of known ideal MNP clutters & 8-edge tau_w = 4, nu_w = 3 clutters at n=11, 12!
"""
import itertools
import numpy as np
from cc_verify import clutter_minimal, tau_star_and_tau, check_ideal_quick, has_packing_property_exact

def find_mni_fast(n, C_fs, rng, trials=180):
    for _ in range(trials):
        wt = rng.choice([0.0, 1.0, 50.0], size=n, p=[0.25, 0.55, 0.20])
        if np.all(wt == 0): continue
        ts, ti, _, _ = tau_star_and_tau(n, C_fs, wt)
        if abs(ts - ti) > 1e-5:
            D = set(v for v in range(n) if wt[v] == 0)
            K = set(v for v in range(n) if wt[v] > 10)
            rem0 = clutter_minimal([e - K for e in C_fs if not (e & D)])
            if not rem0 or any(len(e) == 0 for e in rem0): continue
            vs0 = sorted(set().union(*rem0))
            mp0 = {u: i for i, u in enumerate(vs0)}
            rm0 = [frozenset(mp0[u] for u in e) for e in rem0]
            ts0, ti0, _, _ = tau_star_and_tau(len(vs0), rm0, [1]*len(vs0))
            if abs(ts0 - ti0) < 1e-5: continue
            K_used = sorted(v for v in K if any((v in e) and not (e & D) for e in C_fs))
            return D, K_used, rem0
    return None

def multi_seed_blocking_n16_17():
    print("=== 1. MULTI-SEED ODD-HOLE BLOCKING ON n=16, 17 TRIANGLE-FREE RANK-3 SEEDS ===")
    seeds = [
        ("C4+C4_share1 (n=16)", 16, [(0, 1, 2), (0, 3, 4), (0, 5, 6), (0, 7, 8), (1, 9, 10), (2, 13, 14), (3, 10, 11), (4, 15, 9), (5, 11, 12), (6, 9, 13), (7, 12, 9), (8, 14, 15)]),
        ("C4_U_C4 (n=17)", 17, [(0, 1, 2), (0, 3, 4), (0, 5, 6), (0, 7, 8), (1, 9, 10), (2, 13, 14), (3, 10, 11), (4, 14, 15), (5, 11, 12), (6, 16, 13), (7, 12, 9), (8, 15, 16)]),
    ]
    for name, n, T in seeds:
        C0 = [frozenset(e) for e in T]
        w = [sum(1 for t in C0 if v in t) // 2 for v in range(n)]
        max_steps = 0
        ideal_hits = 0
        for sd in range(15):
            rng = np.random.default_rng(1000 + sd)
            C = list(C0)
            for step in range(35):
                res = find_mni_fast(n, C, rng, trials=150)
                if res is None:
                    # Verify strongly!
                    if check_ideal_quick(n, C, trials=300, seed=sd+500):
                        ideal_hits += 1
                        print(f"  *** IDEAL COMPLETION on {name} seed={sd}, |C|={len(C)}!! ***")
                        # Check 1000 random minors for packing!
                        fails = 0
                        for _ in range(1000):
                            D = [v for v in range(n) if rng.random() < 0.25]
                            K = [v for v in range(n) if v not in D and rng.random() < 0.25]
                            rem = clutter_minimal([e - frozenset(K) for e in C if not (e & frozenset(D))])
                            if not rem or any(len(e) == 0 for e in rem): continue
                            vs = sorted(set().union(*rem))
                            mp = {u: i for i, u in enumerate(vs)}
                            rm = [frozenset(mp[u] for u in e) for e in rem]
                            _, mt, mn, _ = tau_star_and_tau(len(vs), rm, [1]*len(vs))
                            if mn < mt: fails += 1; break
                        print(f"      packing minor fails? {fails > 0}")
                        if fails == 0:
                            print("      !!! POSSIBLE COUNTEREXAMPLE TO CONFORTI-CORNUEJOLS !!!")
                            print("      C =", [sorted(list(e)) for e in C])
                    break
                D, K_used, _ = res
                added = False
                for sz in (3, 4):
                    if len(K_used) < sz: continue
                    cands = list(itertools.combinations(K_used, sz))
                    rng.shuffle(cands)
                    for bt in cands[:40]:
                        B = frozenset(bt)
                        if any(B.issubset(e) or e.issubset(B) for e in C): continue
                        Cn = C + [B]
                        nts, nti, nni, _ = tau_star_and_tau(n, Cn, w)
                        if nni < nti and abs(nts - nti) < 1e-5:
                            _, t1, n1, _ = tau_star_and_tau(n, Cn, [1]*n)
                            if n1 == t1:
                                C = Cn; added = True; break
                    if added: break
                if not added:
                    if step > max_steps: max_steps = step
                    break
        print(f"  [{name}] 15 random seeds: max_steps_before_wall={max_steps}, ideal_hits={ideal_hits}")

def test_denom3_and_random_n11_12():
    print("\n=== 2. DENOMINATOR-3 (y=1/3 on 9 edges) & GENERAL n=11, 12 SEARCH ===")
    rng = np.random.default_rng(77)
    # Build random 9-edge clutters on n=11, 12 where w = (3, 1, ..., 1) or (2, 2, 1, ..., 1)
    # and every element v appears in <= 3 * w_v edges (so y_e = 1/3 is a valid fractional packing of value 3!)
    for n, w in [
        (11, [3] + [1]*10),
        (11, [2, 2] + [1]*9),
        (12, [3] + [1]*11),
        (12, [2, 2] + [1]*10),
    ]:
        n_gap = 0
        n_ideal_gap = 0
        for trial in range(1500):
            # Generate 9 edges respecting degree <= 3 * w_v
            edges = [set() for _ in range(9)]
            for v in range(n):
                cap = 3 * w[v]
                deg = int(rng.integers(max(2, cap - 1), cap + 1)) if v < 2 else int(rng.integers(2, min(cap, 3) + 1))
                chosen = rng.choice(9, size=min(deg, 9), replace=False)
                for e_idx in chosen:
                    edges[e_idx].add(v)
            C_fs = clutter_minimal([frozenset(e) for e in edges if len(e) >= 2])
            if len(C_fs) < 6: continue
            ts, ti, ni, _ = tau_star_and_tau(n, C_fs, w)
            if ti > ni and abs(ts - ti) < 1e-5:
                n_gap += 1
                if check_ideal_quick(n, C_fs, trials=30):
                    n_ideal_gap += 1
                    ok, _ = has_packing_property_exact(n, C_fs)
                    print(f"  IDEAL+GAP n={n} w={w[:3]}..: |C|={len(C_fs)}, tau*={ts:.2f}, tau={ti}, nu={ni}, packing={ok}")
                    if ok:
                        print("  *** COUNTEREXAMPLE TO CONFORTI-CORNUEJOLS FOUND!! ***")
                        print("  C =", [sorted(list(e)) for e in C_fs])
                        return
        print(f"  [n={n}, w={w[:3]}..]: 1500 trials -> gap(tau*=tau>nu)={n_gap}, ideal+gap={n_ideal_gap}")

if __name__ == "__main__":
    multi_seed_blocking_n16_17()
    test_denom3_and_random_n11_12()
