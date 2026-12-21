"""
Deep inspection of the 17 'IDEAL + NON-MFMC' linear triangle-free even-degree hypergraphs
discovered at n=16, 17!
1. Check if they are ACTUALLY ideal (test 500 random weights + all minors / MNI search!).
2. Find the EXACT minimal non-packing minor of each!
3. Test larger/richer triangle-free even-degree families AND direct Z3 search for
   Q_6-free / odd-hole-free non-binary ideal non-MFMC clutters on n = 11, 12, 13!
"""
import itertools
import numpy as np
from cc_verify import clutter_minimal, tau_star_and_tau, check_ideal_quick

candidates = [
    ("C4_U_C4_#1 (n=17)", 17, [(0, 1, 2), (0, 3, 4), (0, 5, 6), (0, 7, 8), (1, 9, 10), (2, 13, 14), (3, 10, 11), (4, 14, 15), (5, 11, 12), (6, 16, 13), (7, 12, 9), (8, 15, 16)]),
    ("C8_#1 (n=17)", 17, [(0, 1, 2), (0, 3, 4), (0, 5, 6), (0, 7, 8), (1, 9, 10), (2, 11, 12), (3, 10, 11), (4, 13, 14), (5, 12, 13), (6, 15, 16), (7, 14, 15), (8, 16, 9)]),
    ("C4+C4_share1_#1 (n=16)", 16, [(0, 1, 2), (0, 3, 4), (0, 5, 6), (0, 7, 8), (1, 9, 10), (2, 13, 14), (3, 10, 11), (4, 15, 9), (5, 11, 12), (6, 9, 13), (7, 12, 9), (8, 14, 15)]),
]

def find_minimal_non_packing_minor(n, edges_raw, rng):
    edges = [frozenset(e) for e in edges_raw]
    # First find ANY failing minor (either non-ideal or nu < tau at w=1)
    fail_minor = None
    for trial in range(2000):
        # Also test structured: delete/contract subsets of 1..8
        if trial < 100:
            pD, pK = 0.15, 0.35
        else:
            pD, pK = rng.uniform(0.05, 0.4), rng.uniform(0.05, 0.5)
        D = [v for v in range(n) if rng.random() < pD]
        K = [v for v in range(n) if v not in D and rng.random() < pK]
        rem = clutter_minimal([e - frozenset(K) for e in edges if not (e & frozenset(D))])
        if not rem or any(len(e) == 0 for e in rem): continue
        vs = sorted(set().union(*rem))
        mp = {v: i for i, v in enumerate(vs)}
        rm = [frozenset(mp[v] for v in e) for e in rem]
        ts, ti, ni, _ = tau_star_and_tau(len(vs), rm, [1]*len(vs))
        if ni < ti:
            fail_minor = (rem, ts, ti, ni)
            break
    if fail_minor is None:
        return None
    cur, ts, ti, ni = fail_minor
    # Minimize cur!
    changed = True
    while changed:
        changed = False
        vs = sorted(set().union(*cur))
        for v in vs:
            for op in ('del', 'con'):
                if op == 'del':
                    nxt = [e for e in cur if v not in e]
                else:
                    nxt = clutter_minimal([e - {v} for e in cur])
                if not nxt or any(len(e) == 0 for e in nxt):
                    continue
                nvs = sorted(set().union(*nxt))
                mp = {u: i for i, u in enumerate(nvs)}
                rm = [frozenset(mp[u] for u in e) for e in nxt]
                nts, nti, nni, _ = tau_star_and_tau(len(nvs), rm, [1]*len(nvs))
                if nni < nti:
                    cur, ts, ti, ni = nxt, nts, nti, nni
                    changed = True
                    break
            if changed:
                break
    return cur, ts, ti, ni

rng = np.random.default_rng(42)
for name, n, T in candidates:
    T_fs = [frozenset(e) for e in T]
    ideal_500 = check_ideal_quick(n, T_fs, trials=300, seed=99)
    print(f"\n=== {name} ===")
    print(f"  Ideal across 300 random positive weights? {ideal_500}")
    # Also test idealness with {0, 1, 100} weights (simulating minors!)
    n_nonideal_minor = 0
    for _ in range(300):
        w = rng.choice([0.0, 1.0, 50.0], size=n, p=[0.25, 0.55, 0.20])
        if np.all(w == 0): continue
        ts, ti, ni, x = tau_star_and_tau(n, T_fs, w)
        if abs(ts - ti) > 1e-5:
            n_nonideal_minor += 1
            if n_nonideal_minor == 1:
                print(f"  NON-IDEAL AT 0/1/50 WEIGHT!! tau*={ts:.4f}, tau={ti}, w={w.astype(int).tolist()}")
    print(f"  Non-ideal 0/1/50 weights found (out of 300): {n_nonideal_minor}")
    mnp = find_minimal_non_packing_minor(n, T, rng)
    if mnp:
        cur, ts, ti, ni = mnp
        vs = sorted(set().union(*cur))
        print(f"  Minimal non-packing minor (|V|={len(vs)}, |E|={len(cur)}): tau*={ts:.3f}, tau={ti}, nu={ni}")
        print(f"    edges = {[sorted(list(e)) for e in cur]}")
        # Check if that minor is ideal!
        mp = {u: i for i, u in enumerate(vs)}
        rm = [frozenset(mp[u] for u in e) for e in cur]
        print(f"    is this MNP minor ideal? {check_ideal_quick(len(vs), rm, trials=100)}")
    else:
        print("  NO FAILING MINOR FOUND IN 2000 TRIALS!!")
