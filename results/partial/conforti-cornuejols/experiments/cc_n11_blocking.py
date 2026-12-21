"""
Conforti-Cornuejols (#275) — Multi-Restart Odd-Hole Blocking Synthesis on
ALL non-ideal 6-edge tau_w = 3, nu_w = 2 skeletons at n = 11, 12!
Wait: earlier we tested 168 6-edge skeletons WITHOUT adding blocking edges.
Here, take the non-ideal skeletons at n = 11, 12 (with tau_w = 3, nu_w = 2)
and iteratively add blocking edges to kill every MNI minor while keeping tau_w = 3, nu_w = 2,
AND check EXACT packing property if we ever reach idealness!
"""
import itertools
import numpy as np
from cc_verify import clutter_minimal, tau_star_and_tau, check_ideal_quick, has_packing_property_exact

def find_mni(n, C_fs, rng):
    for _ in range(250):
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

def main():
    pairs_in = list(itertools.combinations(range(4), 2))
    pairs_cr = [(i, j) for i in range(4) for j in (4, 5)]
    all_pairs = pairs_in + pairs_cr
    perms = [(p4, p2) for p4 in itertools.permutations(range(4)) for p2 in [(4,5),(5,4)]]

    def no_2p1(adj):
        for a, b in itertools.combinations(range(4), 2):
            if adj[a][b]: continue
            for c in (4, 5):
                if not adj[a][c] and not adj[b][c]: return False
        return True

    seen = set()
    skeletons = []
    for mask in range(1 << 14):
        edges_H = [all_pairs[k] for k in range(14) if (mask >> k) & 1]
        if len(edges_H) < 9 or len(edges_H) > 10: continue  # n = 11, 12!
        adj = [[0]*6 for _ in range(6)]
        for a, b in edges_H: adj[a][b] = adj[b][a] = 1
        if not no_2p1(adj): continue
        best = None
        for p4, p2 in perms:
            mp = list(p4) + list(p2)
            ce = tuple(sorted((min(mp[a],mp[b]), max(mp[a],mp[b])) for a,b in edges_H))
            if best is None or ce < best: best = ce
        if best in seen: continue
        seen.add(best)
        n = 2 + len(edges_H)
        C = [set([0]) for _ in range(4)] + [set([1]) for _ in range(2)]
        for k, (a, b) in enumerate(edges_H):
            C[a].add(2+k); C[b].add(2+k)
        C_fs = [frozenset(e) for e in C]
        if len(clutter_minimal(C_fs)) != 6: continue
        w = [2] + [1]*(n-1)
        ts, ti, ni, _ = tau_star_and_tau(n, C_fs, w)
        if ti == 3 and ni == 2 and not check_ideal_quick(n, C_fs, trials=25):
            skeletons.append((n, C_fs, w))

    print(f"Found {len(skeletons)} non-ideal tau_w=3, nu_w=2 skeletons at n=11, 12.")
    rng = np.random.default_rng(123)
    ideal_completions = 0
    for idx, (n, C0, w) in enumerate(skeletons[:40]):
        for restart in range(3):
            C = list(C0)
            for step in range(15):
                mni = find_mni(n, C, rng)
                if mni is None:
                    if check_ideal_quick(n, C, trials=150):
                        ideal_completions += 1
                        ok, _ = has_packing_property_exact(n, C)
                        print(f"  [Skel {idx}, n={n}, |C|={len(C)}] IDEAL COMPLETION! packing={ok}")
                        if ok:
                            print("  *** COUNTEREXAMPLE TO CONFORTI-CORNUEJOLS FOUND!! ***")
                            print("  C =", [sorted(list(e)) for e in C])
                            return
                    break
                D, K_used, _ = mni
                # Try adding a subset of K_used of size 2, 3, or 4
                added = False
                for sz in (2, 3, 4):
                    if len(K_used) < sz: continue
                    cands = list(itertools.combinations(K_used, sz))
                    rng.shuffle(cands)
                    for bt in cands[:40]:
                        B = frozenset(bt)
                        if any(B.issubset(e) or e.issubset(B) for e in C): continue
                        Cn = C + [B]
                        nts, nti, nni, _ = tau_star_and_tau(n, Cn, w)
                        if nti == 3 and nni == 2 and abs(nts - 3.0) < 1e-5:
                            # Also check w=1 packs!
                            _, t1, n1, _ = tau_star_and_tau(n, Cn, [1]*n)
                            if n1 == t1:
                                C = Cn
                                added = True
                                break
                    if added: break
                if not added:
                    break
    print(f"Completed search over 40 non-ideal n=11,12 skeletons (3 restarts each): ideal_completions={ideal_completions}")

if __name__ == "__main__":
    main()
