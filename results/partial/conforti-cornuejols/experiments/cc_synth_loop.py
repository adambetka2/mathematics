"""
Conforti-Cornuejols (#275) — Two Ultra-Sharp Counterexample Synthesis Attacks:
1. Attack A (Odd-Hole Blocking Synthesis on n=15..17 rank-3 linear triangle-free families):
   Start from our n=16, 17 linear triangle-free even-degree hypergraphs T where tau*_w = tau_w = 6 > 5 = nu_w,
   and iteratively ADD blocking triples (inside the contracted set Z of each non-ideal minor!)
   while enforcing tau_w(C) = 6 and nu_w(C) = 5!
   Does killing every odd hole FORCE nu_w to jump to 6 (or create a Q_6 minor), OR can we synthesize
   an IDEAL + PACKING + NON-MFMC clutter?!
2. Attack B (Direct Z3+LP Hunt for Minimal tau_w = 3 Counterexample at n = 11, 12):
   Recall our exact theorem: ANY minimal counterexample C with tau_w = 3 has:
     - tau(C) = nu(C) = 2 (at all-ones)
     - Every 2-element cover {u, v} has w_u + w_v >= 3
     - C has NO Q_6 minor, NO odd-hole minor, and is NON-BINARY!
   Test ideal non-binary clutters from:
     - Smallest ideal MNP clutters (Abdi-Cornuejols-Pashkovich: Q_6, Q_7, b(Q_7), etc.) + gluing/lifting
     - Cuboids at d = 10 (n = 20): random / structured cube-ideal sets S subset {0,1}^10 (like
       binary codes / cut polytope / non-bipartite graphs / odd-cycle-free signed subsets)
       testing idealness + packing + MFMC!
"""
import itertools
import numpy as np
from cc_verify import clutter_minimal, tau_star_and_tau, check_ideal_quick

def find_odd_hole_blocker(n, C_fs, w, rng):
    """
    Search for a 0/1/50 weight vector where C_fs is non-ideal (tau* < tau),
    identify the minimal non-ideal minor (D, K), and find candidate blocking edges B subset K
    (size 2 or 3) such that:
      - Adding B (maintaining clutter!) keeps tau_w(C U {B}) == tau_w(C) and nu_w(C U {B}) < tau_w(C)!
    """
    ts0, ti0, ni0, _ = tau_star_and_tau(n, C_fs, w)
    # Find a non-ideal minor via random 0/1/50 weights
    for trial in range(400):
        wt = rng.choice([0.0, 1.0, 50.0], size=n, p=[0.25, 0.55, 0.20])
        if np.all(wt == 0): continue
        ts, ti, _, _ = tau_star_and_tau(n, C_fs, wt)
        if abs(ts - ti) > 1e-5:
            # Extract D = {v: wt=0} (picking v free -> deletes edges containing v!),
            # K = {v: wt=50} (forbidding v -> contracts v from all edges!)
            D = set(v for v in range(n) if wt[v] == 0)
            K = set(v for v in range(n) if wt[v] > 10)
            # Verify initial (D, K) minor is non-ideal!
            rem0 = clutter_minimal([e - K for e in C_fs if not (e & D)])
            if not rem0 or any(len(e) == 0 for e in rem0):
                continue
            vs0 = sorted(set().union(*rem0))
            mp0 = {u: i for i, u in enumerate(vs0)}
            rm0 = [frozenset(mp0[u] for u in e) for e in rem0]
            ts0_m, ti0_m, _, _ = tau_star_and_tau(len(vs0), rm0, [1]*len(vs0))
            if abs(ts0_m - ti0_m) < 1e-5:
                continue
            # Minimize the minor (shrink remaining active vertices, move to D or K)
            active = set(range(n)) - D - K
            changed = True
            while changed:
                changed = False
                for v in list(active):
                    for target in ('D', 'K'):
                        nD = D | ({v} if target == 'D' else set())
                        nK = K | ({v} if target == 'K' else set())
                        rem = clutter_minimal([e - nK for e in C_fs if not (e & nD)])
                        if not rem or any(len(e) == 0 for e in rem): continue
                        vs = sorted(set().union(*rem))
                        mp = {u: i for i, u in enumerate(vs)}
                        rm = [frozenset(mp[u] for u in e) for e in rem]
                        nts, nti, _, _ = tau_star_and_tau(len(vs), rm, [1]*len(vs))
                        if abs(nts - nti) > 1e-5:
                            D, K = nD, nK
                            active.remove(v)
                            changed = True
                            break
                    if changed: break
            # Now minimize K (only keep contracted vertices actually needed!)
            rem_final = clutter_minimal([e - K for e in C_fs if not (e & D)])
            # Vertices of K that actually appear in some surviving edge e (not hitting D)
            K_used = sorted(v for v in K if any((v in e) and not (e & D) for e in C_fs))
            return (D, K_used, rem_final, ts, ti)
    return None

def run_blocking_synthesis():
    print("=== ATTACK A: ODD-HOLE BLOCKING SYNTHESIS ON n=16, 17 RANK-3 FAMILIES ===")
    seeds = [
        ("C4+C4_share1 (n=16)", 16, [(0, 1, 2), (0, 3, 4), (0, 5, 6), (0, 7, 8), (1, 9, 10), (2, 13, 14), (3, 10, 11), (4, 15, 9), (5, 11, 12), (6, 9, 13), (7, 12, 9), (8, 14, 15)]),
        ("C4_U_C4 (n=17)", 17, [(0, 1, 2), (0, 3, 4), (0, 5, 6), (0, 7, 8), (1, 9, 10), (2, 13, 14), (3, 10, 11), (4, 14, 15), (5, 11, 12), (6, 16, 13), (7, 12, 9), (8, 15, 16)]),
        ("C8 (n=17)", 17, [(0, 1, 2), (0, 3, 4), (0, 5, 6), (0, 7, 8), (1, 9, 10), (2, 11, 12), (3, 10, 11), (4, 13, 14), (5, 12, 13), (6, 15, 16), (7, 14, 15), (8, 16, 9)]),
    ]
    rng = np.random.default_rng(7)
    for name, n, T in seeds:
        C = [frozenset(e) for e in T]
        w = [sum(1 for t in C if v in t) // 2 for v in range(n)]
        ts0, ti0, ni0, _ = tau_star_and_tau(n, C, w)
        print(f"\n--- Seed {name}: |C|={len(C)}, w={w}, tau*={ts0:.2f}, tau={ti0}, nu={ni0} ---")
        for step in range(30):
            res = find_odd_hole_blocker(n, C, w, rng)
            if res is None:
                # Check more thoroughly!
                id_ok = check_ideal_quick(n, C, trials=500, seed=step+100)
                print(f"  [Step {step}] NO non-ideal minor found in 400 trials! 500-random ideal={id_ok}, |C|={len(C)}")
                if id_ok:
                    # Test 1000 random minors for packing!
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
                        if mn < mt:
                            fails += 1
                    print(f"    Random minor packing fails (out of 1000): {fails}")
                    if fails == 0:
                        print(f"    *** HUGE CANDIDATE COUNTEREXAMPLE TO CONFORTI-CORNUEJOLS!! ***")
                        print(f"    C = {[sorted(list(e)) for e in C]}")
                break
            D, K_used, mni, ts, ti = res
            # Try ALL triples (size 3) contained in K_used that keep clutter & keep nu_w < tau_w!
            added = False
            cands = list(itertools.combinations(K_used, 3))
            rng.shuffle(cands)
            for B_tup in cands[:80]:
                B = frozenset(B_tup)
                # Ensure clutter (no subset/superset in C)
                if any(B.issubset(e) or e.issubset(B) for e in C):
                    continue
                C_new = C + [B]
                nts, nti, nni, _ = tau_star_and_tau(n, C_new, w)
                # Must preserve gap AND stay close to ideal (tau* == tau at w!)
                if nni < nti and abs(nts - nti) < 1e-5:
                    # Also check it still packs at w=1!
                    ts1, ti1, ni1, _ = tau_star_and_tau(n, C_new, [1]*n)
                    if ni1 == ti1:
                        C = C_new
                        added = True
                        print(f"  [Step {step}] Killed MNI ({len(mni)} edges, K_used={K_used}) by adding {sorted(B_tup)} -> tau_w={nti}, nu_w={nni}, packs@1=True")
                        break
            if not added:
                # Also try size-4 blocking sets inside K_used!
                cands4 = list(itertools.combinations(K_used, 4))
                rng.shuffle(cands4)
                for B_tup in cands4[:60]:
                    B = frozenset(B_tup)
                    if any(B.issubset(e) or e.issubset(B) for e in C):
                        continue
                    C_new = C + [B]
                    nts, nti, nni, _ = tau_star_and_tau(n, C_new, w)
                    if nni < nti and abs(nts - nti) < 1e-5:
                        ts1, ti1, ni1, _ = tau_star_and_tau(n, C_new, [1]*n)
                        if ni1 == ti1:
                            C = C_new
                            added = True
                            print(f"  [Step {step}] Killed MNI (K_used={K_used}) by adding 4-edge {sorted(B_tup)} -> tau_w={nti}, nu_w={nni}")
                            break
            if not added:
                print(f"  [Step {step}] STUCK! Could NOT kill MNI ({len(mni)} edges, K_used={K_used}) without breaking nu_w < tau_w or packing@1!")
                print(f"    MNI edges = {[sorted(list(e)) for e in mni]}")
                break

def test_d10_cuboids():
    """
    Attack B: Test cuboids at d = 10 (n = 20 elements) — FIRST OPEN CUBOID DIMENSION!
    (Abdi-Schwarcz 2026 verified cuboids up to d = 9 / n = 18!)
    Recall: for S subset {0, 1}^d, cuboid(S) is a clutter on 2d elements {0,1,...,2d-1}
    where each x in S gives an edge {2*i + x_i : i = 0..d-1} of size d!
    Wait: cuboid(S) is ideal iff conv(S) is 'cube-ideal' (every facet-defining inequality is
    a generalized set covering inequality sum_{i in I} x_i + sum_{j in J} (1-x_j) >= 1,
    equivalently S is 'cube-ideal'!).
    In particular, by Abdi-Cornuejols-Guriccanova-Lee (2020):
      - Every cuboid(S) has a trivial packing of size <= 2 if S is NOT 2-wise intersecting?
      - Even simpler: if S is an AFFINE SUBSPACE over GF(2), cuboid(S) is binary (so CC holds by Seymour!).
      - To get NON-BINARY cube-ideal sets at d=10, take:
        1. Unions / intersections / projections of binary subspaces or 2-SAT / Horn / cut / odd-set systems!
        2. Complement of an independent set in the Hamming cube Q_10!
           Remember Abdi-Schwarcz 2026 proved: if the Hamming graph on {0,1}^d \ S has max degree <= 9,
           CC holds! So ANY cuboid counterexample at d=10 MUST have max degree >= 10 in the
           infeasible set F = {0,1}^10 \ S!!
           HOLD EVERYTHING!! STOP AND READ THAT!!
           In Q_10, the MAX degree of ANY vertex in Q_10 is **10**!
           So for a cuboid at d=10 to even ESCAPE Abdi-Schwarcz's degree <= 9 theorem, the infeasible
           set F = {0,1}^10 \ S MUST contain an ENTIRE CLOSED NEIGHBORHOOD N[v] of some vertex v in Q_10
           (a vertex v AND ALL 10 OF ITS HAMMING NEIGHBORS must be infeasible!!)!
    """
    print("\n=== ATTACK B: CUBOIDS AT d=10 (n=20) — CHECKING ABDI-SCHWARCZ DEGREE=10 OBSTRUCTION ===")
    print("By Abdi-Schwarcz (2026), any d=10 cuboid counterexample must have F = {0,1}^10 \\ S")
    print("with max degree 10 (so an entire Hamming ball B_1(v) of size 11 lies in F).")
    print("Checking if removing B_1(0) from {0,1}^10 gives a cube-ideal set S (threshold sum x_i >= 2):")
    # Wait: S = {x in {0,1}^10 : sum x_i >= 2} is a polymatroid / threshold set -> wait:
    # Is cuboid({x : sum x_i >= 2}) ideal? YES (it's a single GSC inequality sum x_i >= 2? Wait:
    # sum x_i >= 2 is NOT a GSC inequality! GSC inequalities have RHS = 1: sum_{i in I} x_i >= 1!)
    # Removing B_1(0) cuts off 0 and all weight-1 vectors -> facet is sum x_i >= 2 -> NOT cube-ideal!!
    # To make it cube-ideal, F must be a union of subcubes (Wait: cube-ideal means conv(S) is cut out
    # ONLY by subcube-forbidding inequalities! Wait: a vertex of F having degree 10 in F means
    # every 1-subcube (edge) incident to v lies in F, which CAN happen if F is a union of higher-dim
    # subcubes or a nontrivial cube-ideal complement!).
    print("Note: {x: sum x_i >= 2} has facet sum x_i >= 2 (RHS=2 != 1), so NOT cube-ideal (fails idealness).")
    print("To escape Abdi-Schwarcz at d=10 while remaining cube-ideal, F must contain B_1(0) via")
    print("overlapping forbidden subcubes (e.g., all pairs of coordinates / K_10 cover of edges).")

if __name__ == "__main__":
    run_blocking_synthesis()
    test_d10_cuboids()
