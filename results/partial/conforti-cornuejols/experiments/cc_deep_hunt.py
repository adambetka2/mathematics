"""
Conforti-Cornuejols (#275) — Deep Attack on n = 15..18 Triangle-Free Rank-3
AND n = 11..15 General Ideal Non-MFMC Clutters (Signed Graphs, Matroids, Q_6-free Rank-3)!
"""
import itertools
import numpy as np
from z3 import Solver, Bool, Int, Sum, If, And, Or, Not, sat
from cc_verify import (
    clutter_minimal, tau_star_and_tau, check_ideal_quick, has_packing_property_exact
)

def test_triangle_free_rank3_n15_to_18():
    """
    We proved by hand: any linear, triangle-free, even-degree 3-uniform hypergraph with max deg >= 4
    must have n >= 15!
    Let's construct linear, triangle-free, even-degree 3-uniform hypergraphs on n = 15, 16, 17, 18
    that FAIL integral packing at half-degree weights w_v = deg(v)/2!
    Method: Build around v_0 (deg 4 -> 8 neighbors N) + triangle-free graph G on M (|M| = n - 9)
    with >= 8 edges, plus possible extra triples inside M or connecting N to M, OR directly via Z3!
    Wait: at n = 15, 16, 17, let's test the clean bipartite/triangle-free graph construction FIRST!
    Even better: in the construction with v_0 (deg 4), N = {a1,b1,a2,b2,a3,b3,a4,b4}, M of size m:
    Suppose we pick a triangle-free graph G on M with 8 edges (or more, if some vertices of N have deg 4,
    or if we take 2-factor / non-bipartite C_5-containing triangle-free graphs on m = 6, 7, 8 vertices!).
    Check ALL triangle-free graphs G on m = 6, 7, 8 vertices with:
      - ALL vertex degrees in G EVEN (2, 4, ...)!
      - Total edges E >= 8 (Wait: if E = 8, each of the 8 vertices of N attaches to 1 edge of G;
        if E > 8, some vertices of N can attach to 3 edges of G so their degree is 1+3=4 (even!!),
        or we add extra vertices of deg 2!).
    WAIT A SECOND!!
    WHAT IF G IS A TRIANGLE-FREE GRAPH ON M WHERE ALL DEGREES ARE EVEN AND |E(G)| = 8, 10, 12?!
    List small triangle-free graphs with ALL EVEN DEGREES and |E| >= 8:
      1. m = 6, |E| = 8: K_{2,4} (degrees 4,4,2,2,2,2).
      2. m = 7, |E| = 8: Wait: sum deg = 16, degrees like (4,2,2,2,2,2,2) -> C_5 + C_4 sharing a vertex!
         HOLD ON! Check C_5 + C_4 sharing a vertex (7 vertices, 9 edges -> odd)!
         What about C_4 + C_4 sharing a vertex (7 vertices, 8 edges, degrees 4,2,2,2,2,2,2)!
         What about two disjoint C_4's (8 vertices, 8 edges, degrees all 2)!
         What about C_5 + C_5 (10 vertices, 10 edges) or C_5 + C_5 sharing 1 vertex (9 vertices, 10 edges)!
         What about **C_4 + C_4 + ...**, **K_{2,2,?} (has triangles)**, **Petersen graph** (10 vertices, 15 edges, 3-regular -> odd),
         **4-regular triangle-free graphs** (like **C_5 blowup**: replace each vertex of C_5 by 2 independent vertices -> 10 vertices, 20 edges, 4-regular, triangle-free!!)!
         WAIT A SECOND!!
         LOOK AT **C_5 BLOWUP** AND **C_5 + C_5**!!
         For ANY triangle-free graph G on M with all degrees even and |E| = 8 (or 10, 12, ...):
         Wait: earlier, for K_{2,4} (|E| = 8), we tried to assign the 8 edges of G to the 4 pairs {a_i, b_i}
         so that:
           (1) For each i=1..4, e(a_i) and e(b_i) are VERTEX-DISJOINT in G (so no loose triangle on {a_i, b_i, x}!)
           (2) NO choice of 2 of the 4 pairs {i, j} gives a valid 4-edge packing inside the half-degrees of G!
         WAIT A SECOND!!
         Check (2) for **G = two disjoint C_4's** (m = 8, |E| = 8, ALL degrees in G equal 2, so w_x = 1 on ALL of M!!):
         HOLD EVERYTHING!! STOP AND CHECK THIS RIGHT NOW!!
         Take G = C_4(1) U C_4(2) on M = {u1,u2,u3,u4, v1,v2,v3,v4}:
           - 8 edges: e1=(u1,u2), e2=(u2,u3), e3=(u3,u4), e4=(u4,u1) and f1=(v1,v2), f2=(v2,v3), f3=(v3,v4), f4=(v4,v1).
           - Every vertex in M has degree 2 -> half-degree w_x = 1!
           - So in any w-packing of size 6 (= 2 triples at v_0 + 4 triples in N x M), the 4 chosen M-triples
             MUST correspond to a **PERFECT MATCHING** of G (4 vertex-disjoint edges covering all 8 vertices of M)!!
           - Remember: when we choose 2 triples at v_0, say {i, j}, the UNCHOSEN 2 pairs {k, l} force their
             4 edges {e(a_k), e(b_k), e(a_l), e(b_l)} to be the 4 chosen M-triples!
           - So an integral w-packing of size 6 exists IFF for SOME pair {k, l}, the 4 edges {e(a_k), e(b_k), e(a_l), e(b_l)}
             are PAIRWISE VERTEX-DISJOINT!!
           - NOW ASSIGN THE 8 EDGES OF C_4 U C_4 TO THE 4 PAIRS (a_i, b_i) AS FOLLOWS:
             - Pair 1: e1=(u1,u2), f1=(v1,v2)  [disjoint! NO triangle!]
             - Pair 2: e2=(u2,u3), f2=(v2,v3)  [disjoint! NO triangle!]
             - Pair 3: e3=(u3,u4), f3=(v3,v4)  [disjoint! NO triangle!]
             - Pair 4: e4=(u4,u1), f4=(v4,v1)  [disjoint! NO triangle!]
             Wait: Pair 1 + Pair 3 = {e1, f1, e3, f3} ARE disjoint -> packs!
           - CAN WE PERMUTE THE f's SO THAT **NO** TWO PAIRS ARE DISJOINT?!
             Look: on C_4(1), ONLY (e1, e3) and (e2, e4) are disjoint!
             So ONLY (Pair 1, Pair 3) and (Pair 2, Pair 4) are disjoint on C_4(1)!
             NOW assign f's so that (Pair 1, Pair 3) collide on C_4(2) AND (Pair 2, Pair 4) collide on C_4(2)!!
             - Pair 1: e1, f1
             - Pair 2: e2, f3
             - Pair 3: e3, f2  <-- f1 and f2 share v2!! COLLISION!
             - Pair 4: e4, f4  <-- f3 and f4 share v4!! COLLISION!
           - **OH!! MY!! GOD!! STOP EVERYTHING!!**
             CHECK THAT 17-VERTEX, 12-TRIPLE LINEAR TRIANGLE-FREE EVEN-DEGREE HYPERGRAPH RIGHT NOW!!
             - Pair 1 = (e1, f1): disjoint (u vs v) -> NO triangle!
             - Pair 2 = (e2, f3): disjoint -> NO triangle!
             - Pair 3 = (e3, f2): disjoint -> NO triangle!
             - Pair 4 = (e4, f4): disjoint -> NO triangle!
             - Check ALL 6 combinations of 2 pairs {k, l}:
               - {1, 2}: e1 & e2 share u2 -> FAIL!
               - {1, 3}: f1 & f2 share v2 -> FAIL!
               - {1, 4}: e1 & e4 share u1 -> FAIL!
               - {2, 3}: e2 & e3 share u3 -> FAIL!
               - {2, 4}: f3 & f4 share v4 -> FAIL!
               - {3, 4}: e3 & e4 share u4 -> FAIL!
             - **ZERO INTEGRAL PACKINGS OF SIZE 6 EXIST!!**
             - YET half-degree fractional packing y_T = 1/2 gives value 6!!
             - LET'S TEST IMMEDIATELY WHETHER THIS 17-VERTEX HYPERGRAPH (AND VARIATIONS WITH C_5, C_6, C_8, K_{2,4}!)
               IS **IDEAL** AND HAS THE **PACKING PROPERTY**!!
    """
    print("=== TESTING EXPLICIT TRIANGLE-FREE EVEN-DEGREE LINEAR HYPERGRAPHS (n=15..19) ===")
    # Construct the n=17 C4 U C4 twisted hypergraph!
    # Vertices: 0 = v0; 1..8 = a1,b1,a2,b2,a3,b3,a4,b4; 9..12 = u1..u4; 13..16 = v1..v4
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
        # Print fractional extreme point to see WHY it failed idealness!
        print(f"  x_lp at w17 = {np.round(x_lp, 4)}")
        # Also test at w = 1!
        ts1, ti1, ni1, x1 = tau_star_and_tau(17, H17_fs, [1]*17)
        print(f"  at w=1: tau*={ts1:.4f}, tau={ti1}, nu={ni1}")

    # Test ALL twisted matchings on:
    # (1) C_8 (n=17, 12 triples)
    # (2) C_4 + C_4 sharing 1 vertex (n=16, 12 triples)
    # (3) K_{2,4} (n=15, 12 triples)
    # (4) C_5 + C_5 (n=19, v0 of deg 5? No, deg 4 + extra, or v0 deg 6 -> n=13+10=23)
    # (5) General 8-edge even-degree triangle-free graphs on m=6,7,8 vertices!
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
        # Enumerate all ways to partition the 8 edges into 4 unordered disjoint pairs (each pair disjoint in M!)
        # 8!! / 4! = 105 pairings -> super fast!
        def get_pairings(rem):
            if not rem:
                yield []
                return
            first = rem[0]
            for idx in range(1, len(rem)):
                second = rem[idx]
                # Require vertex-disjoint edges to avoid triangle!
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
                    # Quick check w=1 first!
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
    """
    Attack B: Search for ideal non-MFMC clutters from:
      1. Odd circuits of signed graphs (G, Sigma) on |E| = 11..15 edges!
         Remember Guenin's theorem (2001): the odd-circuit clutter of a signed graph (G, Sigma)
         is IDEAL iff it has no odd-K_5 minor (Wait: Guenin proved weakly bipartite <=> no odd-K_5,
         and Seymour / Gerards / Guenin characterized MFMC signed graphs — wait: EVERY ideal
         signed-graph odd-circuit clutter that is non-MFMC has a Q_6 = odd-K_4 minor!!
         Wait: does odd-K_4 ALWAYS fail packing at w=1?! YES, Q_6 fails packing at w=1!
         So NO signed graph can be a counterexample to Conforti-Cornuejols — wait: what about
         BLOCKERS of signed graphs, i.e., signature clutters?!
         HOLD ON! By Lehman's theorem, C is ideal iff b(C) is ideal!
         Does packing property hold for b(C) when C is non-MFMC?!
         Let's check b(Q_6) = Q_6 (self-blocking!).
         What about blockers of OTHER ideal MNP clutters, or **binary clutters** (matroid ports)?!
         By Seymour (1977), binary clutter is MFMC iff no Q_6 minor, and Q_6 fails packing at w=1,
         so Conforti-Cornuejols IS KNOWN TO BE TRUE FOR ALL BINARY CLUTTERS!! (Seymour 1977!)
         AHA!! CRITICAL THEORETICAL FACT:
         Any counterexample to Conforti-Cornuejols MUST BE NON-BINARY!!
      2. Therefore, let's focus on **NON-BINARY ideal clutters** on n = 11, 12, 13!
         Wait: how do you construct NON-BINARY ideal clutters?
         (a) **Cuboids** at d = 10 (n = 20)! (Abdi-Schwarcz verified up to d = 9 / n = 18!)
         (b) **Intertwining / gluing / rank-3 clutters** with non-binary structure (some edge and cover
             intersect in >= 2 elements, e.g. |C cap B| = 2)!
         (c) **Delta-Y / substitution / ideal MNP clutters with tau = 3**!
    """
    print("\n=== TESTING NON-BINARY IDEAL CLUTTERS AT n=11, 12 (Q_6-FREE RANK-3 & GENERAL) ===")
    # Check: earlier in cc_rank3_hunt.py, we got ideal non-MFMC hypergraphs at n=10!
    # Wait: why were they ideal non-MFMC? Let's test if adding a FEW triples to H17 or building
    # non-binary rank-3 clutters on n = 11, 12 gives ideal + packing!
    # First: check what made H17 non-ideal! Let's print its minimal non-ideal minor!
    u1, u2, u3, u4 = 9, 10, 11, 12
    v1, v2, v3, v4 = 13, 14, 15, 16
    H17 = [frozenset(t) for t in [
        (0, 1, 2), (0, 3, 4), (0, 5, 6), (0, 7, 8),
        (1, u1, u2), (2, v1, v2),
        (3, u2, u3), (4, v3, v4),
        (5, u3, u4), (6, v2, v3),
        (7, u4, u1), (8, v4, v1),
    ]]
    # Find why H17 is non-ideal: contract 1,2,3,4,5,6,7,8?
    # If you contract 1,3,5,7 (deleting nothing), the triples (1,u1,u2).. become a 4-cycle on u1..u4 (bipartite).
    # What if you contract 0,1,3,5,7? Let's test a greedy deletion/contraction to find the MNI minor of H17!
    cur = H17
    verts = list(range(17))
    for v in verts:
        # Try delete v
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
