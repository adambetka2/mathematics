"""
Deep probe of #298 (FEI Conjecture) across:
1. Exact inspection of the n=6 record 6.27895 function + Hod's exact tree/lexicographic family.
2. Overlapping w-DNFs (random, clique, bipartite, codewords) on n = 8..16 variables!
   Wait: for a w-DNF, I(f) <= w ALWAYS; test H(f)/I(f) AND H(f)/w across densities!
3. Non-monotone algebraic / parity-modulated / XOR-of-DNFs / Read-k / Bent-selector /
   Boolean-threshold-of-quadratic functions on n = 8..16!
4. Check our exact single-step entropy identity:
   H(f) - (H(f_+)+H(f_-))/2 = sum_S m_S (1 + h2(q_S/m_S) - h2(cos^2 theta_S))
   across ALL coordinates i = 1..n simultaneously!
"""
import math
import numpy as np

def fwht(a):
    x = a.astype(np.float64, copy=True)
    n = x.shape[0]
    h = 1
    while h < n:
        x = x.reshape(-1, 2 * h)
        u = x[:, :h].copy()
        v = x[:, h:].copy()
        x[:, :h] = u + v
        x[:, h:] = u - v
        h <<= 1
    return x.ravel() / n

def fei_full(f):
    N = f.shape[0]
    n = int(round(math.log2(N)))
    fhat = fwht(f)
    w = fhat * fhat
    idx = np.arange(N, dtype=np.uint32)
    pc = np.zeros(N, dtype=np.int32)
    for b in range(n):
        pc += (idx >> b) & 1
    I = float(np.sum(pc * w))
    nz = w[w > 1e-300]
    H = float(-np.sum(nz * np.log2(nz)))
    mean = float(fhat[0])
    # Also compute H(f) - 1/2*(H(f_+)+H(f_-)) averaged over all n coordinates!
    avg_step_ratio = 0.0
    max_step_ratio = 0.0
    min_step_ratio = 1e9
    for b in range(n):
        step = 1 << b
        fr = f.reshape(-1, 2 * step)
        fp = fr[:, :step].ravel()
        fm = fr[:, step:].ravel()
        # Inf_b
        inf_b = float(np.mean(fp != fm))
        if inf_b > 1e-12:
            fhp = fwht(fp); wp = fhp * fhp; Hp = float(-np.sum(wp[wp > 1e-300] * np.log2(wp[wp > 1e-300])))
            fhm = fwht(fm); wm = fhm * fhm; Hm = float(-np.sum(wm[wm > 1e-300] * np.log2(wm[wm > 1e-300])))
            r = (H - 0.5 * (Hp + Hm)) / inf_b
            avg_step_ratio += (H - 0.5 * (Hp + Hm))
            max_step_ratio = max(max_step_ratio, r)
            min_step_ratio = min(min_step_ratio, r)
    avg_step_ratio = avg_step_ratio / I if I > 1e-12 else 0.0
    return H, I, H / I if I > 1e-12 else 0.0, mean, min_step_ratio, avg_step_ratio, max_step_ratio

def test_overlapping_dnfs():
    print("=== 1. Overlapping w-DNFs (Random, Clique, Projective/Steiner) ===")
    rng = np.random.default_rng(42)
    for n, w in [(10, 3), (12, 3), (12, 4), (14, 4), (15, 4), (15, 5), (16, 4), (16, 5)]:
        N = 1 << n
        idx = np.arange(N, dtype=np.uint32)
        best = (0.0, 0, 0, 0, 0)
        for m in [int(c * (2**w)) for c in [0.3, 0.5, 0.7, 1.0, 1.5, 2.5, 4.0]]:
            if m < 1: continue
            for trial in range(5):
                # Generate m random w-subsets of [n]
                any_c = np.zeros(N, dtype=bool)
                for _ in range(m):
                    bits = rng.choice(n, size=w, replace=False)
                    mask = 0
                    for b in bits:
                        mask |= (1 << int(b))
                    any_c |= ((idx & mask) == mask)
                f = np.where(any_c, -1.0, 1.0)
                if np.all(f == f[0]):
                    continue
                fhat = fwht(f); wt = fhat * fhat
                pc = np.zeros(N, dtype=np.int32)
                for b in range(n): pc += (idx >> b) & 1
                I = float(np.sum(pc * wt))
                H = float(-np.sum(wt[wt > 1e-300] * np.log2(wt[wt > 1e-300])))
                if I > 1e-9 and H / I > best[0]:
                    best = (H / I, m, H, I, float(fhat[0]))
        print(f"Random {w}-DNF on n={n:2d}: best H/I={best[0]:.4f} (m={best[1]}, H={best[2]:.4f}, I={best[3]:.4f}, mean={best[4]:.3f})")

    # Triangle-containing graph on v=5 (n=10 edges) and v=6 (n=15 edges)
    for v in [5, 6]:
        edges = [(i, j) for i in range(v) for j in range(i+1, v)]
        n = len(edges)
        e2i = {e: idx for idx, e in enumerate(edges)}
        N = 1 << n
        idx = np.arange(N, dtype=np.uint32)
        has_tri = np.zeros(N, dtype=bool)
        for i in range(v):
            for j in range(i+1, v):
                for k in range(j+1, v):
                    mask = (1 << e2i[(i,j)]) | (1 << e2i[(i,k)]) | (1 << e2i[(j,k)])
                    has_tri |= ((idx & mask) == mask)
        f = np.where(has_tri, -1.0, 1.0)
        H, I, r, mean, mn, av, mx = fei_full(f)
        print(f"Triangle(K_{v}, n={n}): H={H:.4f}, I={I:.4f}, H/I={r:.4f}, mean={mean:.3f}, step_ratios(min/avg/max)=({mn:.2f}/{av:.2f}/{mx:.2f})")

        # K_4-containing on v=6 (n=15)
        if v == 6:
            has_k4 = np.zeros(N, dtype=bool)
            from itertools import combinations
            for quad in combinations(range(v), 4):
                mask = 0
                for a, b in combinations(quad, 2):
                    mask |= (1 << e2i[(a, b)])
                has_k4 |= ((idx & mask) == mask)
            f4 = np.where(has_k4, -1.0, 1.0)
            H, I, r, mean, mn, av, mx = fei_full(f4)
            print(f"K4-clique(K_6, n=15): H={H:.4f}, I={I:.4f}, H/I={r:.4f}, mean={mean:.3f}, step_ratios=({mn:.2f}/{av:.2f}/{mx:.2f})")

def test_nonmonotone_and_step_ratios():
    print("\n=== 2. Testing Min-Over-Coordinates Step Ratio min_i [H(f)-(H(f_i+)+H(f_i-))/2] / Inf_i(f) ===")
    # CRITICAL INDUCTIVE QUESTION:
    # Earlier we proved Bent+1flip has ONE coordinate with step_ratio = m -> inf!
    # Wait: on Bent+1flip, OTHER coordinates have step_ratio <= 2!
    # WHAT IF WE CHECK min_{i: Inf_i > 0} step_ratio(f, i)!!
    # If there EXISTS a universal constant C such that for EVERY nonconstant Boolean f,
    #   min_{i: Inf_i(f) > 0} (H(f) - (H(f_i+) + H(f_i-))/2) / Inf_i(f) <= C,
    # THEN BY TRIVIAL INDUCTION ON n (ALWAYS PICKING THAT COORDINATE i!!),
    #   H(f) <= C * I(f) WOULD BE PROVED 100% UNCONDITIONALLY!!
    # STOP AND TEST THAT RIGHT NOW!!
    rng = np.random.default_rng(2026)

    # Test on symmetric / transitive / bent / tribes / random / lexicographic / addressing / parity-masked!
    def check(name, f):
        H, I, r, mean, mn, av, mx = fei_full(f)
        print(f"{name:34s} | H={H:6.3f} I={I:6.3f} H/I={r:6.3f} | step_ratio min={mn:7.3f} avg={av:7.3f} max={mx:7.3f}")

    # 1. Symmetric functions (ALL coordinates have IDENTICAL step_ratio -> min == avg == max!!)
    for n in [6, 8, 10, 12, 14]:
        N = 1 << n
        idx = np.arange(N, dtype=np.uint32)
        pc = np.zeros(N, dtype=np.int32)
        for b in range(n): pc += (idx >> b) & 1
        # AND_n
        f_and = np.where(pc == n, -1.0, 1.0)
        check(f"AND_{n}", f_and)
        # Majority
        f_maj = np.where(pc >= n // 2, -1.0, 1.0)
        check(f"Maj_{n}", f_maj)
        # Exact-weight indicator (non-monotone symmetric!)
        f_eq = np.where(pc == n // 2, -1.0, 1.0)
        check(f"ExactHalf_{n}", f_eq)
        # Parity on subset / mod-3
        f_m3 = np.where((pc % 3) == 0, -1.0, 1.0)
        check(f"Mod3_{n}", f_m3)

    # 2. Symmetric / vertex-transitive NON-MONOTONE functions that try to mimic Bent+1flip on ALL coords!
    # Wait: what about a SYMMETRIC perturbation of a bent-like or quadratic function?
    # E.g. f(x) = (-1)^{sum_{i<j} x_i x_j} = (-1)^{C(|x|, 2)} (symmetric quadratic bent-like!)
    for n in [6, 8, 10, 12]:
        N = 1 << n
        idx = np.arange(N, dtype=np.uint32)
        pc = np.zeros(N, dtype=np.int32)
        for b in range(n): pc += (idx >> b) & 1
        f_q = np.where(((pc * (pc - 1) // 2) & 1) == 1, -1.0, 1.0)
        check(f"SymQuad_{n}", f_q)
        # Flip weight 0 (1 point!) on SymQuad: STILL SYMMETRIC!!
        f_q1 = f_q.copy(); f_q1[0] *= -1.0
        check(f"SymQuad+1flip_{n}", f_q1)

    # 3. Cyclic-shift transitive functions! E.g. Bent + small symmetric perturbation,
    #    or cyclic-shift OR of ANDs (overlapping cyclic tribes!)
    for n, w in [(10, 3), (12, 3), (12, 4), (14, 4), (15, 4)]:
        N = 1 << n
        idx = np.arange(N, dtype=np.uint32)
        any_c = np.zeros(N, dtype=bool)
        for s in range(n):
            mask = 0
            for j in range(w):
                mask |= (1 << ((s + j) % n))
            any_c |= ((idx & mask) == mask)
        f_cyc = np.where(any_c, -1.0, 1.0)
        check(f"CyclicTribes(n={n},w={w})", f_cyc)

    # 4. Random balanced functions & low-influence random thresholds
    for n in [6, 8, 10]:
        N = 1 << n
        f_rnd = rng.choice([-1.0, 1.0], size=N)
        check(f"Random(n={n})", f_rnd)

    # 5. Tribes (all coords symmetric!)
    for w, m in [(2, 4), (3, 4), (3, 5), (4, 4)]:
        n = w * m
        N = 1 << n
        idx = np.arange(N, dtype=np.uint32)
        mask = (1 << w) - 1
        any_t = np.zeros(N, dtype=bool)
        for t in range(m):
            any_t |= (((idx >> (t * w)) & mask) == mask)
        check(f"Tribes(w={w},m={m})", np.where(any_t, -1.0, 1.0))

    # 6. Wait: TEST BENT FUNCTION WITH A *TINY* INFLUENCE ADDED ON *EVERY* COORDINATE?!
    #    Wait: Bent has Inf_i = 1/2 on all coords, NOT tiny!
    #    What about a symmetric function with TINY Inf_i on all coords:
    #    E.g., f(x) = +1 except -1 on {x : |x| <= 1} or {x : |x| == 0 or |x| == n}!
    for n in [6, 8, 10, 12, 14]:
        N = 1 << n
        idx = np.arange(N, dtype=np.uint32)
        pc = np.zeros(N, dtype=np.int32)
        for b in range(n): pc += (idx >> b) & 1
        check(f"Ball1(n={n})", np.where(pc <= 1, -1.0, 1.0))
        check(f"Antipodal(n={n})", np.where((pc == 0) | (pc == n), -1.0, 1.0))
        # Sparse random subset of size k=4, symmetric? Try random subset of size k=2^3 on n=12
        if n == 12:
            for k in [1, 2, 4, 8, 16, 64]:
                f_sp = np.ones(N)
                f_sp[rng.choice(N, size=k, replace=False)] = -1.0
                check(f"RandSparse(n=12,k={k})", f_sp)

if __name__ == "__main__":
    test_overlapping_dnfs()
    test_nonmonotone_and_step_ratios()
