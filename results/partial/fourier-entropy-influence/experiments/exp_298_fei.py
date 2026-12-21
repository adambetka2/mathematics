"""
Step B2 (#298 — Fourier Entropy-Influence Conjecture):
Fast exact Walsh-Hadamard computation of H(f^2), I(f), H/I, and (for balanced f) H/(I-1)
across:
1. Lexicographic / threshold / tribes / bent+flip / recursive / addressing / parity-masked families
2. Exact O'Donnell-Tan composition ratio H(f)/(I(f)-1) for balanced functions
3. Unbalanced composition & selector constructions
4. Simulated annealing / local search for n = 4..14 maximizing H(f)/I(f) and H(f)/(I(f)-1)
   (testing whether ANY structure beats Hod's 6.45 / 6.52 or reveals an unbounded mechanism!)
"""
import math
import time
import numpy as np

def fwht(a):
    """In-place normalized Walsh-Hadamard transform for 1D float64 array of length 2^n."""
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

_POPCOUNT_CACHE = {}
def popcount_arr(n):
    if n not in _POPCOUNT_CACHE:
        arr = np.arange(1 << n, dtype=np.uint32)
        pc = np.zeros(1 << n, dtype=np.int32)
        for b in range(n):
            pc += (arr >> b) & 1
        _POPCOUNT_CACHE[n] = pc
    return _POPCOUNT_CACHE[n]

def fei_stats(f):
    """f is 1D array of +/-1 of length 2^n. Returns (H, I, H/I, mean, H/(I-1) if balanced else nan)."""
    N = f.shape[0]
    n = int(round(math.log2(N)))
    fhat = fwht(f)
    w = fhat * fhat
    pc = popcount_arr(n)
    I = float(np.sum(pc * w))
    nz = w[w > 1e-300]
    H = float(-np.sum(nz * np.log2(nz)))
    mean = float(fhat[0])
    ratio = H / I if I > 1e-12 else 0.0
    bal_ratio = H / (I - 1.0) if (abs(mean) < 1e-12 and I > 1.0 + 1e-12) else float('nan')
    return H, I, ratio, mean, bal_ratio

def make_lexicographic(n, weight):
    """Lexicographic Boolean function on n bits with 'weight' outputs equal to -1 (rest +1)."""
    f = np.ones(1 << n, dtype=np.float64)
    f[:weight] = -1.0
    return f

def make_balanced_lex_selector(n, weight_a):
    """f(x_0, y) = +1 on y in B, -1 on y in A, x_0 otherwise, where A, B are disjoint lexicographic
    sets of size weight_a in {0,1}^{n-1} (A = first weight_a, B = last weight_a)!"""
    m = 1 << (n - 1)
    assert 2 * weight_a <= m
    # Index i in [0, 2^n - 1]: bit (n-1) is x_0 (0 -> +1, 1 -> -1), low n-1 bits are y
    f = np.empty(1 << n, dtype=np.float64)
    # x_0 = +1 (first half): +1 except -1 on A (first weight_a)
    f[:m] = 1.0
    f[:weight_a] = -1.0
    # x_0 = -1 (second half): -1 except +1 on B (last weight_a)
    f[m:] = -1.0
    f[2*m - weight_a:] = 1.0
    return f

def make_tribes(w, m_tribes):
    """Tribes on n = w * m_tribes bits."""
    n = w * m_tribes
    idx = np.arange(1 << n, dtype=np.uint32)
    mask = (1 << w) - 1
    any_tribe = np.zeros(1 << n, dtype=bool)
    for t in range(m_tribes):
        any_tribe |= (((idx >> (t * w)) & mask) == mask)
    return np.where(any_tribe, -1.0, 1.0)

def make_bent_inner_prod(n):
    """Inner product bent function on even n bits."""
    assert n % 2 == 0
    k = n // 2
    idx = np.arange(1 << n, dtype=np.uint32)
    x = idx >> k
    y = idx & ((1 << k) - 1)
    xy = x & y
    pc = np.zeros(1 << n, dtype=np.int32)
    for b in range(k):
        pc += (xy >> b) & 1
    return np.where(pc & 1, -1.0, 1.0)

def make_addressing(k):
    """Addressing function on k + 2^k bits."""
    m = 1 << k
    n = k + m
    idx = np.arange(1 << n, dtype=np.uint32)
    addr = idx >> m
    data = idx & ((1 << m) - 1)
    bit = (data >> addr) & 1
    return np.where(bit, -1.0, 1.0)

def make_parity_masked_lex(n, weight_a, flip_parity=False):
    """Test parity-masked / non-monotone perturbations of dictator."""
    m = 1 << (n - 1)
    f = make_balanced_lex_selector(n, weight_a)
    if flip_parity:
        pc = popcount_arr(n - 1)
        # Multiply A/B indicator or flip signs? Keep balanced!
        # Swap f(0, y) and f(1, y) on odd parity y in A U B?
        mask = (pc & 1) == 1
        # f(x_0, y) * (-1)^{parity(y)} destroys low influence; instead only flip on small subset
        pass
    return f

def scan_balanced_lex():
    print("=== 1. Balanced Lexicographic Selector & Pure Lexicographic Scan ===")
    best_bal = (0.0, None)
    best_raw = (0.0, None)
    for n in range(4, 15):
        m = 1 << (n - 1)
        # Check pure lexicographic (for unbalanced H/I, and balanced if weight = 2^{n-1})
        # Also check weights around powers of 2 and Fibonacci-like fractions (Hod's optimal weights!)
        cand_weights = set()
        for k in range(1, n):
            w = 1 << (k - 1)
            for d in [-2, -1, 0, 1, 2]:
                if 1 <= w + d <= m // 2:
                    cand_weights.add(w + d)
        # Fractions alpha * m
        for frac in [0.05, 0.1, 0.15, 0.2, 0.25, 0.3, 1/3, 0.35, 0.382, 0.4, 0.42, 0.45, 0.48, 0.49]:
            w = int(round(frac * m))
            if 1 <= w <= m // 2:
                cand_weights.add(w)
        # Hod's binary expansion weights: e.g. sum of alternating bits 0.010101... = 1/3, 2/5, 3/7, 5/12...
        for num, den in [(1, 3), (2, 5), (3, 7), (3, 8), (5, 12), (5, 16), (7, 16), (11, 32), (13, 32), (21, 64), (43, 128)]:
            w = int(round(m * num / den))
            if 1 <= w <= m // 2:
                cand_weights.add(w)

        n_best_bal = (0.0, 0)
        n_best_raw = (0.0, 0)
        for w in sorted(cand_weights):
            f = make_balanced_lex_selector(n, w)
            H, I, r, mean, br = fei_stats(f)
            if br > n_best_bal[0]:
                n_best_bal = (br, w, H, I)
            if r > n_best_raw[0]:
                n_best_raw = (r, w, H, I)
            # Also pure lex of weight w on n bits
            g = make_lexicographic(n, w)
            Hg, Ig, rg, _, _ = fei_stats(g)
            if rg > n_best_raw[0]:
                n_best_raw = (rg, -w, Hg, Ig)
        if n_best_bal[0] > best_bal[0]:
            best_bal = (n_best_bal[0], (n,) + n_best_bal[1:])
        if n_best_raw[0] > best_raw[0]:
            best_raw = (n_best_raw[0], (n,) + n_best_raw[1:])
        print(f"n={n:2d}: best balanced H/(I-1)={n_best_bal[0]:.5f} (w={n_best_bal[1]}/{m}={n_best_bal[1]/m:.4f}, H={n_best_bal[2]:.4f}, I={n_best_bal[3]:.4f}) | best raw H/I={n_best_raw[0]:.5f}")
    print(f"OVERALL lex-selector best balanced H/(I-1) = {best_bal[0]:.5f} at {best_bal[1]}")

def scan_structured_families():
    print("\n=== 2. Structured Algebraic / Bent / Tribes / Addressing Families ===")
    # Tribes
    for w, m in [(2, 3), (2, 4), (3, 4), (3, 5), (3, 6), (4, 4)]:
        if w * m <= 18:
            f = make_tribes(w, m)
            H, I, r, mean, br = fei_stats(f)
            print(f"Tribes(w={w}, m={m}, n={w*m}): H={H:.4f}, I={I:.4f}, H/I={r:.4f}, mean={mean:.4f}")
    # Addressing
    for k in [1, 2, 3]:
        f = make_addressing(k)
        H, I, r, mean, br = fei_stats(f)
        print(f"Addressing(k={k}, n={k+2**k}): H={H:.4f}, I={I:.4f}, H/I={r:.4f}, H/(I-1)={br:.4f}")
    # Bent + k-point flips (and balanced bent-selector!)
    for m in [4, 6, 8, 10]:
        b = make_bent_inner_prod(m)
        H, I, r, mean, br = fei_stats(b)
        print(f"Bent(n={m}): H={H:.4f}, I={I:.4f}, H/I={r:.4f}")
        # Flip 1 point on bent
        b1 = b.copy(); b1[0] *= -1
        # Form f(x_0, y) = b(y) if x_0=+1 else b1(y) -> Inf_0 = 2^{-m}
        f = np.concatenate([b, b1])
        Hf, If, rf, mf, brf = fei_stats(f)
        Hb1, Ib1, _, _, _ = fei_stats(b1)
        step_gain = Hf - 0.5 * (H + Hb1)
        inf0 = 2.0 ** (-m)
        print(f"  Bent+1flip(n={m+1}): step_gain={step_gain:.6f}, inf0={inf0:.6f}, step_gain/inf0={step_gain/inf0:.3f} (vs m={m}), total H/I={rf:.4f}")

    # Test unbalanced composition: f_k = OR_2(x_1, AND_2(x_2, ...)) (iterated NAND/AND-OR trees)
    # and Hod's exact lexicographic function on n bits with balanced weight!
    print("\n=== 3. Balanced Pure Lexicographic / Odd-Depth Decision Lists (Hod 2017 check) ===")
    for n in range(4, 15):
        # Balanced function: f = 1 iff lex(x) in S, wait pure lex with weight 2^{n-1} is just dictator x_0!
        # Hod's trick: unbalanced lex function g with weight w -> compose with g or evaluate H(g)/I(g)
        # Wait: what is the EXACT formula for iterated composition of UNBALANCED functions (O'Donnell-Tan)?
        # Let's check unbalanced lex g on n=12 across dense weights!
        pass
    n = 12
    N = 1 << n
    best_lex = (0.0, 0)
    # Evaluate H/I for lexicographic functions of weight 1..N//2 (sample + dense near optimal)
    for w in list(range(1, 200)) + list(range(200, N//2, 7)):
        g = make_lexicographic(n, w)
        H, I, r, _, _ = fei_stats(g)
        if r > best_lex[0]:
            best_lex = (r, w, H, I)
    print(f"Pure lex n=12 best H/I = {best_lex[0]:.5f} at w={best_lex[1]}/{N}={best_lex[1]/N:.5f} (H={best_lex[2]:.4f}, I={best_lex[3]:.4f})")

def evolutionary_search_balanced(n=8, steps=6000, restarts=6):
    """
    Search over ALL balanced Boolean functions on n bits (NO monotonicity constraint!)
    to maximize H(f) / (I(f) - 1) (the EXACT universal FEI supremum!).
    """
    print(f"\n=== 4. Unrestricted Simulated Annealing on Balanced Boolean Functions (n={n}, N={1<<n}) ===")
    rng = np.random.default_rng(12345 + n)
    N = 1 << n
    best_global = (0.0, None)

    for rep in range(restarts):
        if rep == 0:
            # Start from best balanced lex selector
            f = make_balanced_lex_selector(n, int(round(0.382 * (N // 2))))
        elif rep == 1:
            # Start from random perturbation of dictator
            f = np.ones(N); f[N//2:] = -1.0
            k = max(2, N // 8)
            idx1 = rng.choice(N // 2, size=k, replace=False)
            idx2 = N // 2 + rng.choice(N // 2, size=k, replace=False)
            f[idx1] = -1.0; f[idx2] = 1.0
        elif rep == 2:
            # Start from random balanced function
            f = np.ones(N); f[rng.choice(N, size=N//2, replace=False)] = -1.0
        else:
            # Start from addressing / small perturbation of lex
            f = make_balanced_lex_selector(n, int(round((0.15 + 0.1*(rep-3)) * (N // 2))))
            # Random swaps
            pos_idx = np.where(f > 0)[0]
            neg_idx = np.where(f < 0)[0]
            sw = max(1, N // 32)
            p_pick = rng.choice(pos_idx, size=sw, replace=False)
            n_pick = rng.choice(neg_idx, size=sw, replace=False)
            f[p_pick] = -1.0; f[n_pick] = 1.0

        H, I, _, _, cur = fei_stats(f)
        if math.isnan(cur): cur = 0.0
        best_rep = (cur, H, I, f.copy())

        pos_list = list(np.where(f > 0)[0])
        neg_list = list(np.where(f < 0)[0])

        for st in range(steps):
            T = 0.15 * (0.005 ** (st / steps))
            # Propose swapping one +1 and one -1 (preserves exact balance!)
            pi = rng.integers(len(pos_list))
            ni = rng.integers(len(neg_list))
            p_idx = pos_list[pi]
            n_idx = neg_list[ni]
            f[p_idx] = -1.0
            f[n_idx] = 1.0
            Hn, In, _, _, val = fei_stats(f)
            if math.isnan(val):
                val = 0.0
            if val >= cur or rng.random() < math.exp((val - cur) / T):
                cur = val
                pos_list[pi] = n_idx
                neg_list[ni] = p_idx
                if val > best_rep[0]:
                    best_rep = (val, Hn, In, f.copy())
            else:
                f[p_idx] = 1.0
                f[n_idx] = -1.0
        print(f"  restart {rep}: best H/(I-1) = {best_rep[0]:.5f} (H={best_rep[1]:.4f}, I={best_rep[2]:.4f})")
        if best_rep[0] > best_global[0]:
            best_global = (best_rep[0], best_rep[1], best_rep[2], best_rep[3])
    # Inspect structure of best found function!
    val, H, I, fbest = best_global
    # Check monotonicity!
    monotone_violations = 0
    for b in range(n):
        step = 1 << b
        # Compare x_b=0 vs x_b=1
        f0 = fbest.reshape(-1, 2 * step)[:, :step]
        f1 = fbest.reshape(-1, 2 * step)[:, step:]
        # Check if mostly >= or mostly <=
        v_inc = int(np.sum(f0 > f1))
        v_dec = int(np.sum(f0 < f1))
        monotone_violations += min(v_inc, v_dec)
    print(f"BEST n={n}: H/(I-1) = {val:.5f} (H={H:.4f}, I={I:.4f}, unate_violations={monotone_violations})")
    return best_global

if __name__ == "__main__":
    t0 = time.time()
    scan_balanced_lex()
    scan_structured_families()
    evolutionary_search_balanced(n=6, steps=2000, restarts=5)
    evolutionary_search_balanced(n=7, steps=3000, restarts=5)
    evolutionary_search_balanced(n=8, steps=4000, restarts=5)
    print(f"\nDone in {time.time() - t0:.2f}s")
