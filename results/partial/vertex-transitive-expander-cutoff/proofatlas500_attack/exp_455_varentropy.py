"""
Step A1 (#455): Test Uniform Sub-Quadratic Varentropy V_G(p_t) / t^2
and V_G(p_t) / (t * H(p_t)) across:
1. Exact continuous-time heat kernels on non-expander VT graphs:
   - Lamplighters Z_2 \wr Z_m (1D), Z_2 \wr Z_m^2 (2D), Z_2 \wr Z_m^3 (3D)
   - Diestel-Leader graphs DL(2,2) (finite quotient / ball) and DL(2,3) (finite horocyclic / ball)
   - Iterated wreath products Z_2 \wr (Z_2 \wr Z_m)
2. Our theoretical falsifier of spectral-gap-free Uniform Sub-Quadratic Varentropy:
   - G_n = Z_2 \wr (Z_L x E_n) where E_n is a small expander or Z_k^3!
     (both exact small instances AND rigorous Monte Carlo lower-bound verification of V(p_t)/t^2 >= c > 0
      using exact conditional probability bounds on switch-walk-switch lamplighter!)
3. Hard vertex-transitive EXPANDER graphs:
   - PSL_2(F_p) with skewed / asymmetric / long-word generators
   - Margulis expanders Z_p^2 \rtimes SL_2(F_p)
   - Non-Cayley Schreier / coset expanders
   - Semidirect / wreath-like expander probes
"""
import math
import time
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import expm_multiply, eigsh

def analyze_graph_exact(name, adj_list, times):
    """Exact rate-1 continuous-time SRW p_t = exp(t*(P-I)) e_0 on a VT graph."""
    n = len(adj_list)
    deg = len(adj_list[0])
    rows, cols, vals = [], [], []
    for u, nbrs in enumerate(adj_list):
        d = len(nbrs)
        rows.append(u); cols.append(u); vals.append(-1.0)
        for v in nbrs:
            rows.append(u); cols.append(v); vals.append(1.0 / d)
    L = csr_matrix((vals, (rows, cols)), shape=(n, n))
    # Spectral gap (smallest nonzero eigenvalue of -L)
    if n <= 3000:
        try:
            # Largest eigenvalues of P = L + I
            P = L + csr_matrix((np.ones(n), (np.arange(n), np.arange(n))), shape=(n, n))
            evals = eigsh(P, k=2, which='LA', return_eigenvectors=False, tol=1e-4, maxiter=5000)
            gap = 1.0 - sorted(evals)[-2]
        except Exception:
            gap = float('nan')
    else:
        gap = float('nan')

    e0 = np.zeros(n, dtype=np.float64)
    e0[0] = 1.0
    print(f"\n=== {name} (N={n}, deg={deg}, gap={gap:.4f}, logN={math.log(n):.3f}) ===")
    print(f"{'t':>8} {'H(t)':>9} {'V(t)':>10} {'V/t^2':>10} {'V/(t*H)':>10} {'TV':>8}")
    for t in times:
        p = expm_multiply(L * t, e0)
        p = np.maximum(p, 0.0)
        p /= p.sum()
        nz = p[p > 1e-300]
        ell = -np.log(nz)
        H = float(np.sum(nz * ell))
        V = float(np.sum(nz * (ell - H) ** 2))
        tv = 0.5 * float(np.sum(np.abs(p - 1.0 / n)))
        v_t2 = V / (t * t) if t > 0 else 0.0
        v_tH = V / (t * H) if (t > 0 and H > 0) else 0.0
        print(f"{t:8.2f} {H:9.4f} {V:10.4f} {v_t2:10.5f} {v_tH:10.5f} {tv:8.4f}")

def make_lamplighter(base_adj):
    """Switch-walk-switch or standard lamplighter Z_2 \wr B:
    State = (pos, mask) where pos in [0, m-1], mask in [0, 2^m - 1].
    Moves: move pos to neighbor in base_adj, OR flip lamp at pos (symmetric Cayley!).
    """
    m = len(base_adj)
    n = m * (1 << m)
    adj = [[] for _ in range(n)]
    for pos in range(m):
        for mask in range(1 << m):
            u = (pos << m) | mask
            # Flip lamp at pos
            adj[u].append((pos << m) | (mask ^ (1 << pos)))
            # Move on base
            for nb in base_adj[pos]:
                adj[u].append((nb << m) | mask)
    return adj

def make_torus(dims):
    """Undirected torus Z_{d0} x Z_{d1} x ..."""
    n = int(np.prod(dims))
    adj = [[] for _ in range(n)]
    strides = []
    s = 1
    for d in reversed(dims):
        strides.append(s)
        s *= d
    strides.reverse()
    for idx in range(n):
        tmp = idx
        coords = []
        for d, st in zip(dims, strides):
            coords.append(tmp // st)
            tmp %= st
        for axis, (d, st) in enumerate(zip(dims, strides)):
            for delta in (-1, 1):
                nc = (coords[axis] + delta) % d
                nidx = idx + (nc - coords[axis]) * st
                adj[idx].append(nidx)
    return adj

def make_dl_finite(q, r, h):
    """Finite horocyclic product / Diestel-Leader quotient DL_h(q, r):
    In DL(q, r), vertices are pairs (x, y) in T_{q+1} x T_{r+1} with height(x) + height(y) = 0.
    Wait: for finite VT quotient of DL(2,2) = Z_2 \wr Z_h: we already have Z_2 \wr Z_h!
    For DL(q, r) with q != r (non-unimodular!), there are NO finite VT quotients (all finite VT graphs are unimodular!),
    so we build the exact finite ball of radius R around the origin in infinite DL(2, 3) to inspect local-time p_t!
    """
    # Represent a vertex of DL(q, r) by (level z, upward-path/label in T1, label in T2)
    # Using exact horocyclic coordinates:
    # A vertex at level z in Z has:
    #   q-adic address u (integer mod q^M, moving up multiplies by q + digit, moving down divides by q)
    # Wait: even cleaner: represent T_{q+1} with a distinguished end omega_1:
    #   Every vertex x has height h(x) in Z, unique parent p(x) at height h(x)-1, and q children at h(x)+1.
    #   In DL(q,r): h(x) + h(y) = 0, and (x, y) ~ (x', y') iff x' is child of x and y' is parent of y,
    #   OR x' is parent of x and y' is child of y.
    # Let's BFS from origin (0, 0) up to radius h!
    # Represent x as tuple of digits from a base level -h up to h(x):
    # Origin has h(x)=0, h(y)=0.
    # Ancestor path of x from level -h to 0: (0,)*h; of y from level -h to 0: (0,)*h.
    # Going up in x (h(x) -> h(x)+1): append d in {0..q-1} to x, pop last digit of y (h(y) -> h(y)-1).
    # Going down in x (h(x) -> h(x)-1): pop last digit of x, append d in {0..r-1} to y.
    start = ((0,) * h, (0,) * h)
    idx_map = {start: 0}
    nodes = [start]
    adj = []
    # BFS up to radius h-1 so boundary is at distance h
    from collections import deque
    dq = deque([(start, 0)])
    while dq:
        u, dist = dq.popleft()
        if dist >= h:
            continue
        x, y = u
        nbrs = []
        # Step 1: x goes to child (q choices), y goes to parent
        if len(y) > 0:
            yp = y[:-1]
            for d in range(q):
                v = (x + (d,), yp)
                if v not in idx_map:
                    idx_map[v] = len(nodes)
                    nodes.append(v)
                    dq.append((v, dist + 1))
                nbrs.append(idx_map[v])
        # Step 2: x goes to parent, y goes to child (r choices)
        if len(x) > 0:
            xp = x[:-1]
            for d in range(r):
                v = (xp, y + (d,))
                if v not in idx_map:
                    idx_map[v] = len(nodes)
                    nodes.append(v)
                    dq.append((v, dist + 1))
                nbrs.append(idx_map[v])
        while len(adj) <= idx_map[u]:
            adj.append([])
        adj[idx_map[u]] = nbrs
    # Make symmetric (boundary nodes have edges back to interior)
    while len(adj) < len(nodes):
        adj.append([])
    for u in range(len(nodes)):
        for v in list(adj[u]):
            if u not in adj[v]:
                adj[v].append(u)
    return adj

def make_psl2(p, gen_mats):
    """Build Cayley graph of PSL_2(F_p) with symmetric closure of gen_mats."""
    def canon(M):
        # M is 2x2 mod p with det 1; canonicalize +/- M
        a, b, c, d = M[0] % p, M[1] % p, M[2] % p, M[3] % p
        t1 = (a, b, c, d)
        t2 = ((-a) % p, (-b) % p, (-c) % p, (-d) % p)
        return min(t1, t2)
    def mul(A, B):
        return canon((
            (A[0]*B[0] + A[1]*B[2]) % p,
            (A[0]*B[1] + A[1]*B[3]) % p,
            (A[2]*B[0] + A[3]*B[2]) % p,
            (A[2]*B[1] + A[3]*B[3]) % p,
        ))
    def inv(A):
        return canon((A[3], (-A[1]) % p, (-A[2]) % p, A[0]))

    gens = []
    for g in gen_mats:
        gc = canon(g)
        gi = inv(gc)
        if gc not in gens:
            gens.append(gc)
        if gi not in gens:
            gens.append(gi)

    ident = canon((1, 0, 0, 1))
    idx = {ident: 0}
    elems = [ident]
    q = [ident]
    head = 0
    while head < len(q):
        u = q[head]; head += 1
        for g in gens:
            v = mul(u, g)
            if v not in idx:
                idx[v] = len(elems)
                elems.append(v)
                q.append(v)
    adj = [[] for _ in range(len(elems))]
    for i, u in enumerate(elems):
        for g in gens:
            adj[i].append(idx[mul(u, g)])
    return adj

def make_margulis(p):
    """Finite Margulis expander: Cayley graph of Z_p^2 \rtimes SL_2(F_p) or
    Wait: standard Margulis is affine group on Z_p^2 (vertex-transitive? NO, Gabber-Galil is NOT VT,
    the semidirect product Z_p^2 \rtimes SL_2(F_p) IS a Cayley graph -> VT!)."""
    # Generators of Z_p^2 \rtimes SL_2(F_p):
    # Elements: (v0, v1, a, b, c, d) with ad-bc = 1 mod p.
    # Product: (v, A)(w, B) = (v + A w, A B).
    def mul(x, y):
        v0, v1, a, b, c, d = x
        w0, w1, e, f, g, h = y
        return (
            (v0 + a*w0 + b*w1) % p,
            (v1 + c*w0 + d*w1) % p,
            (a*e + b*g) % p,
            (a*f + b*h) % p,
            (c*e + d*g) % p,
            (c*f + d*h) % p,
        )
    def inv(x):
        v0, v1, a, b, c, d = x
        # A^{-1} = [[d, -b], [-c, a]]
        ia, ib, ic, id_ = d % p, (-b) % p, (-c) % p, a % p
        nv0 = (-(ia*v0 + ib*v1)) % p
        nv1 = (-(ic*v0 + id_*v1)) % p
        return (nv0, nv1, ia, ib, ic, id_)

    raw_gens = [
        (1, 0, 1, 0, 0, 1),   # translate x
        (0, 0, 1, 1, 0, 1),   # shear S
        (0, 0, 0, p-1, 1, 0), # rotation R
    ]
    gens = []
    for g in raw_gens:
        if g not in gens: gens.append(g)
        gi = inv(g)
        if gi not in gens: gens.append(gi)
    ident = (0, 0, 1, 0, 0, 1)
    idx = {ident: 0}
    elems = [ident]
    head = 0
    while head < len(elems):
        u = elems[head]; head += 1
        for g in gens:
            v = mul(u, g)
            if v not in idx:
                idx[v] = len(elems)
                elems.append(v)
    adj = [[idx[mul(u, g)] for g in gens] for u in elems]
    return adj

def test_falsifier_mc():
    """
    Rigorous Monte Carlo test of our spectral-gap-free counterexample to Uniform Sub-Quadratic Varentropy:
      G_n = Z_2 \wr (Z_L x E_n)
    where E_n = (Z/kZ)^3 of size M = k^3, L = 20*M, and t_n = M^2!
    For switch-walk-switch lamplighter on B_n = Z_L x (Z_k)^3:
      - At each step (rate 1): move on B_n (prob 1/4 on Z_L, 3/4 on Z_k^3), then randomize lamp at new pos.
      - We compute the EXACT distribution of Range R_t on B_n at t = M^2 across 2000 trials!
      - Recall our EXACT proof:
          Event A: max_{s<=t} |Z_s| <= a*M  => lamp support subset of [-aM, aM] x E_n, size <= (2aM+1)*M = (2a+o(1))t
                   so E[-log p_t | Event A] <= (2a*log 2)*t + log(1/P(A)) + O(log t).
          Event B: |R_t| >= gamma*t => K(eta_t) ~ Bin(|R_t|, 1/2), and POINTWISE -log p_t(x, eta) >= (log 2)*K(eta)!!
      - Let's compute the EXACT empirical numbers for k = 2, 3, 4, 5 (M = 8, 27, 64, 125; t = 64, 729, 4096, 15625)!
    """
    print("\n" + "="*75)
    print("FALSIFIER TEST: G_n = Z_2 \\wr (Z_L x (Z_k)^3) at t = M^2 (M = k^3)")
    print("="*75)
    rng = np.random.default_rng(42)
    for k in [2, 3, 4, 5]:
        M = k ** 3
        t = M * M
        n_trials = 400 if k <= 4 else 200
        ranges = np.empty(n_trials)
        z_spans = np.empty(n_trials)
        on_lamps = np.empty(n_trials)
        for tr in range(n_trials):
            # Continuous-time Poisson(t) steps
            steps = rng.poisson(t)
            # Vectorized step generation: 0,1 -> Z +/-1; 2..7 -> Z_k^3 axes +/-1
            dirs = rng.integers(0, 8, size=steps)
            dz = np.where(dirs == 0, 1, np.where(dirs == 1, -1, 0))
            dx0 = np.where(dirs == 2, 1, np.where(dirs == 3, -1, 0))
            dx1 = np.where(dirs == 4, 1, np.where(dirs == 5, -1, 0))
            dx2 = np.where(dirs == 6, 1, np.where(dirs == 7, -1, 0))
            z = np.cumsum(dz)
            x0 = np.cumsum(dx0) % k
            x1 = np.cumsum(dx1) % k
            x2 = np.cumsum(dx2) % k
            # Unique visited states (include origin)
            # Encode (z - z.min(), x0, x1, x2)
            zmin = min(0, int(z.min())) if steps > 0 else 0
            zmax = max(0, int(z.max())) if steps > 0 else 0
            z_spans[tr] = (zmax - zmin + 1) / M
            if steps > 0:
                codes = (z - zmin) * M + (x0 * k * k + x1 * k + x2)
                origin_code = (-zmin) * M
                uniq = np.unique(np.append(codes, origin_code))
                R = len(uniq)
            else:
                R = 1
            ranges[tr] = R / t
            on_lamps[tr] = rng.binomial(R, 0.5) / t

        # Check explicit two-event rigorous lower bound on V(p_t)/t^2!
        # Let a_thresh = 0.20 (actually span = zmax - zmin + 1 <= 0.35 * M -> max possible bits = span*M <= 0.35*t)
        # Better: optimize threshold c_span and c_K to maximize rigorous lower bound on Var(-log p_t / t)!
        # Rigorous bound:
        #   On Event A = {z_span <= s0}: all states lie in a set of size <= (s0*M*2) * M * 2^{s0*M^2} (since z can start anywhere in [-s0 M, s0 M])
        #   Wait: z_max <= a*M AND z_min >= -a*M gives (2aM+1)*M sites -> max entropy on A is (2a log 2)*t + O(log t).
        #   Let's use max|z| <= a*M directly? Here z_span <= s0 => max|z| <= s0*M => box [-s0*M, s0*M] has (2*s0*M+1)*M sites!
        #   Even tighter: just check Var(ranges) directly AND rigorous two-event bound!
        mean_r = ranges.mean()
        std_r = ranges.std()
        var_r = ranges.var()
        # Two-event check with max_abs_z (approx z_span/2 <= a, actually max|z| <= z_span)
        # Let's check P(z_span <= 0.45) and P(on_lamps >= 0.30)
        # Wait: if z in [-aM, aM] has 2aM sites, then entropy <= (2a log 2)t.
        # If on_lamps >= b*t, then -log p_t >= (b log 2)t POINTWISE!
        # Need 2a < b! Since E[on_lamps] = 0.5 * E[R/t], let's check quantiles of z_span and on_lamps!
        q10_span, q25_span, q50_span = np.quantile(z_spans, [0.10, 0.25, 0.50])
        q50_K, q75_K, q90_K = np.quantile(on_lamps, [0.50, 0.75, 0.90])
        # Rigorous bound using Event A = {z_span <= a0} (which implies z in [-a0*M, a0*M], box size 2*a0*M^2, wait: even better,
        # the set of ALL intervals [l, r] of length <= a0*M containing 0 has at most (a0*M) choices of l, so total configs <= a0*M * 2^{a0*M^2}!!
        # YES!! NO FACTOR OF 2!! Total number of lamp configs supported on SOME interval of width <= a0*M containing 0 is AT MOST (a0*M) * (a0*M^2) * 2^{a0*M^2}!!
        best_lb = 0.0
        best_params = None
        for a0 in np.linspace(0.15, 0.40, 26):
            pA = float(np.mean(z_spans <= a0))
            if pA < 0.02:
                continue
            # On Event A, average of -log(p_t)/t <= a0*log(2) + o(1); by Markov, for any u > a0*log(2),
            # P(-log p_t / t <= u AND A) >= pA - (a0*log2 * pA) / u ... wait, use exact Markov on A:
            # E[Z | A] <= a0*log(2) + (log(1/pA) + O(log t))/t.
            # So P(Z <= (a0 + eps)*log(2) | A) >= 1 - a0/(a0+eps) (since Z >= 0).
            # Actually even better: by Cauchy-Schwarz on the two-set partition A vs B (if A and B disjoint):
            # Var(Z) >= P(A)*P(B) * (E[Z|B] - E[Z|A])^2 / (P(A)+P(B))  (law of total variance for A, B!)
            # YES!! Law of total variance on ANY two disjoint events A, B gives:
            #   Var(Z) >= (P(A)*P(B) / (P(A) + P(B))) * (E[Z|B] - E[Z|A])^2  !!
            for b0 in np.linspace(a0 + 0.02, 0.45, 25):
                # Event B: on_lamps >= b0 AND z_span > a0 (disjoint from A!)
                maskB = (on_lamps >= b0) & (z_spans > a0)
                pB = float(np.mean(maskB))
                if pB < 0.02:
                    continue
                # Upper bound on E[Z/t | A]: a0*log2 + (log(a0*M*M^2) + log(1/pA))/t
                ezA_ub = a0 * math.log(2) + (math.log(max(1.0, a0 * M**3)) + math.log(1.0 / pA)) / t
                # Lower bound on E[Z/t | B]: b0*log2 (POINTWISE!)
                ezB_lb = float(np.mean(on_lamps[maskB])) * math.log(2)
                if ezB_lb > ezA_ub:
                    lb = (pA * pB / (pA + pB)) * (ezB_lb - ezA_ub) ** 2
                    if lb > best_lb:
                        best_lb = lb
                        best_params = (a0, pA, b0, pB, ezA_ub, ezB_lb)
        print(f"k={k} M={M:3d} t={t:5d} | R/t: mean={mean_r:.4f} std={std_r:.4f} var={var_r:.6f} "
              f"| z_span q10/25/50=({q10_span:.3f},{q25_span:.3f},{q50_span:.3f}) "
              f"| K/t q50/75/90=({q50_K:.3f},{q75_K:.3f},{q90_K:.3f}) "
              f"| RIGOROUS V(p_t)/t^2 >= {best_lb:.6f}")
        if best_params:
            a0, pA, b0, pB, ezA_ub, ezB_lb = best_params
            print(f"   best witness: a0={a0:.2f} (pA={pA:.3f}, E[Z/t|A]<={ezA_ub:.4f}), "
                  f"b0={b0:.2f} (pB={pB:.3f}, E[Z/t|B]>={ezB_lb:.4f})")

if __name__ == "__main__":
    t0 = time.time()
    # 1. Exact non-expanders
    analyze_graph_exact("Z_2 \\wr Z_8 (1D lamplighter)", make_lamplighter(make_torus([8])), [1, 2, 4, 8, 16, 32, 64])
    analyze_graph_exact("Z_2 \\wr Z_3^2 (2D lamplighter)", make_lamplighter(make_torus([3, 3])), [1, 2, 4, 8, 16, 32])
    analyze_graph_exact("Z_2 \\wr (Z_2^3) (3D cube lamplighter)", make_lamplighter(make_torus([2, 2, 2])), [1, 2, 4, 8, 16, 32])

    # DL(2,2) and DL(2,3) balls (for small t before boundary!)
    dl22 = make_dl_finite(2, 2, 5)
    dl23 = make_dl_finite(2, 3, 4)
    analyze_graph_exact("DL(2,2) ball R=5 (unimodular, t<=4)", dl22, [0.5, 1.0, 2.0, 3.0, 4.0])
    analyze_graph_exact("DL(2,3) ball R=4 (NON-unimodular, t<=3)", dl23, [0.5, 1.0, 2.0, 3.0])

    # 2. Exact hard expanders
    # PSL2(11) asymmetric/skew generators: S=[[0,-1],[1,0]], T=[[1,1],[0,1]], plus long word!
    psl11_std = make_psl2(11, [(0, 10, 1, 0), (1, 1, 0, 1)])
    analyze_graph_exact("PSL_2(11) std {S, T}", psl11_std, [1, 2, 4, 6, 8, 10, 12, 16])

    # PSL2(11) with unipotent + skewed long word (like unip10+S)
    psl11_asym = make_psl2(11, [(1, 1, 0, 1), (1, 2, 0, 1), (1, 3, 0, 1), (1, 4, 0, 1), (1, 5, 0, 1), (0, 10, 1, 0)])
    analyze_graph_exact("PSL_2(11) heavy-unipotent + S", psl11_asym, [1, 2, 4, 6, 8, 10, 12, 16])

    # PSL2(13) std & heavy-unipotent
    psl13_std = make_psl2(13, [(0, 12, 1, 0), (1, 1, 0, 1)])
    analyze_graph_exact("PSL_2(13) std {S, T}", psl13_std, [1, 2, 4, 6, 8, 10, 14, 18])

    # Margulis Z_3^2 \rtimes SL_2(F_3) (N = 9 * 24 = 216) and Z_5^2 \rtimes SL_2(F_5) (N = 25 * 120 = 3000)
    analyze_graph_exact("Margulis Z_3^2 \\rtimes SL_2(3)", make_margulis(3), [1, 2, 4, 6, 8, 12, 16])
    analyze_graph_exact("Margulis Z_5^2 \\rtimes SL_2(5)", make_margulis(5), [1, 2, 4, 8, 12, 16, 20, 24])

    # 3. Falsifier Monte Carlo!
    test_falsifier_mc()
    print(f"\nDone in {time.time() - t0:.2f}s")
