import math
import time
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import expm_multiply, eigsh

def analyze_graph_exact(name, adj_list, times):
    n = len(adj_list)
    deg = len(adj_list[0])
    rows, cols, vals = [], [], []
    for u, nbrs in enumerate(adj_list):
        d = len(nbrs)
        rows.append(u); cols.append(u); vals.append(-1.0)
        for v in nbrs:
            rows.append(u); cols.append(v); vals.append(1.0 / d)
    L = csr_matrix((vals, (rows, cols)), shape=(n, n))
    if n <= 3000:
        try:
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
    m = len(base_adj)
    n = m * (1 << m)
    adj = [[] for _ in range(n)]
    for pos in range(m):
        for mask in range(1 << m):
            u = (pos << m) | mask
            adj[u].append((pos << m) | (mask ^ (1 << pos)))
            for nb in base_adj[pos]:
                adj[u].append((nb << m) | mask)
    return adj

def make_torus(dims):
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
    start = ((0,) * h, (0,) * h)
    idx_map = {start: 0}
    nodes = [start]
    adj = []
    from collections import deque
    dq = deque([(start, 0)])
    while dq:
        u, dist = dq.popleft()
        if dist >= h:
            continue
        x, y = u
        nbrs = []
        if len(y) > 0:
            yp = y[:-1]
            for d in range(q):
                v = (x + (d,), yp)
                if v not in idx_map:
                    idx_map[v] = len(nodes)
                    nodes.append(v)
                    dq.append((v, dist + 1))
                nbrs.append(idx_map[v])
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
    while len(adj) < len(nodes):
        adj.append([])
    for u in range(len(nodes)):
        for v in list(adj[u]):
            if u not in adj[v]:
                adj[v].append(u)
    return adj

def make_psl2(p, gen_mats):
    def canon(M):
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
        ia, ib, ic, id_ = d % p, (-b) % p, (-c) % p, a % p
        nv0 = (-(ia*v0 + ib*v1)) % p
        nv1 = (-(ic*v0 + id_*v1)) % p
        return (nv0, nv1, ia, ib, ic, id_)

    raw_gens = [
        (1, 0, 1, 0, 0, 1),
        (0, 0, 1, 1, 0, 1),
        (0, 0, 0, p-1, 1, 0),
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
            steps = rng.poisson(t)
            dirs = rng.integers(0, 8, size=steps)
            dz = np.where(dirs == 0, 1, np.where(dirs == 1, -1, 0))
            dx0 = np.where(dirs == 2, 1, np.where(dirs == 3, -1, 0))
            dx1 = np.where(dirs == 4, 1, np.where(dirs == 5, -1, 0))
            dx2 = np.where(dirs == 6, 1, np.where(dirs == 7, -1, 0))
            z = np.cumsum(dz)
            x0 = np.cumsum(dx0) % k
            x1 = np.cumsum(dx1) % k
            x2 = np.cumsum(dx2) % k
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

        mean_r = ranges.mean()
        std_r = ranges.std()
        var_r = ranges.var()
        q10_span, q25_span, q50_span = np.quantile(z_spans, [0.10, 0.25, 0.50])
        q50_K, q75_K, q90_K = np.quantile(on_lamps, [0.50, 0.75, 0.90])
        best_lb = 0.0
        best_params = None
        for a0 in np.linspace(0.15, 0.40, 26):
            pA = float(np.mean(z_spans <= a0))
            if pA < 0.02:
                continue
            for b0 in np.linspace(a0 + 0.02, 0.45, 25):
                maskB = (on_lamps >= b0) & (z_spans > a0)
                pB = float(np.mean(maskB))
                if pB < 0.02:
                    continue
                ezA_ub = a0 * math.log(2) + (math.log(max(1.0, a0 * M**3)) + math.log(1.0 / pA)) / t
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
    analyze_graph_exact("Z_2 \\wr Z_8 (1D lamplighter)", make_lamplighter(make_torus([8])), [1, 2, 4, 8, 16, 32, 64])
    analyze_graph_exact("Z_2 \\wr Z_3^2 (2D lamplighter)", make_lamplighter(make_torus([3, 3])), [1, 2, 4, 8, 16, 32])
    analyze_graph_exact("Z_2 \\wr (Z_2^3) (3D cube lamplighter)", make_lamplighter(make_torus([2, 2, 2])), [1, 2, 4, 8, 16, 32])

    dl22 = make_dl_finite(2, 2, 5)
    dl23 = make_dl_finite(2, 3, 4)
    analyze_graph_exact("DL(2,2) ball R=5 (unimodular, t<=4)", dl22, [0.5, 1.0, 2.0, 3.0, 4.0])
    analyze_graph_exact("DL(2,3) ball R=4 (NON-unimodular, t<=3)", dl23, [0.5, 1.0, 2.0, 3.0])

    psl11_std = make_psl2(11, [(0, 10, 1, 0), (1, 1, 0, 1)])
    analyze_graph_exact("PSL_2(11) std {S, T}", psl11_std, [1, 2, 4, 6, 8, 10, 12, 16])

    psl11_asym = make_psl2(11, [(1, 1, 0, 1), (1, 2, 0, 1), (1, 3, 0, 1), (1, 4, 0, 1), (1, 5, 0, 1), (0, 10, 1, 0)])
    analyze_graph_exact("PSL_2(11) heavy-unipotent + S", psl11_asym, [1, 2, 4, 6, 8, 10, 12, 16])

    psl13_std = make_psl2(13, [(0, 12, 1, 0), (1, 1, 0, 1)])
    analyze_graph_exact("PSL_2(13) std {S, T}", psl13_std, [1, 2, 4, 6, 8, 10, 14, 18])

    analyze_graph_exact("Margulis Z_3^2 \\rtimes SL_2(3)", make_margulis(3), [1, 2, 4, 6, 8, 12, 16])
    analyze_graph_exact("Margulis Z_5^2 \\rtimes SL_2(5)", make_margulis(5), [1, 2, 4, 8, 12, 16, 20, 24])

    test_falsifier_mc()
    print(f"\nDone in {time.time() - t0:.2f}s")
