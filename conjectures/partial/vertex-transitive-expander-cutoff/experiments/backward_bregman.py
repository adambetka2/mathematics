import math
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import expm_multiply, eigsh

def make_psl2(p, gen_mats):
    def canon(M):
        a, b, c, d = M[0] % p, M[1] % p, M[2] % p, M[3] % p
        return min((a, b, c, d), ((-a)%p, (-b)%p, (-c)%p, (-d)%p))
    def mul(A, B):
        return canon(((A[0]*B[0]+A[1]*B[2])%p, (A[0]*B[1]+A[1]*B[3])%p,
                      (A[2]*B[0]+A[3]*B[2])%p, (A[2]*B[1]+A[3]*B[3])%p))
    def inv(A): return canon((A[3], (-A[1])%p, (-A[2])%p, A[0]))
    gens = []
    for g in gen_mats:
        for h in (canon(g), inv(canon(g))):
            if h not in gens: gens.append(h)
    ident = canon((1,0,0,1))
    idx = {ident: 0}; elems = [ident]; head = 0
    while head < len(elems):
        u = elems[head]; head += 1
        for g in gens:
            v = mul(u, g)
            if v not in idx:
                idx[v] = len(elems); elems.append(v)
    return [[idx[mul(u, g)] for g in gens] for u in elems]

def make_aff_sl3_f2():
    def mat_mul(A, B):
        C = [0]*9
        for i in range(3):
            for j in range(3):
                C[3*i+j] = (A[3*i]*B[j] + A[3*i+1]*B[3+j] + A[3*i+2]*B[6+j]) & 1
        return tuple(C)
    def mat_vec(A, v):
        return tuple((A[3*i]*v[0] + A[3*i+1]*v[1] + A[3*i+2]*v[2]) & 1 for i in range(3))
    def mat_inv(A):
        a,b,c,d,e,f,g,h,i = A
        return (
            (e*i ^ f*h), (b*i ^ c*h), (b*f ^ c*e),
            (d*i ^ f*g), (a*i ^ c*g), (a*f ^ c*d),
            (d*h ^ e*g), (a*h ^ b*g), (a*e ^ b*d),
        )
    def mul(x, y):
        v, A = x; w, B = y
        Aw = mat_vec(A, w)
        return ((v[0]^Aw[0], v[1]^Aw[1], v[2]^Aw[2]), mat_mul(A, B))
    def inv(x):
        v, A = x
        Ai = mat_inv(A)
        return (mat_vec(Ai, v), Ai)

    I3 = (1,0,0, 0,1,0, 0,0,1)
    E12 = (1,1,0, 0,1,0, 0,0,1)
    Cyc = (0,1,0, 0,0,1, 1,0,0)
    raw = [((1,0,0), I3), ((0,0,0), E12), ((0,0,0), Cyc)]
    gens = []
    for g in raw:
        for h in (g, inv(g)):
            if h not in gens: gens.append(h)
    ident = ((0,0,0), I3)
    idx = {ident: 0}; elems = [ident]; head = 0
    while head < len(elems):
        u = elems[head]; head += 1
        for g in gens:
            v = mul(u, g)
            if v not in idx:
                idx[v] = len(elems); elems.append(v)
    return [[idx[mul(u, g)] for g in gens] for u in elems]

def verify_bregman_and_backward(name, adj, u=1.0, s=4.0):
    n = len(adj)
    d = len(adj[0])
    P = np.zeros((n, n), dtype=np.float64)
    for x, nbrs in enumerate(adj):
        for y in nbrs:
            P[x, y] += 1.0 / d
    L = P - np.eye(n)
    evals, evecs = np.linalg.eigh(P)
    gap = 1.0 - evals[-2]
    def kernel(t):
        return (evecs * np.exp(t * (evals - 1.0))) @ evecs.T
    Pu = kernel(u)
    Psu = kernel(s - u)
    Ps = kernel(s)
    Pu = np.maximum(Pu, 1e-300)
    Psu = np.maximum(Psu, 1e-300)
    Ps = np.maximum(Ps, 1e-300)

    def H_prime(p_row):
        val = 0.0
        for x, nbrs in enumerate(adj):
            px = p_row[x]
            for y in nbrs:
                py = p_row[y]
                val += (1.0 / d) * py * math.log(py / px)
        return val

    Hpu = H_prime(Pu[0])
    Hps = H_prime(Ps[0])
    lhs = Hpu - Hps

    rhs = 0.0
    hellinger = 0.0
    ps0 = Ps[0]
    p_z = Psu[0]
    for x, nbrs in enumerate(adj):
        for y in nbrs:
            rs = ps0[y] / ps0[x]
            ru = Pu[:, y] / Pu[:, x]
            weights = p_z * Pu[:, x]
            d_psi = ru * np.log(ru / rs) - ru + rs
            rhs += (1.0 / d) * float(np.sum(weights * d_psi))
            hellinger += (1.0 / d) * float(np.sum(weights * (np.sqrt(ru) - np.sqrt(rs)) ** 2))

    ell_s = -np.log(ps0)
    Hs = float(np.sum(ps0 * ell_s))
    Vs = float(np.sum(ps0 * (ell_s - Hs) ** 2))
    grid = np.linspace(0.02, s, 80)
    fishers = []
    for r in grid:
        pr = np.maximum((evecs * np.exp(r * (evals - 1.0))) @ evecs[0], 1e-300)
        el = -np.log(pr)
        fval = 0.0
        for x, nbrs in enumerate(adj):
            for y in nbrs:
                fval += (1.0 / d) * pr[x] * (el[y] - el[x]) ** 2
        fishers.append(fval)
    int_fisher = float(np.trapezoid(fishers, grid))
    print(f"{name:32s} (N={n:4d}, d={d:2d}, gap={gap:.4f}) | "
          f"Bregman err={abs(lhs-rhs):.2e} (H'(u)-H'(s)={lhs:.5f}, Hell={hellinger:.5f}) | "
          f"V({s})={Vs:.4f}, int_2E={int_fisher:.4f}")

if __name__ == "__main__":
    psl7 = make_psl2(7, [(0, 6, 1, 0), (1, 1, 0, 1)])
    psl11_asym = make_psl2(11, [(1,1,0,1),(1,2,0,1),(1,3,0,1),(1,4,0,1),(1,5,0,1),(0,10,1,0)])
    aff_sl3 = make_aff_sl3_f2()

    verify_bregman_and_backward("PSL2(7) std", psl7, u=1.0, s=4.0)
    verify_bregman_and_backward("PSL2(11) heavy-unip+S", psl11_asym, u=1.0, s=6.0)
    verify_bregman_and_backward("F_2^3 \\rtimes SL_3(F_2)", aff_sl3, u=1.0, s=6.0)

    n = len(aff_sl3); d = len(aff_sl3[0])
    rows, cols, vals = [], [], []
    for u_i, nbrs in enumerate(aff_sl3):
        rows.append(u_i); cols.append(u_i); vals.append(-1.0)
        for v in nbrs:
            rows.append(u_i); cols.append(v); vals.append(1.0 / d)
    L = csr_matrix((vals, (rows, cols)), shape=(n, n))
    e0 = np.zeros(n); e0[0] = 1.0
    print(f"\n=== F_2^3 \\rtimes SL_3(F_2) profile (N={n}, deg={d}, logN={math.log(n):.3f}) ===")
    for t in [1, 2, 4, 6, 8, 10, 14, 18]:
        p = np.maximum(expm_multiply(L * t, e0), 0.0); p /= p.sum()
        nz = p[p > 1e-300]; ell = -np.log(nz)
        H = float(np.sum(nz * ell)); V = float(np.sum(nz * (ell - H)**2))
        tv = 0.5 * float(np.sum(np.abs(p - 1.0/n)))
        print(f"  t={t:4.1f}: H={H:.4f}, V={V:.4f}, V/t^2={V/(t*t):.5f}, TV={tv:.4f}")
