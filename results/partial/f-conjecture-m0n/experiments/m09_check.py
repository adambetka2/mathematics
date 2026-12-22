import numpy as np
from scipy.optimize import linprog

def build_f_ineq_list(n):
    m = n // 2
    nvars = m - 1
    def idx(r):
        if r > m: r = n - r
        return -1 if r <= 1 else r - 2
    rows, labels, seen = [], [], set()
    for a in range(1, n // 4 + 1):
        for b in range(a, (n - a) // 3 + 1):
            for c in range(b, (n - a - b) // 2 + 1):
                d = n - a - b - c
                if d < c: continue
                v = [0] * nvars
                for s in (a+b, a+c, a+d):
                    i = idx(s)
                    if i >= 0: v[i] += 1
                for s in (a, b, c, d):
                    i = idx(s)
                    if i >= 0: v[i] -= 1
                t = tuple(v)
                if any(v) and t not in seen:
                    seen.add(t)
                    rows.append(v)
                    labels.append((a, b, c, d))
    return np.array(rows, dtype=float), labels

def check_codim2_farkas(n, a1, a2, k2):
    F, labels = build_f_ineq_list(n)
    s = n - a1 - a2
    m = n // 2
    nvars = m - 1
    def idx(r):
        if r > m: r = n - r
        return -1 if r <= 1 else r - 2
    c = np.zeros(nvars)
    scale = s * (s - 1) * k2 * (s - k2)
    for r, w in [(a1 + k2, s * (s - 1)), (a1, -(s - k2) * (s - 1)), (a2, -k2 * (s - 1)), (s, k2 * (s - k2))]:
        i = idx(r)
        if i >= 0: c[i] += w
    res = linprog(np.ones(len(F)), A_eq=F.T, b_eq=c, bounds=[(0, None)] * len(F), method='highs')
    if res.success:
        nz = [(labels[i], res.x[i]) for i in range(len(F)) if res.x[i] > 1e-7]
        return True, nz
    return False, None


def build_codim3_keel_basis(s):
    ncls = 4 * s - 1
    def u_idx(k): return k - 2
    def w_idx(p, k): return (s - 1) + (p - 1) * s + (k - 1)

    def psi_vec(p, mode):
        others = [x for x in (1, 2, 3) if x != p]
        q, r = others[0], others[1]
        v = np.zeros(ncls)
        if mode == 'qr':
            for k in range(1, s + 1):
                v[w_idx(p, k)] = 1.0
        elif mode == 'qx':
            for k in range(1, s + 1):
                v[w_idx(q, k)] += k / s
            for k in range(1, s):
                v[w_idx(p, k)] += (s - k) / s
        elif mode == 'rx':
            for k in range(1, s + 1):
                v[w_idx(r, k)] += k / s
            for k in range(1, s):
                v[w_idx(p, k)] += (s - k) / s
        elif mode == 'xy':
            denom = s * (s - 1)
            for k in range(2, s + 1):
                v[u_idx(k)] += k * (k - 1) / denom
                v[w_idx(q, k)] += k * (k - 1) / denom
                v[w_idx(r, k)] += k * (k - 1) / denom
            for k in range(1, s - 1):
                v[w_idx(p, k)] += (s - k) * (s - k - 1) / denom
        return v

    rels = []
    for p in (1, 2, 3):
        v0 = psi_vec(p, 'qr')
        for mode in ('qx', 'rx', 'xy'):
            rels.append(psi_vec(p, mode) - v0)
    R = np.array(rels)
    U, S, Vt = np.linalg.svd(R, full_matrices=False)
    rank = np.sum(S > 1e-10)
    return Vt[:rank], psi_vec

for s in [2, 3, 4, 5]:
    basis, _ = build_codim3_keel_basis(s)
    print(f"Codim-3 Mbar_{{0,{s+3}}}^{{S_{s}}}: ncls={4*s-1}, num_keel_rels={len(basis)}, Pic_dim_upper={(4*s-1)-len(basis)}")

print("\n=== CODIM-2 FARKAS CERTIFICATES ===")
for (n, a1, a2, k2) in [(8, 2, 2, 1), (9, 2, 3, 3), (10, 2, 4, 3), (12, 3, 5, 1), (16, 3, 8, 3)]:
    ok, nz = check_codim2_farkas(n, a1, a2, k2)
    print(f"n={n:2d} (a1={a1}, a2={a2}, s={n-a1-a2}, k2={k2}): Farkas OK={ok}, num_terms={len(nz) if ok else 0}")
    if ok and len(nz) <= 8:
        print("  terms:", [(lbl, round(w, 4)) for lbl, w in nz])
