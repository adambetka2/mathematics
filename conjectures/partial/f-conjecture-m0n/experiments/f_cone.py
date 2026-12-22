import numpy as np
from scipy.optimize import linprog

def build_f_inequalities(n):
    m = n // 2
    nvars = m - 1
    def idx(r):
        if r > m:
            r = n - r
        if r <= 1:
            return -1
        return r - 2

    rows = []
    seen = set()
    for a in range(1, n // 4 + 1):
        for b in range(a, (n - a) // 3 + 1):
            for c in range(b, (n - a - b) // 2 + 1):
                d = n - a - b - c
                if d < c:
                    continue
                v = [0] * nvars
                for s in (a + b, a + c, a + d):
                    i = idx(s)
                    if i >= 0: v[i] += 1
                for s in (a, b, c, d):
                    i = idx(s)
                    if i >= 0: v[i] -= 1
                t = tuple(v)
                if any(v) and t not in seen:
                    seen.add(t)
                    rows.append(v)
    return np.array(rows, dtype=float)

def test_restriction_effective(n):
    F = build_f_inequalities(n)
    m = n // 2
    nvars = m - 1
    bounds = [(-1.0, 1.0)] * nvars
    min_b = []
    for k in range(2, m + 1):
        c = np.zeros(nvars)
        c[k - 2] = 1.0
        res = linprog(c, A_ub=-F, b_ub=np.zeros(len(F)), bounds=bounds, method='highs')
        min_b.append((k, res.fun))
    worst_b = min(min_b, key=lambda t: t[1])

    A_eq = np.zeros((1, nvars))
    A_eq[0, 0] = 1.0
    b_eq = np.array([1.0])
    bounds2 = [(0.0, None)] * nvars
    worst_restr = (1e9, None)
    for r in range(3, n - 1):
        r_idx = (r if r <= m else n - r) - 2
        for k in range(2, r):
            k_idx = (k if k <= m else n - k) - 2
            c = np.zeros(nvars)
            c[k_idx] += 1.0
            c[r_idx] -= (k * (k - 1)) / (r * (r - 1))
            res = linprog(c, A_ub=-F, b_ub=np.zeros(len(F)), A_eq=A_eq, b_eq=b_eq, bounds=bounds2, method='highs')
            if res.success and res.fun < worst_restr[0]:
                worst_restr = (res.fun, (r, k, res.x.copy()))
    return worst_b, worst_restr

for n in [6, 8, 10, 12, 15, 20, 25, 30, 44, 45, 74, 75, 76]:
    wb, wr = test_restriction_effective(n)
    print(f"n={n:2d} (dim={n//2-1:2d}): min b_k = {wb[1]:+.6f} (k={wb[0]}) | min restr coeff = {wr[0]:+.6f} at (r={wr[1][0]}, k={wr[1][1]})")
