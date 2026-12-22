import numpy as np
from scipy.optimize import linprog

def build_f_inequalities(n):
    m = n // 2
    nvars = m - 1
    def idx(r):
        if r > m: r = n - r
        return -1 if r <= 1 else r - 2
    rows, seen = [], set()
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
    return np.array(rows, dtype=float)

def check_codim2_stratally_effective(n, x):
    m = n // 2
    def b(r):
        if r > m: r = n - r
        return 0.0 if r <= 1 else x[r - 2]

    worst_margin = 1e9
    worst_case = None
    for a1 in range(2, n - 4):
        for a2 in range(a1, n - a1 - 2):
            s = n - a1 - a2
            if s < 3: continue
            t_lo = max(-b(k) / (k * (k - 1)) for k in range(2, s + 1))
            t_hi = min((b(a1 + k) - ((s - k) / s) * b(a1) - (k / s) * b(a2)) / (k * (s - k)) for k in range(1, s))
            margin = t_hi - t_lo
            if margin < worst_margin:
                worst_margin = margin
                worst_case = (a1, a2, s, t_lo, t_hi)
    return worst_margin, worst_case

def test_codim2_exact(n):
    F = build_f_inequalities(n)
    m = n // 2
    nvars = m - 1
    def idx(r):
        if r > m: r = n - r
        return -1 if r <= 1 else r - 2
    A_eq = np.zeros((1, nvars)); A_eq[0, 0] = 1.0; b_eq = np.array([1.0])
    bounds = [(0.0, None)] * nvars

    worst = (1e9, None)
    for a1 in range(2, n - 4):
        for a2 in range(a1, n - a1 - 2):
            s = n - a1 - a2
            if s < 3: continue
            k1 = s
            for k2 in range(1, s):
                c = np.zeros(nvars)
                i_ak = idx(a1 + k2)
                if i_ak >= 0: c[i_ak] += 1.0 / (k2 * (s - k2))
                i_a1 = idx(a1)
                if i_a1 >= 0: c[i_a1] -= ((s - k2) / s) / (k2 * (s - k2))
                i_a2 = idx(a2)
                if i_a2 >= 0: c[i_a2] -= (k2 / s) / (k2 * (s - k2))
                i_k1 = idx(k1)
                if i_k1 >= 0: c[i_k1] += 1.0 / (k1 * (k1 - 1))
                res = linprog(c, A_ub=-F, b_ub=np.zeros(len(F)), A_eq=A_eq, b_eq=b_eq, bounds=bounds, method='highs')
                if res.success and res.fun < worst[0]:
                    worst = (res.fun, (a1, a2, s, k2, res.x.copy()))
    return worst

for n in [7, 8, 9, 10, 12, 14, 16, 20]:
    val, info = test_codim2_exact(n)
    print(f"n={n:2d}: min codim-2 margin = {val:+.8f} at (a1={info[0]}, a2={info[1]}, s={info[2]}, k2={info[3]})")
