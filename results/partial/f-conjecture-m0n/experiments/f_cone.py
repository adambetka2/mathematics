import numpy as np
from scipy.optimize import linprog

def build_f_inequalities(n):
    """
    Build the exact S_n-symmetric F-nef inequalities on Mbar_{0,n}.
    Variables: b_2, b_3, ..., b_m where m = n // 2 (num_vars = m - 1).
    Convention: b_1 = 0, b_r = b_{n-r}.
    For every partition a + b + c + d = n (1 <= a <= b <= c <= d):
      b_{a+b} + b_{a+c} + b_{a+d} - b_a - b_b - b_c - b_d >= 0.
    Returns A_ub, where A_ub @ x <= 0 represents - (D . F) <= 0.
    """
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
    # Also note: F-nef implies b_k >= 0? Let's NOT add b_k >= 0; let's TEST if F-ineq alone implies it!
    return np.array(rows, dtype=float)

def test_restriction_effective(n):
    """
    Test whether every S_n-symmetric F-nef divisor on Mbar_{0,n} has:
      (1) b_k >= 0 for all k
      (2) On every boundary divisor Delta_r (3 <= r <= n-2), the restricted divisor
          D_1 = sum_{k=2}^{r-1} (b_k - b_r * k*(k-1)/(r*(r-1))) B_k^{(r+1)}
          has all coefficients >= 0!
      (3) Wait: what about the EXACT Kapranov / Gibney psi-formula on Delta_r (with non-symmetric weights)
          or iterated restrictions to deeper boundary strata?!
    """
    F = build_f_inequalities(n) # F @ x >= 0
    m = n // 2
    nvars = m - 1
    # Normalize sum(x) = 1 (or b_2 = 1 since b_2 > 0 for any nonzero F-nef? Let's normalize sum(x) = 1 with F @ x >= 0)
    # Wait: check if F @ x >= 0 implies b_k >= 0 first with sum(b_k) = 1? Better: bound -1 <= x_i <= 1 and minimize objective!
    bounds = [(-1.0, 1.0)] * nvars
    # Add sum(x) == 1? No, just normalize b_2 == 1 (first verify b_2 >= 0!)
    # First test min(b_k) subject to F @ x >= 0, -1 <= x <= 1
    min_b = []
    for k in range(2, m + 1):
        c = np.zeros(nvars)
        c[k - 2] = 1.0
        res = linprog(c, A_ub=-F, b_ub=np.zeros(len(F)), bounds=bounds, method='highs')
        min_b.append((k, res.fun))
    worst_b = min(min_b, key=lambda t: t[1])

    # Now normalize b_2 = 1 and test min of b_k - b_r * k(k-1)/(r(r-1)) for all 3 <= r <= n-2, 2 <= k <= r-1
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
