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
    """
    Given an S_n-symmetric F-nef vector x = (b_2, ..., b_m) on Mbar_{0,n},
    check ALL codimension-2 strata with 2 weighted legs (a1, a2 >= 2) and s = n - a1 - a2 >= 3
    unweighted legs (so t = s + 2 >= 5):
    Can D|_V be written as a non-negative combination of U_k (2<=k<=s) and W_k (1<=k<=s-1)
    by choosing real parameters alpha, beta for psi_{p1}, psi_{p2}?
    Wait: there is ALSO a single relation between U_k and W_k when s >= 2:
      sum_{k=2}^s (k*(k-1)/(s*(s-1))) U_k + sum_{k=1}^{s-1} ((s-k)*(s-k-1)/(s*(s-1)) - (s-k)/s) W_k = 0
      which is ALREADY captured by alpha! And for beta:
      sum_{k=2}^s (k*(k-1)/(s*(s-1))) U_k + sum_{k=1}^{s-1} (k*(k-1)/(s*(s-1)) - k/s) W_k = 0!
    Wait: are there OTHER S_s-invariant Keel relations on Mbar_{0, s+2}?
    Check dimension:
      Number of S_s-invariant boundary classes: (s - 1) of U_k (k=2..s) + (s - 1) of W_k (k=1..s-1) = 2s - 2.
      Wait: dim Pic(Mbar_{0, s+2})^{S_s}:
        By Kapranov blow-up of P^{s-1} at (s+1) points, fixing p1, p2 and permuting s points:
        Wait: fixing p1, blowing up s+1 points (p2 and {1..s}):
        Invariant classes: H, E_{p2}, sum E_i, plus invariant flats of size k (2<=k<=s-2) with/without p2:
        - H (1)
        - E_{p2} (1)
        - sum_{i} E_i (1)
        - flats of size k not containing p2: k = 2..s-2 -> (s-3) classes (for s>=3)
        - flats of size k containing p2 (so p2 + k-1 unweighted): k = 2..s-2 -> (s-3) classes
        Total dim = 3 + 2*(s-3) = 2s - 3! (for s=3: 3; for s=4: 5; for s=5: 7!)
      WAIT A SECOND! 2s - 2 boundary classes minus dim (2s - 3) = ONLY 1 RELATION?!
      Check s = 3 (Mbar_{0,5} with S_3 symmetry):
        U_2 (3 divs), U_3 (1 div), W_1 (3 divs), W_2 (3 divs) -> 4 classes!
        dim Pic(Mbar_{0,5})^{S_3}: P^2 blown up at 4 points (p2 + 3 symmetric): H, E_{p2}, E_1+E_2+E_3 -> dim = 3!
        4 - 3 = 1 relation!
        Wait: check our two relations at s = 3!
        Rel 1 (alpha): (1/3) U_2 + U_3 + (1/3 - 2/3) W_1 + (0 - 1/3) W_2 = (1/3) U_2 + U_3 - (1/3) W_1 - (1/3) W_2 = 0!
        Rel 2 (beta):  (1/3) U_2 + U_3 + (0 - 1/3) W_1 + (1/3 - 2/3) W_2 = (1/3) U_2 + U_3 - (1/3) W_1 - (1/3) W_2 = 0!
        THEY ARE IDENTICAL!!
      CHECK FOR GENERAL s!
        (s-k)(s-k-1)/(s(s-1)) - (s-k)/s = (s-k)[(s-k-1) - (s-1)] / (s(s-1)) = -k(s-k) / (s(s-1))!
        k(k-1)/(s(s-1)) - k/s = k[(k-1) - (s-1)] / (s(s-1)) = -k(s-k) / (s(s-1))!
        OMG!! THE SINGLE S_s-INVARIANT KEEL RELATION ON Mbar_{0, s+2} IS EXACTLY:
          R: sum_{k=2}^s k(k-1) U_k - sum_{k=1}^{s-1} k(s-k) W_k = 0 !!
        Let's double check! Adding t * R to D|_V (starting from alpha=beta=1):
          U_k coeff(t) = b_k + t * k*(k-1) >= 0   (for k = 2..s)
          W_k coeff(t) = b_{a1+k} - ((s-k)/s)*b_{a1} - (k/s)*b_{a2} - t * k*(s-k) >= 0  (for k = 1..s-1)
        SO D|_V IS EFFECTIVE BOUNDARY IFF:
          max_{2<=k<=s} (- b_k / (k*(k-1))) <= min_{1<=k<=s-1} ( (b_{a1+k} - ((s-k)/s)*b_{a1} - (k/s)*b_{a2}) / (k*(s-k)) ) !!
    """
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
            # Lower bound on t from U_k >= 0: t >= -b_k / (k*(k-1))
            t_lo = max(-b(k) / (k * (k - 1)) for k in range(2, s + 1))
            # Upper bound on t from W_k >= 0: t <= (b(a1+k) - ((s-k)/s)*b(a1) - (k/s)*b(a2)) / (k*(s-k))
            t_hi = min((b(a1 + k) - ((s - k) / s) * b(a1) - (k / s) * b(a2)) / (k * (s - k)) for k in range(1, s))
            margin = t_hi - t_lo
            if margin < worst_margin:
                worst_margin = margin
                worst_case = (a1, a2, s, t_lo, t_hi)
    return worst_margin, worst_case

# EXACT LP test over the ENTIRE S_n-symmetric F-cone:
# Can t_hi - t_lo EVER be negative for ANY S_n-symmetric F-nef divisor?!
# Notice t_hi >= t_lo iff for EVERY pair (k1 in 2..s, k2 in 1..s-1):
#   (b(a1+k2) - ((s-k2)/s)*b(a1) - (k2/s)*b(a2)) / (k2*(s-k2)) + b(k1) / (k1*(k1-1)) >= 0 !!
# That's a LINEAR FUNCTIONAL of b! We can minimize it EXACTLY over the F-cone!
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
    # Test all (a1, a2, k1, k2) or sample? For n <= 20, test ALL!
    for a1 in range(2, n - 4):
        for a2 in range(a1, n - a1 - 2):
            s = n - a1 - a2
            if s < 3: continue
            # Note: b(k1)/(k1*(k1-1)) is DECREASING in k1 (we proved it!), so its MINIMUM is ALWAYS at k1 = s!!
            # Wait: check that! k1 = s minimizes b(k1)/(k1*(k1-1))!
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
