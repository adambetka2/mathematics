import numpy as np
from scipy.optimize import linprog

# Test 1: Check codim-2 stratally-effective inequality up to n=76 (just the extremal/worst k2, a1, a2)
# AND check if we can extract the EXACT dual Farkas proof for codim-2!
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
    """Find dual nonnegative multipliers y >= 0 such that y @ F == c (the codim-2 inequality)!"""
    F, labels = build_f_ineq_list(n)
    s = n - a1 - a2
    m = n // 2
    nvars = m - 1
    def idx(r):
        if r > m: r = n - r
        return -1 if r <= 1 else r - 2
    c = np.zeros(nvars)
    # Inequality: (b(a1+k2) - ((s-k2)/s)*b(a1) - (k2/s)*b(a2)) / (k2*(s-k2)) + b(s) / (s*(s-1)) >= 0
    # Multiply by s*(s-1)*k2*(s-k2) for exact integers!
    scale = s * (s - 1) * k2 * (s - k2)
    for r, w in [(a1 + k2, s * (s - 1)), (a1, -(s - k2) * (s - 1)), (a2, -k2 * (s - 1)), (s, k2 * (s - k2))]:
        i = idx(r)
        if i >= 0: c[i] += w
    # Solve F.T @ y == c, y >= 0, minimizing sum(y)
    res = linprog(np.ones(len(F)), A_eq=F.T, b_eq=c, bounds=[(0, None)] * len(F), method='highs')
    if res.success:
        nz = [(labels[i], res.x[i]) for i in range(len(F)) if res.x[i] > 1e-7]
        return True, nz
    return False, None

# Test 2: Check CODIMENSION-3 strata: 3 weighted legs (a1, a2, a3 >= 2) and s unweighted legs (s >= 2)!
# On Mbar_{0, s+3}^{S_s}, boundary divisors are:
#   U_k (k unweighted, 2<=k<=s) -> coeff b_k
#   W1_k (p1 + k unweighted, 1<=k<=s) -> coeff b_{a1+k}  (note k=s means complement is {p2, p3} -> b_{a2+a3} = b_{a1+s}!)
#   W2_k (p2 + k unweighted, 1<=k<=s) -> coeff b_{a2+k}
#   W3_k (p3 + k unweighted, 1<=k<=s) -> coeff b_{a3+k}
#   Wait: k=0 for W1 means {p1} (not a boundary divisor); k=s means {p2, p3} (counted ONCE in W1_s, NOT duplicated in W2_s/W3_s!
#   Wait: {p1, p2} is W3_s, {p1, p3} is W2_s, {p2, p3} is W1_s! Distinct!)
#   And for k = 1..s-1: {p1} + k unweighted has complement {p2, p3} + (s-k) unweighted -> distinct from W2, W3!
# Total S_s-invariant boundary classes: (s-1) of U_k + 3*s of W1_k, W2_k, W3_k = 4s - 1 classes!
# Express D|_V = sum b_k U_k + sum b_{a1+k} W1_k + sum b_{a2+k} W2_k + sum b_{a3+k} W3_k - b_{a1} psi_1 - b_{a2} psi_2 - b_{a3} psi_3.
# Use exact Keel formula for psi_1 = sum_{p2, p3 in I, p1 not in I} Delta_I = sum_{k=1}^s W1_k !! (Wait: REALLY?!)
# CHECK! On Mbar_{0, s+3}, fix markings {p2, p3} distinct from p1:
#   psi_{p1} = sum_{p2, p3 in I, p1 not in I} Delta_I!
#   What are ALL subsets I containing p2, p3 and NOT p1?
#   Complement I^c contains p1 and k unweighted legs, where 1 <= k <= s!
#   Wait: if k=0, I^c = {p1}, not a boundary divisor! If k=1..s, I^c is {p1} + k unweighted = W1_k!
#   Wait: EACH Delta_I with |I^c|=k+1 appears with multiplicity 1, so sum over all such I IS EXACTLY sum_{k=1}^s W1_k!!
#   HOLD EVERYTHING!! CHECK THAT!!
#   For s = 2 (Mbar_{0,5} with p1, p2, p3, x, y):
#     psi_{p1} = Delta_{p2, p3} + Delta_{p2, p3, x} + Delta_{p2, p3, y} = W1_2 + W1_1 !! (sum of 1 + 2 = 3 divisors! Wait:
#     on Mbar_{0,5}, psi_1 = Delta_{23} + Delta_{234} + Delta_{235} = 1*Delta_{23} + 1*Delta_{15} + 1*Delta_{14}! YES!! EXACT!!)
#   WAIT A SECOND!! Let's check ALL S_s-invariant Keel relations on Mbar_{0, s+3}:
#     R_1: psi_{p1}(p2, p3) == psi_{p1}(p2, x)  (averaged over x in {1..s})
#     R_2: psi_{p1}(p2, p3) == psi_{p1}(p3, x)
#     R_3: psi_{p1}(p2, p3) == psi_{p1}(x, y)   (averaged over pairs {x, y})
#     plus symmetric ones for psi_{p2}, psi_{p3}!
#   Let's build the EXACT span of ALL S_s-invariant Keel relations on Mbar_{0, s+3},
#   and test via LP whether EVERY S_n-symmetric F-nef divisor (sampling extreme rays / minimizing worst margin)
#   is ALWAYS effective boundary on EVERY codim-3 stratum!

def build_codim3_keel_basis(s):
    """
    Order of 4s - 1 boundary classes on Mbar_{0, s+3}^{S_s}:
      U[2..s]          : s-1 classes (indices 0 .. s-2)
      W1[1..s]         : s classes   (indices s-1 .. 2s-2)   [W1_k = {p1} + k unweighted]
      W2[1..s]         : s classes   (indices 2s-1 .. 3s-2)
      W3[1..s]         : s classes   (indices 3s-1 .. 4s-2)
    NOTE: each class represents the SUM of all Delta_S in its S_s-orbit!
    Wait: for a single Delta_S in orbit U_k, there are C(s, k) divisors;
    a divisor D = sum c_class * (sum of Delta_S in class) has coeff c_class on EACH Delta_S in class.
    Let's check psi_{p1}(A, B) = sum_{A, B in I, p1 not in I} Delta_I = sum_class (prob(A, B in I, p1 not in I | S in class)) * Class!
    Let's write a helper psi_vec(p, A, B) where p in {1,2,3} and A, B in {1,2,3,'x','y'}!
    """
    ncls = 4 * s - 1
    def u_idx(k): return k - 2
    def w_idx(p, k): return (s - 1) + (p - 1) * s + (k - 1)

    def psi_vec(p, mode):
        # p in {1, 2, 3}. Let q, r be the other two in {1, 2, 3}.
        others = [x for x in (1, 2, 3) if x != p]
        q, r = others[0], others[1]
        v = np.zeros(ncls)
        if mode == 'qr':
            # A=q, B=r: I contains q, r and not p <=> I^c = {p} + k unweighted (1<=k<=s) -> W_p[k], prob 1!
            for k in range(1, s + 1):
                v[w_idx(p, k)] = 1.0
        elif mode == 'qx':
            # A=q, B=x (avg over s): I contains q, x and not p!
            # Possibilities for I (not containing p):
            #   1. I = {q} + k unweighted (1<=k<=s-1, wait k=s is I^c={p,r}, wait: W_q[k] for 1<=k<=s!):
            #      contains q and not p, prob(x in I) = k / s!
            #   2. I = {q, r} + (s-k) unweighted <=> I^c = {p} + k unweighted = W_p[k] (1<=k<=s-1):
            #      contains q, r and not p, prob(x in I) = (s - k) / s!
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
            # A=x, B=y (avg over C(s,2)): I contains x, y and not p!
            # Possibilities for I (not containing p):
            #   1. U_k (2<=k<=s): prob k*(k-1)/(s*(s-1))
            #   2. W_q[k] (2<=k<=s): prob k*(k-1)/(s*(s-1))
            #   3. W_r[k] (2<=k<=s): prob k*(k-1)/(s*(s-1))
            #   4. W_p[k] (1<=k<=s-2, complement has q, r and s-k unweighted): prob (s-k)*(s-k-1)/(s*(s-1))
            denom = s * (s - 1)
            for k in range(2, s + 1):
                v[u_idx(k)] += k * (k - 1) / denom
                v[w_idx(q, k)] += k * (k - 1) / denom
                v[w_idx(r, k)] += k * (k - 1) / denom
            for k in range(1, s - 1):
                v[w_idx(p, k)] += (s - k) * (s - k - 1) / denom
        return v

    # Collect all pairwise differences between psi formulas!
    rels = []
    for p in (1, 2, 3):
        v0 = psi_vec(p, 'qr')
        for mode in ('qx', 'rx', 'xy'):
            rels.append(psi_vec(p, mode) - v0)
    # Also direct Keel relations: K(A,B | C,D) = sum_{A,B in I; C,D in I^c} Delta_I - sum_{A,C in I; B,D in I^c} Delta_I
    # For {p1, p2, p3, x}:
    #   {p1,p2} vs {p3,x}: I has p1,p2 and (s-k) unwt = W3[k] (k=1..s-1, x in I^c prob k/s)
    #     WAIT: {p1,p2} in I, {p3,x} in I^c => I^c = {p3} + k unwt (1<=k<=s, prob k/s)!
    #   {p1,p3} in I, {p2,x} in I^c => I^c = {p2} + k unwt (1<=k<=s, prob k/s)!
    # Let's check rank of rels!
    R = np.array(rels)
    # Keep independent rows via SVD
    U, S, Vt = np.linalg.svd(R, full_matrices=False)
    rank = np.sum(S > 1e-10)
    return Vt[:rank], psi_vec

for s in [2, 3, 4, 5]:
    basis, _ = build_codim3_keel_basis(s)
    print(f"Codim-3 Mbar_{{0,{s+3}}}^{{S_{s}}}: ncls={4*s-1}, num_keel_rels={len(basis)}, Pic_dim_upper={(4*s-1)-len(basis)}")

# Check Farkas certificates for codim-2!
print("\n=== CODIM-2 FARKAS CERTIFICATES ===")
for (n, a1, a2, k2) in [(8, 2, 2, 1), (9, 2, 3, 3), (10, 2, 4, 3), (12, 3, 5, 1), (16, 3, 8, 3)]:
    ok, nz = check_codim2_farkas(n, a1, a2, k2)
    print(f"n={n:2d} (a1={a1}, a2={a2}, s={n-a1-a2}, k2={k2}): Farkas OK={ok}, num_terms={len(nz) if ok else 0}")
    if ok and len(nz) <= 8:
        print("  terms:", [(lbl, round(w, 4)) for lbl, w in nz])
