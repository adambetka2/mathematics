import itertools
import numpy as np
from scipy.optimize import linprog

def build_m0n(n=9):
    divs, div_idx = [], {}
    for k in range(2, n // 2 + 1):
        for S in itertools.combinations(range(n), k):
            if 2 * k == n and 0 not in S: continue
            div_idx[S] = len(divs)
            divs.append(S)
    ndiv = len(divs)
    def canon(S):
        if len(S) > n // 2 or (2 * len(S) == n and 0 not in S):
            S = tuple(i for i in range(n) if i not in S)
        return tuple(sorted(S))
    def gen_parts(idx, blocks):
        if idx == n:
            if len(blocks) == 4: yield tuple(tuple(b) for b in blocks)
            return
        if n - idx > 4 - len(blocks):
            for i in range(len(blocks)):
                blocks[i].append(idx)
                yield from gen_parts(idx + 1, blocks)
                blocks[i].pop()
        if len(blocks) < 4:
            blocks.append([idx])
            yield from gen_parts(idx + 1, blocks)
            blocks.pop()
    f_rows = []
    for A, B, C, D in gen_parts(0, []):
        v = np.zeros(ndiv, dtype=np.int8)
        for S in (A+B, A+C, A+D):
            cS = canon(S)
            if 2 <= len(cS) <= n - 2: v[div_idx[cS]] += 1
        for S in (A, B, C, D):
            if len(S) >= 2: v[div_idx[canon(S)]] -= 1
        f_rows.append(v)
    return divs, div_idx, canon, np.array(f_rows, dtype=float)

# Remember: a divisor D in Pic(Mbar_{0,n}) is represented by its intersection numbers with a basis of N_1,
# OR simply by a vector d in R^{ndiv} (D = sum d_S Delta_S), with F @ d >= 0!
# Wait: since F spans N_1(Mbar_{0,n}), two divisors d, d' are linearly equivalent iff F @ d == F @ d' !
# Wait: F @ d >= 0 defines FNef directly in R^{ndiv} (modulo ker(F) = the 27 Keel relations)!
# And a divisor d in FNef is EFFECTIVE BOUNDARY iff there exists x >= 0 in R^{ndiv} such that F @ x == F @ d !
# Let's FIRST validate on n=6 (Strong F holds, Keel-Vermeire is in Eff but every F-nef IS effective boundary!).
# Wait: check rank(F) for n=6 (should be 16) and n=9 (should be 219)!

for n_test in [6, 9]:
    divs, div_idx, canon, F = build_m0n(n_test)
    # Find a column basis (independent boundary divisors) or row basis (independent F-curves)
    # For n=9, ndiv=246, nF=7770. Compute SVD of F (7770 x 246 is fast!)
    _, Svals, Vt = np.linalg.svd(F, full_matrices=False)
    rk = int(np.sum(Svals > 1e-8))
    print(f"Mbar_{{0,{n_test}}}: ndiv={len(divs)}, nF={len(F)}, rank(F)={rk} (expected {2**(n_test-1) - n_test*(n_test-1)//2 - 1})")
    # Project F into its rk-dimensional quotient Pic = R^{rk}: F_red = F @ V_rk (shape nF x rk)
    # Wait: even simpler! Keep the (ndiv - rk) nullspace basis K (shape (ndiv-rk) x ndiv) = Keel relations!
    K = Vt[rk:] # K @ d == 0 fixes a unique representative d, OR x - d in rowspace(K) <=> x = d + K^T u >= 0!
    # Wait: check that! Two boundary vectors x, d have F @ x == F @ d  <=>  x - d in ker(F) = rowspace(K)!
    # SO d is EFFECTIVE BOUNDARY <=> there exists u in R^{ndiv-rk} such that d + K^T @ u >= 0 !!
    # THAT'S A TINY 27-VARIABLE LP (takes 0.001 seconds!!) TO CHECK BOUNDARY-EFFECTIVENESS!!

    # To find extremal rays of FNef(Mbar_{0,n}) (and specifically test if ANY F-nef divisor fails to be effective boundary!):
    # Notice: d is F-nef <=> F @ d >= 0 (modulo ker(F), we can fix K @ d == 0 and sum(F_sum @ d) == 1!).
    # Wait: what is a strictly interior point of Cone(F)? Simply sum of all rows of F!
    f_sum = F.sum(axis=0) # positive on every nonzero F-nef divisor!

    # Sample extremal rays by minimizing c . d subject to:
    #   F @ d >= 0
    #   K @ d == 0
    #   f_sum . d == 1
    # Use:
    #  (a) negative boundary coordinates (trying to make d_S as negative as possible!)
    #  (b) Keel-Vermeire-like / S_3xS_3xS_3 / symmetric-breaking directions
    #  (c) random Gaussian directions!
    rng = np.random.default_rng(42)
    A_eq = np.vstack([K, f_sum[None, :]])
    b_eq = np.zeros(len(K) + 1); b_eq[-1] = 1.0

    # Reduce constraints? No, 7770 x 246 LP in HiGHS takes ~0.1s! Let's test 25 directions for n=9 (10 for n=6)!
    ntrials = 10 if n_test == 6 else 25
    non_eff = 0
    min_eff_margin = 1e9
    for t_i in range(ntrials):
        if t_i < 5:
            # Minimize sum of specific boundary coords (e.g. size-2 or size-3 or size-4 divisors!)
            c = np.zeros(len(divs))
            target_sz = [2, 3, 4, 2, 3][t_i]
            for j, S in enumerate(divs):
                if len(S) == target_sz:
                    c[j] = 1.0 if (t_i < 3) else rng.choice([-1.0, 1.0])
        else:
            c = rng.standard_normal(len(divs))
        res = linprog(c, A_ub=-F, b_ub=np.zeros(len(F)), A_eq=A_eq, b_eq=b_eq, bounds=[(None, None)] * len(divs), method='highs')
        if not res.success:
            continue
        d = res.x
        # Check if d is effective boundary: max t s.t. d + K.T @ u >= t * 1
        # Variables: [u (len(K)), t (1)] -> minimize -t s.t. -K.T @ u + t <= d
        nK = len(K)
        c2 = np.zeros(nK + 1); c2[-1] = -1.0
        A2 = np.hstack([-K.T, np.ones((len(divs), 1))])
        b2 = d
        res2 = linprog(c2, A_ub=A2, b_ub=b2, bounds=[(None, None)] * (nK + 1), method='highs')
        margin = -res2.fun if res2.success else -999.0
        if margin < min_eff_margin:
            min_eff_margin = margin
        if margin < -1e-7:
            non_eff += 1
            print(f"  [n={n_test} trial {t_i}] NON-EFFECTIVE-BOUNDARY F-NEF RAY FOUND! margin={margin:.6e}")
            # Extract the separating curve class C (dual of res2)!
            # In res2: min -t s.t. -K.T u + t*1 <= d  => dual y >= 0, sum(y)=1, K @ y == 0, y . d == margin < 0!
            # Wait: K @ y == 0 means y IS A VALID CURVE CLASS IN N_1 (satisfies ALL Keel relations!),
            # y >= 0 means y . Delta_S >= 0 for ALL 246 boundary divisors, AND y . d < 0!!
    print(f"  Summary n={n_test}: tested {ntrials} extremal F-nef rays, non-effective-boundary = {non_eff}, min margin = {min_eff_margin:+.6e}")
