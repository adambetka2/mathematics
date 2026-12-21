import itertools
import numpy as np
from scipy.optimize import linprog
import sympy as sp

def build_m0n_structures(n=9):
    """
    Build all boundary divisors Delta_S (2 <= |S| <= n//2, canonicalized to include smaller side
    or containing 0 when |S| == n/2) and all F-curves F(A, B, C, D) on Mbar_{0,n}.
    """
    divs = []
    div_idx = {}
    for k in range(2, n // 2 + 1):
        for S in itertools.combinations(range(n), k):
            if 2 * k == n and 0 not in S:
                continue
            div_idx[S] = len(divs)
            divs.append(S)
    ndiv = len(divs)

    def canon(S):
        if len(S) > n // 2 or (2 * len(S) == n and 0 not in S):
            S = tuple(i for i in range(n) if i not in S)
        return tuple(sorted(S))

    # Build ALL F-curves (4-partitions of {0..n-1})
    # Represent each F-curve as its intersection vector with all ndiv boundary divisors!
    # For partition (A, B, C, D):
    #   +1 on canon(A|B), canon(A|C), canon(A|D)
    #   -1 on canon(A), canon(B), canon(C), canon(D) (whenever size >= 2)
    f_rows = []
    # Generate all 4-partitions using canonical ordering (0 in A, min remaining in B, etc.)
    def gen_parts(idx, blocks):
        if idx == n:
            if len(blocks) == 4:
                yield tuple(tuple(b) for b in blocks)
            return
        rem = n - idx
        need = 4 - len(blocks)
        if rem > need:
            for i in range(len(blocks)):
                blocks[i].append(idx)
                yield from gen_parts(idx + 1, blocks)
                blocks[i].pop()
        if len(blocks) < 4:
            blocks.append([idx])
            yield from gen_parts(idx + 1, blocks)
            blocks.pop()

    for A, B, C, D in gen_parts(0, []):
        v = np.zeros(ndiv, dtype=np.int8)
        for S in (A + B, A + C, A + D):
            cS = canon(S)
            if 2 <= len(cS) <= n - 2:
                v[div_idx[cS]] += 1
        for S in (A, B, C, D):
            if len(S) >= 2:
                cS = canon(S)
                v[div_idx[cS]] -= 1
        f_rows.append(v)

    F = np.array(f_rows, dtype=float) # shape (nF, ndiv)
    return divs, div_idx, canon, F

def test_curve_in_fcone(F, c_vec):
    """
    Check if curve vector c_vec (shape ndiv,) is in Cone(F^T), i.e., F^T @ y == c_vec, y >= 0!
    Wait: F^T has shape (ndiv, nF). We only need to check in N_1 (rank = dim Pic = 219)!
    Actually checking F^T @ y == c_vec directly in R^{246} ALSO verifies c_vec satisfies all Keel relations!
    Wait: let's check both (1) whether c_vec is in span(F^T) (Keel consistency check!), and
    (2) whether c_vec is in Cone(F^T) (F-conjecture check!).
    """
    nF, ndiv = F.shape
    # Check feasibility of F.T @ y == c_vec, y >= 0
    res = linprog(np.zeros(nF), A_eq=F.T, b_eq=c_vec, bounds=[(0.0, None)] * nF, method='highs')
    return res.success, res

def curve_from_rational_family(z_exprs, t_sym, n, divs, div_idx, canon):
    """
    Given n distinct rational functions z_0(t), ..., z_{n-1}(t) in Q(t) (with z_0=0, z_1=1, z_2=oo or arbitrary),
    compute the EXACT intersection vector C . Delta_S over ALL collision points t0 in P^1(C)!
    Wait: for each pair (i, j), find all roots of P_i Q_j - P_j Q_i = 0 (and t = oo)!
    At each root t0 (including t0 = oo), compute the exact ultrametric valuations v(z_i - z_j)
    (using local coordinate u = t - t0, or u = 1/t at oo, and local chart 1/z if z_i(t0) == oo)!
    """
    # Collect all finite collision points t0 as exact SymPy expressions / algebraic roots
    # To stay fast and exact, we first work with families whose collisions are ALL rational/simple algebraic!
    P = [sp.fraction(sp.together(z))[0] for z in z_exprs]
    Q = [sp.fraction(sp.together(z))[1] for z in z_exprs]

    # Collect irreducible factors of all pairwise cross-differences P_i Q_j - P_j Q_i
    factors = set()
    for i in range(n):
        for j in range(i + 1, n):
            diff = sp.expand(P[i] * Q[j] - P[j] * Q[i])
            if diff == 0:
                raise ValueError(f"Identical points {i} and {j}!")
            flist = sp.factor_list(diff, t_sym)[1]
            for fac, mult in flist:
                if sp.degree(fac, t_sym) >= 1:
                    factors.add(sp.Poly(fac, t_sym))

    # Extract all complex/exact roots of factors
    t_points = []
    for poly in factors:
        deg = poly.degree()
        if deg == 1:
            r = sp.roots(poly, t_sym)
            for rt in r:
                t_points.append((rt, 1))
        else:
            # All roots of irreducible poly of degree d contribute IDENTICALLY by Galois symmetry!
            # Pick one root (numeric high precision or exact algebraic) and multiply contribution by deg!
            rts = poly.nroots(n=30)
            t_points.append((rts[0], deg))
    t_points.append(('oo', 1))

    vec = np.zeros(len(divs), dtype=float)

    def add_tree_from_ultrametric(val_mat, weight):
        """
        Given an ultrametric similarity matrix val_mat[i][j] = v(z_i - z_j) (symmetric, integers >= 0;
        actually could be shifted by a constant, so we cluster hierarchically from highest val down!).
        Wait: for a valid tree of valuations on P^1, first partition points into clusters by their value at t0
        (including oo!). Within each cluster C of size >= 2 (with |C| <= n-2), compute pairwise valuations
        of local differences (z_i - z_j for finite value, 1/z_i - 1/z_j for oo value).
        Each threshold h >= 1 defines clusters; an internal edge connecting a cluster S (2 <= |S| <= n-2)
        to its parent cluster has length = min_{i,j in S} v(i,j) - max_{i in S, k not in S} v(i,k)!
        Wait: if the parent cluster is the WHOLE set {0..n-1} (only 1 non-singleton cluster, or 2 clusters),
        be careful about the root PGL_2 normalization!
        Specifically: on a rooted tree with 2+ children at the root:
          - If root has >= 3 children: every non-singleton child cluster S gets length = (min_{i,j in S} v(i,j) - v_root)!
          - If root has 2 children (S and S^c): they share ONE single edge of length =
            (min_{i,j in S} v(i,j) - v_root) + (min_{i,j in S^c} v(i,j) - v_root)!!
            WAIT A SECOND! That's the EXACT Berkovich/cross-ratio formula!!
            CHECK IT! Cross-ratio valuation of (i, j | k, l) with i,j in S, k,l in S^c:
            v((z_i - z_j)(z_k - z_l) / ((z_i - z_k)(z_j - z_l)))
            = v(i,j) + v(k,l) - v(i,k) - v(j,l) = (v(i,j) - v_root) + (v(k,l) - v_root)!!
        Let's use the EXACT universal 4-point cross-ratio / phylogenetic edge length formula!
        """
        pass

    # EVEN SIMPLER & 100% BUG-FREE:
    # For EVERY split S (2 <= |S| <= n//2), the edge length of split {S, S^c} in the Berkovich tree at t0 is:
    #   L(S) = max(0, min_{i,j in S, k,l in S^c} [ v(i,j) + v(k,l) - max(v(i,k)+v(j,l), v(i,l)+v(j,k)) ] / 2 ) ?
    # Wait: even simpler! In ANY metric tree T on {0..n-1} with distance d(i, j) = -v(z_i - z_j) (after Mobius chart!),
    # Wait: cross-ratio CR(i, j; k, l) = (z_i - z_j)(z_k - z_l) / ((z_i - z_k)(z_j - z_l)) is PGL_2-INVARIANT!
    # Its valuation at t0 is:
    #   w(i, j; k, l) = v_t0(CR(i, j; k, l))!
    # In the Berkovich tree T_{t0}, an internal edge e separating S from S^c has length L(S) > 0 IFF
    # for EVERY i, j in S and k, l in S^c, w(i, j; k, l) > 0, and in fact:
    #   L(S) = min_{i,j in S; k,l in S^c} w(i, j; k, l) !!
    # WAIT A SECOND!! CHECK THAT FORMULA!!
    # In a tree where edge e (length L) separates S from S^c:
    #   The unique path between {i, j} and {k, l} passes through e (and possibly other edges!),
    #   so w(i, j; k, l) = length of path between path(i,j) and path(k,l) >= L(S),
    #   with EQUALITY achieved when i, j lie in different subtrees on the S-side of e,
    #   and k, l lie in different subtrees on the S^c-side of e!!
    # OMG!! THAT FORMULA IS 100% PGL_2-INVARIANT, HANDLES z = oo AUTOMATICALLY, AND TAKES 5 LINES!!

    # Precompute valuations of P_i Q_j - P_j Q_i at each t0!
    # Wait: CR(i, j; k, l) = [(P_i Q_j - P_j Q_i)(P_k Q_l - P_l Q_k)] / [(P_i Q_k - P_k Q_i)(P_j Q_l - P_l Q_j)]!
    # Let D_ij(t) = P_i(t) Q_j(t) - P_j(t) Q_i(t)! Notice ALL Q's cancel in CR!!
    # So w(i, j; k, l) at t0 is SIMPLY:
    #   v_t0(D_ij) + v_t0(D_kl) - v_t0(D_ik) - v_t0(D_jl) !!
    # (At t0 = oo, v_oo(poly) = -deg(poly)!!)
    D = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            D[i][j] = sp.Poly(sp.expand(P[i] * Q[j] - P[j] * Q[i]), t_sym)
            D[j][i] = D[i][j]

    for pt, mult in t_points:
        # Compute v[i][j] = ord_pt(D_ij)
        v = np.zeros((n, n), dtype=int)
        if pt == 'oo':
            for i in range(n):
                for j in range(i + 1, n):
                    d = -D[i][j].degree()
                    v[i][j] = v[j][i] = d
        else:
            # Check order of vanishing of D_ij at pt
            for i in range(n):
                for j in range(i + 1, n):
                    poly = D[i][j]
                    if isinstance(pt, sp.Basic) and not pt.is_Float and not pt.is_complex:
                        # Exact rational/algebraic root
                        ord_v = 0
                        cur = poly
                        while cur.eval(pt) == 0:
                            ord_v += 1
                            cur = cur.diff(t_sym)
                        v[i][j] = v[j][i] = ord_v
                    else:
                        # High-precision numeric root (30 digits)
                        ord_v = 0
                        cur = poly
                        while abs(complex(cur.eval(pt))) < 1e-18:
                            ord_v += 1
                            cur = cur.diff(t_sym)
                        v[i][j] = v[j][i] = ord_v

        # Now compute L(S) = min_{i<j in S; k<l in S^c} [v[i][j]+v[k][l] - max(v[i][k]+v[j][l], v[i][l]+v[j][k])]
        # Wait: check! In CR(i,j;k,l), w(i,j;k,l) = v(ij)+v(kl)-v(ik)-v(jl), and swapping k,l gives v(ij)+v(kl)-v(il)-v(jk).
        # Both are positive iff the 4-point tree separates {i,j} from {k,l}, and their min is the exact distance!
        for idx, S in enumerate(divs):
            Sc = [x for x in range(n) if x not in S]
            mn = 10**9
            for a in range(len(S)):
                i = S[a]
                for b in range(a + 1, len(S)):
                    j = S[b]
                    vij = v[i][j]
                    for c in range(len(Sc)):
                        k = Sc[c]
                        for d in range(c + 1, len(Sc)):
                            l = Sc[d]
                            val = vij + v[k][l] - max(v[i][k] + v[j][l], v[i][l] + v[j][k])
                            if val < mn:
                                mn = val
                                if mn <= 0: break
                        if mn <= 0: break
                    if mn <= 0: break
                if mn <= 0: break
            if mn > 0:
                vec[idx] += mult * mn

    return vec

print("Building Mbar_{0,9} structures...")
divs, div_idx, canon, F = build_m0n_structures(9)
print(f"n=9: {len(divs)} boundary divisors, {len(F)} F-curves!")

# POSITIVE CONTROL 1: Test a genuine curve (random linear/quadratic rational family of 9 points on P^1)
t = sp.Symbol('t')
# Control A: 3 fixed points (0, 1, oo) + 6 linear functions t, 2t-1, 3t+1, -t+2, 5t-3, t+4
z_ctrl = [sp.Integer(0), sp.Integer(1), sp.Integer(2), t, 2*t - 1, 3*t + 1, -t + 2, 5*t - 3, t + 4]
v_ctrl = curve_from_rational_family(z_ctrl, t, 9, divs, div_idx, canon)
ok, _ = test_curve_in_fcone(F, v_ctrl)
print(f"Control A (linear family, sum(C.Delta)={v_ctrl.sum():.0f}): in F-cone = {ok}")

# Test 2: Rich colliding quadratic & cubic rational families (trying to build non-F extremal curves!)
# Include Castravet-Tevelev / toric-binomial / multi-collision curves (like t^a - c, roots of unity collisions)!
families = [
    ("Quadratic multi-collide", [0, 1, t, t**2, t**2-t, 2*t**2-1, t**2+t-1, (t-1)**2, 1/(t+1)]),
    ("Binomial toric 1", [0, 1, t, t**2, t**3, t**4, t**5, t**6, t**7]),
    ("Binomial toric 2", [0, 1, t, t**2, t**3, 1-t, (1-t)**2, 1/(1-t), t/(t-1)]),
    ("Cross-ratio web", [0, 1, -1, t, -t, 1/t, -1/t, (1-t)/(1+t), (1+t)/(1-t)]),
    ("Cubic pencil", [0, 1, t, t**2, t**3, 2*t-1, t**2-2*t, t**3-t, t**2+1]),
    ("Symmetric roots", [0, 1, 2, t, t-1, t-2, t**2-t, t**2-2*t, t**2-3*t+2]),
    ("High-order cusp", [0, t, t**2, t**3, 1, 1+t, 1+t**2, 2+t, 2+t**3]),
    ("Elliptic-like rat", [0, 1, t, t**2/(t-1), (t-1)**2/t, t/(t+1), (t+1)/t, (t-2)/(t+1), (t+2)/(t-1)]),
]
for name, exprs in families:
    exprs_sp = [sp.sympify(e) for e in exprs]
    vec = curve_from_rational_family(exprs_sp, t, 9, divs, div_idx, canon)
    ok, res = test_curve_in_fcone(F, vec)
    print(f"  {name:24s}: sum={vec.sum():5.0f}, nonzero_divs={int(np.sum(vec>0)):3d}, IN F-CONE = {ok}")
    if not ok:
        print("  !!! POSSIBLE NON-F CURVE ON Mbar_{0,9} !!!", res.message)
