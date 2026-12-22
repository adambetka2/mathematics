import itertools
import numpy as np
from scipy.optimize import linprog
import sympy as sp

def build_m0n_structures(n=9):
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

    f_rows = []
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

    F = np.array(f_rows, dtype=float)
    return divs, div_idx, canon, F

def test_curve_in_fcone(F, c_vec):
    nF, ndiv = F.shape
    res = linprog(np.zeros(nF), A_eq=F.T, b_eq=c_vec, bounds=[(0.0, None)] * nF, method='highs')
    return res.success, res

def curve_from_rational_family(z_exprs, t_sym, n, divs, div_idx, canon):
    P = [sp.fraction(sp.together(z))[0] for z in z_exprs]
    Q = [sp.fraction(sp.together(z))[1] for z in z_exprs]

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

    t_points = []
    for poly in factors:
        deg = poly.degree()
        if deg == 1:
            r = sp.roots(poly, t_sym)
            for rt in r:
                t_points.append((rt, 1))
        else:
            rts = poly.nroots(n=30)
            t_points.append((rts[0], deg))
    t_points.append(('oo', 1))

    vec = np.zeros(len(divs), dtype=float)

    def add_tree_from_ultrametric(val_mat, weight):
        pass


    D = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            D[i][j] = sp.Poly(sp.expand(P[i] * Q[j] - P[j] * Q[i]), t_sym)
            D[j][i] = D[i][j]

    for pt, mult in t_points:
        v = np.zeros((n, n), dtype=int)
        if pt == 'oo':
            for i in range(n):
                for j in range(i + 1, n):
                    d = -D[i][j].degree()
                    v[i][j] = v[j][i] = d
        else:
            for i in range(n):
                for j in range(i + 1, n):
                    poly = D[i][j]
                    if isinstance(pt, sp.Basic) and not pt.is_Float and not pt.is_complex:
                        ord_v = 0
                        cur = poly
                        while cur.eval(pt) == 0:
                            ord_v += 1
                            cur = cur.diff(t_sym)
                        v[i][j] = v[j][i] = ord_v
                    else:
                        ord_v = 0
                        cur = poly
                        while abs(complex(cur.eval(pt))) < 1e-18:
                            ord_v += 1
                            cur = cur.diff(t_sym)
                        v[i][j] = v[j][i] = ord_v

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

t = sp.Symbol('t')
z_ctrl = [sp.Integer(0), sp.Integer(1), sp.Integer(2), t, 2*t - 1, 3*t + 1, -t + 2, 5*t - 3, t + 4]
v_ctrl = curve_from_rational_family(z_ctrl, t, 9, divs, div_idx, canon)
ok, _ = test_curve_in_fcone(F, v_ctrl)
print(f"Control A (linear family, sum(C.Delta)={v_ctrl.sum():.0f}): in F-cone = {ok}")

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
