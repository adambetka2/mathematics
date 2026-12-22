from functools import lru_cache

import sympy as sp

from projected_jets import generate
from projected_profile import check
from constraint_cost import I, coords, x, y, z, t

weights = [1]*6 + [t]*2 + [t**2]*2


def center(s):
    u, v, w, h, n, X, Y, Z, p, a = s
    return (n, p, (-t*p -2*Y+Z-v)/3, (Y-Z/2-h)/3,
            X, Y, Z, (w+Y-7*t*n/2)/3, (-u-2*t*n+t*a)/3, a)


def pairs():
    return [(0,1), (0,2), (1,2)]


def compatibility(A, B):
    H = A - I*A.trace()/2
    E = I*B.trace()/4 - B/2
    X = [H[j,k].diff(coords[i])-H[i,k].diff(coords[j])
         for i,j in pairs() for k in range(3)]
    def d(i,j,p,q):
        return E[i,j].diff(coords[p], coords[q])
    X += [d(j,l,i,k) - d(i,l,j,k) - d(j,k,i,l) + d(i,k,j,l)
          for i,j in pairs() for k,l in pairs()]
    return sp.Matrix(X).applyfunc(sp.expand)


def unpack(eq, sub):
    A, B = sp.zeros(3), sp.zeros(3)
    for (kind,i,j,(a,b,c)),coef in eq.items():
        dest = A if kind == "alpha" else B
        dest[i,j] += coef.xreplace(sub)*x**a*y**b*z**c
        dest[j,i] = dest[i,j]
    return A.applyfunc(sp.expand), B.applyfunc(sp.expand)


@lru_cache(maxsize=1)
def model():
    v = sp.symbols("u0:10")
    data = center(v)
    steps = list(generate(4))
    substitution = {k: 0 for step in steps for k in step[0]}
    for i, vi in enumerate(data):
        j = 0 if i in (0,4,5,6) else 1
        substitution[steps[j][0][i]] = vi

    fields, errors, probes = [], [], []
    for j, (_, N, Y, eq) in enumerate(steps):
        F = sp.Matrix([N, *Y]).xreplace(substitution).applyfunc(sp.expand)
        for f in F:
            check(all(sum(mon) == j or not c for mon,c in sp.Poly(f,*coords).terms()),
                  "field lost homogeneity")
        A,B = unpack(eq, substitution)
        fields.append(F)
        errors.append((A,B))
        if j < 3:
            check(A.is_zero_matrix and B.is_zero_matrix, "unexpected low-order error")
            continue
        for mat,order in [(A,j-2),(B,j-1)]:
            check(all(sum(mon) == order or not c for f in mat for mon,c in sp.Poly(f,*coords).terms()),
                  "residual lost homogeneity")
        probes.append(compatibility(A,B))
    U = probes[0].jacobian(v)
    V = sp.Matrix.vstack(*(probes[1].diff(q) for q in coords)).jacobian(v)
    return v, fields, errors, U, V


def minor(M, rows, cols=None):
    if cols is None:
        cols = list(range(M.cols))
    return sp.factor(M[list(rows), list(cols)].det(method="domain-ge"))


def ranks(t0=1):
    v, fields, errors, U, V = model()
    D = sp.diag(*weights)
    Ubar = (U*D.inv()).applyfunc(sp.cancel)
    check(all(q.is_polynomial(t) for q in Ubar), "leading symbol poles")
    check((Ubar*D-U).applyfunc(sp.expand).is_zero_matrix, "leading symbol mismatch")
    for mat in errors[3]:
        H = sp.Matrix(list(mat)).jacobian(v)
        reduced = (H*D.inv()).applyfunc(sp.cancel)
        check(all(q.is_polynomial(t,x,y,z) for q in reduced), "raw residual has poles")
    rows = Ubar.subs(t,t0).T.rref()[1]
    cols = list(range(6,10))
    extra = V.subs(t,0)[:,cols].T.rref()[1]
    if rows != (0,1,2,3,4,9,10,11,13,14):
        raise ArithmeticError("different leading rows")
    full = [0,1,2,3,4,7,10,11,14,19]
    leading = minor(Ubar, rows)
    next4 = minor(V, extra, cols)
    next10 = minor(V, full)
    check(sp.expand(leading - 4*(7*t**2 + 6)/81) == 0, "leading determinant")
    check(sp.expand(next4 + 2*(475*t**4-2700*t**2-14256)/729) == 0, "tail determinant")
    check(sp.expand(6561*next10 - (38*t**8-13927*t**6+23910*t**4-2232*t**2-39168)) == 0,
          "next determinant")
    print("order 3 rows", rows, "det", leading)
    print("order 4 rows on the four exceptional modes", extra, "det", next4)
    print("order 4 rows on all modes", full, "det", next10)
    return Ubar, V


if __name__ == "__main__":
    ranks()
