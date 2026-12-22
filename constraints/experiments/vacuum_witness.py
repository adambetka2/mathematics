from itertools import combinations

import sympy as sp

x, y, z, t = sp.symbols("x y z t", real=True)
coords = (x, y, z)
axes = range(3)
pairs = list(combinations(axes, 2))
state = sp.symbols("N px py pz Yx Yy Yz oxy oxz oyz")
N = state[0]
p, Y = state[1:4], state[4:7]
a, b, c = state[7:]
omega = sp.Matrix([[0, a, b], [-a, 0, c], [-b, -c, 0]])
origin = dict.fromkeys(coords, 0)


def connection(K):
    dK = [K.diff(q) for q in coords]
    div = sp.Matrix([sum(dK[i][i, j] for i in axes) for j in axes])
    tau = K.trace()
    norm2 = (K * K).trace()
    H = sp.cancel(tau**2 - norm2)
    J = (2 * (div - sp.Matrix([tau.diff(q) for q in coords]))).applyfunc(sp.simplify)
    X = (
        -N * tau * K
        + sum((Y[i] * dK[i] for i in axes), sp.zeros(3))
        + omega * K
        - K * omega
    )
    phi = (X.trace() + N * norm2 - sp.Matrix(Y).dot(div)) / 2
    mats = []
    for k in axes:
        rows = [p[k]] + list((-X + phi * sp.eye(3)).row(k))
        rows += list((omega - N * K).row(k))
        rows += [
            -p[i] * K[j, k] + p[j] * K[i, k] - N * (dK[i][j, k] - dK[j][i, k])
            for i, j in pairs
        ]
        mats.append(sp.Matrix(rows).jacobian(state))
    return H, J, mats


def curvature_on_axis(mats):

    def axis(A):
        return (
            A.subs({y: 0, z: 0}).xreplace({sp.Abs(1 + x): 1 + x}).applyfunc(sp.cancel)
        )

    B = list(map(axis, mats))
    F = sp.Matrix.vstack(
        *(
            axis(mats[j].diff(coords[i]) - mats[i].diff(coords[j]))
            + B[j] * B[i]
            - B[i] * B[j]
            for i, j in pairs
        )
    )
    return F.applyfunc(sp.cancel), B[0]


def check():
    h, j, m = connection(sp.diag(1 + y, 2 + z, 4 + x))
    assert h.subs(origin) == 28 and j == sp.Matrix([-2, -2, -2])
    old = curvature_on_axis(m)[0].subs(x, 0)
    assert (2 * old.T * old).det() == 392287349637120

    r = sp.sqrt((1 + x) ** 2 + y**2)
    v, w = -y / r, (1 + x) / r
    K = sp.Matrix(
        [[t * z, z, v], [z, -2 - t * z, w], [v, w, -((1 + t * z) ** 2 + z**2) / 2]]
    )
    H, J, M = connection(K)
    assert H == 0 and J == sp.zeros(3, 1)
    F, Mx = curvature_on_axis(M)
    Fx = (F.diff(x) + F * Mx).subs(x, 0)
    F = F.subs(x, 0)
    assert not (F.free_symbols | Fx.free_symbols) - {t}
    gram = sp.factor((2 * F.T * F).det(method="domain-ge"))
    assert gram == 9437184 * t**12 * (7 * t**2 + 6) ** 2
    assert F.subs(t, 0).rank() == 6
    A = F[[1, 2, 3, 7, 8, 9, 11, 12, 18, 19], :]
    B = F.col_join(Fx)[[1, 2, 3, 9, 11, 19, 32, 33, 39, 41], :]
    base, extended = [sp.factor(L.det(method="domain-ge")) for L in (A, B)]
    assert base == 4 * t**6 * (7 * t**2 + 6)
    assert sp.expand(extended - 96 * (3 * t**2 + 11) * (t**4 + 9 * t**2 + 12)) == 0

    inv = A.inv().applyfunc(sp.cancel)
    assert not (F * inv).applyfunc(sp.cancel).free_symbols

    def pole(row):
        return max(
            sp.Poly(q.as_numer_denom()[1], t).terms()[-1][0][0] for q in inv.row(row)
        )

    poles = [pole(i) for i in range(10)]
    assert poles == [0, 2, 1, 1, 0, 1, 1, 1, 1, 2]
    print("Both vacuum constraints vanish identically on the patch.")
    print("Curvature minor =", base, "  det G =", gram)
    print("Rank at t=0 is 6. With one x derivative, minor =", extended)
    print("Reconstruction pole orders for", state, "are", poles)
    axis_check(F, Fx)


def axis_check(F, Fx):
    s = sp.Symbol("s")
    K = sp.Matrix([[0, 0, 0], [0, -2, 1], [0, 1, -sp.Rational(1, 2)]])

    def sympair(i, j, a):
        A = sp.zeros(3)
        A[i, j] = A[j, i] = a
        return A

    d = [sp.zeros(3), sympair(0, 2, -s), sp.Matrix([[t, 1, 0], [1, -t, 0], [0, 0, -t]])]
    e = {
        (0, 1): sympair(0, 2, s**2),
        (1, 0): sympair(0, 2, s**2),
        (1, 1): sympair(1, 2, -(s**2)),
        (2, 2): sympair(2, 2, -1 - t**2),
    }
    pairs = [(0, 1), (0, 2), (1, 2)]

    def evaluate(k, j=None):
        A = K if j is None else d[j]
        B = d if j is None else [e.get((j, h), sp.zeros(3)) for h in range(3)]
        C = K.trace() * K if j is None else d[j].trace() * K + K.trace() * d[j]
        M = sp.zeros(10)
        if j is None:
            M[0, k + 1] = 1
        for i in range(3):
            M[1 + i, 0] = C[k, i]
            M[4 + i, 0] = -A[k, i]
            for h in range(3):
                M[1 + i, 4 + h] = -B[h][k, i]
            for m, (l, h) in enumerate(pairs):
                if k == l:
                    M[1 + i, 7 + m] -= A[h, i]
                    if j is None and i == h:
                        M[4 + i, 7 + m] = 1
                if k == h:
                    M[1 + i, 7 + m] += A[l, i]
                    if j is None and i == l:
                        M[4 + i, 7 + m] = -1
                if i == l:
                    M[1 + i, 7 + m] -= A[h, k]
                if i == h:
                    M[1 + i, 7 + m] += A[l, k]
        for m, (l, h) in enumerate(pairs):
            M[7 + m, 1 + l] = -A[h, k]
            M[7 + m, 1 + h] = A[l, k]
            M[7 + m, 0] = -B[l][h, k] + B[h][l, k]
        return M

    T = [evaluate(k) for k in range(3)]
    R = sp.Matrix.vstack(
        *(evaluate(j, i) - evaluate(i, j) + T[j] * T[i] - T[i] * T[j] for i, j in pairs)
    )
    D = R * T[0] - s**2 * R.diff(s)
    for A, B in [(R, F), (D, Fx)]:
        assert (A.subs(s, 1) - B).applyfunc(sp.expand) == sp.zeros(30, 10)
    print("Axis cross-check passed for all 600 matrix entries as polynomials in t.")


if __name__ == "__main__":
    check()
