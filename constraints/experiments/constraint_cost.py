"""Check the adjoint Taylor coefficients used in SHARP_COST.md, with SymPy.

Run with uv run python constraints/experiments/constraint_cost.py, without -O. This checks only the
local polynomial test, outside Lean. Coordinates and signs follow the flat
metric specialization of Gromov.Physics.Einstein.Defs.
"""

import sympy as sp

x, y, z, t, h = sp.symbols("x y z t h", real=True)
coords = (x, y, z)
I = sp.eye(3)


def vacuum_data():
    r = sp.sqrt((1 + x) ** 2 + y**2)
    v, w = -y / r, (1 + x) / r
    return sp.Matrix(
        [[t * z, z, v], [z, -2 - t * z, w], [v, w, -((1 + t * z) ** 2 + z**2) / 2]]
    )


def adjoint(K, N, Y):
    """Use the full trace terms before making any Taylor expansion."""
    dY = Y.jacobian(coords).T
    H = sp.hessian(N, coords)
    lie = sum((Y[i] * K.diff(q) for i, q in enumerate(coords)), sp.zeros(3))
    lie += dY * K + K * dY.T
    alpha = H - H.trace() * I + 2 * N * (K * K - K.trace() * K)
    alpha += lie - dY.trace() * K - (K * Y).jacobian(coords).trace() * I
    beta = 2 * (dY.trace() + N * K.trace()) * I - (dY + dY.T + 2 * N * K)
    return alpha, beta


def term(M, degree):
    """Return the homogeneous Taylor polynomial of a specified degree."""
    scaled = M.xreplace({q: h * q for q in coords})
    return (scaled.diff(h, degree).subs(h, 0) / sp.factorial(degree)).applyfunc(
        sp.factor
    )


def check():
    K = vacuum_data()
    assert sp.cancel(K.trace() ** 2 - (K * K).trace()) == 0
    for j in range(3):
        div = sum(K[i, j].diff(q) for i, q in enumerate(coords))
        assert sp.simplify(div - K.trace().diff(coords[j])) == 0

    u = 2 * y - z
    Q = x * x - y * y - z * z
    N = x * u + (z + 3 * t) * Q / 2
    Y = sp.Matrix(
        [y / 2 - u**3 / 12, x * (u * u - 1) / 2 - sp.Rational(3, 2), -x * u**2 / 4 - 3]
    )
    assert Y.subs({q: 0 for q in coords}) == sp.Matrix([0, -sp.Rational(3, 2), -3])
    alpha, beta = adjoint(K, N, Y)
    assert term(alpha, 0) == term(beta, 0) == term(beta, 1) == sp.zeros(3)
    a = term(alpha, 1)
    b = term(beta, 2)
    assert (
        a - t * z * sp.Matrix([[-3 * t, 1, 0], [1, -3 * t, 0], [0, 0, 0]])
    ).applyfunc(sp.expand) == sp.zeros(3)
    assert (b + 3 * t * Q / 2 * sp.Matrix([[5, 0, 0], [0, 1, 2], [0, 2, 4]])).applyfunc(
        sp.expand
    ) == sp.zeros(3)
    print("Both vacuum constraints vanish. Shift at the origin is nonzero.")
    print("Constant alpha, constant beta and linear beta vanish for every t.")
    print("Linear alpha =", a)
    print("Quadratic beta =", b)
    print("At t=0 the residuals vanish to orders at least 2 and 3.")


if __name__ == "__main__":
    check()
