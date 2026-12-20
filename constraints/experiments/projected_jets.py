"""Exact adjoint Taylor systems for a shrinking ball in the vacuum family.

Compute directly from the scaled Einstein adjoint. No curvature or prolongation
matrices enter. Only the ten free affine/Killing coefficients at each power
remain after radial integration of the Hessians. Output is symbolic evidence,
not a Lean proof that these fields exhaust all distributional adjoint jets.

Run uv run python -B constraints/experiments/projected_jets.py from the math checkout.
"""

import sympy as sp

from constraint_cost import I, coords, t, term, vacuum_data, x, y, z

point = sp.Matrix(coords)
zero = dict.fromkeys(coords, 0)
keys = ("N", "px", "py", "pz", "Yx", "Yy", "Yz", "oxy", "oxz", "oyz")


def free_fields(j):
    u = sp.symbols(" ".join(f"{key}_{j}" for key in keys))
    n, px, py, pz, a, b, c, xy, xz, yz = u
    return (u, n + px*x + py*y + pz*z,
            sp.Matrix([a - xy*y - xz*z, b + xy*x - yz*z, c + xz*x + yz*y]))


def integrate_hessian(H):
    """Polynomial with zero value and gradient, from radial second derivatives.

    On homogeneous degree m >= 2 the operation x_i x_j D_ij is m(m-1).
    The full Hessian is checked afterwards, so no compatibility is assumed.
    """
    poly = sp.Poly((point.T * H * point)[0], *coords)
    return sum(c * x**i * y**j * z**k / ((i+j+k) * (i+j+k-1))
               for (i, j, k), c in poly.terms() if i+j+k >= 2)


def integrate_strain(E):
    """Return a polynomial with the prescribed symmetric derivative if possible."""
    D = [E.diff(q) for q in coords]
    shift = E.subs(zero) * point
    for k in range(3):
        H = sp.Matrix(3, 3, lambda i, j: D[i][j,k] + D[j][i,k] - D[k][i,j])
        shift[k] += integrate_hessian(H)
    return shift.applyfunc(sp.expand)


def shift_action(K, Y):
    dY = Y.jacobian(coords).T
    lie = sum((Y[i] * K.diff(q) for i, q in enumerate(coords)), sp.zeros(3))
    return lie + dY*K + K*dY.T - dY.trace()*K - (K*Y).jacobian(coords).trace()*I


def residuals(A, sym):
    """Distinct equations, including coefficient monomial labels."""
    result = {}
    for i in range(3):
        for j in range(i, 3):
            for mono, coeff in sp.Poly(A[i,j], *coords).terms():
                if coeff:
                    result[(sym, i, j, mono)] = coeff
    return result


def generate(max_order, parameter=t):
    # Kbar = r K(r x). K[k] is the coefficient of r^k.
    K = [sp.zeros(3)] + [term(vacuum_data().subs(t, parameter), k-1)
                         for k in range(1, max_order + 1)]
    T = [sum((K[l] * K[j-l] - K[l].trace() * K[j-l] for l in range(1,j)), sp.zeros(3))
         .applyfunc(sp.expand) for j in range(max_order + 1)]
    Ns, Ys = [], []
    for j in range(max_order + 1):
        u, N, Y = free_fields(j)
        # alpha = Hess N - I Delta N + P. Trace reversal in dimension 3.
        P = sum((2 * Ns[j-k] * T[k] + shift_action(K[k], Ys[j-k])
                 for k in range(1, j+1)), sp.zeros(3))
        N += integrate_hessian(P.trace()*I/2 - P)
        N = sp.expand(N)
        # beta = 2(I tr E - E), E = sym DY + N Kbar.
        strain = -sum((Ns[j-k]*K[k] for k in range(1,j+1)), sp.zeros(3))
        Y += integrate_strain(strain)
        Ns.append(N)
        Ys.append(Y)
        H = sp.hessian(N, coords)
        dY = Y.jacobian(coords)
        E = (dY+dY.T)/2 - strain
        equations = residuals(H - H.trace()*I + P, "alpha")
        equations.update(residuals(2*(E.trace()*I-E), "beta"))
        yield u, N, Y, equations


def systems(max_order=4, parameter=t):
    variables, labels, rows = [], [], []
    for j, (u, _, _, equations) in enumerate(generate(max_order, parameter)):
        variables.extend(u)
        for key, eq in equations.items():
            labels.append((j, *key))
            rows.append(eq)
        A, rhs = sp.linear_eq_to_matrix(rows, variables)
        if not rhs.is_zero_matrix:
            raise ValueError(f"inhomogeneous system at order {j}")
        yield tuple(labels), A


def projected_basis(A):
    """Basis for leading ten coordinates of ker A, including possible tails."""
    R, pivots = A.rref()
    free = sorted(set(range(A.cols)) - set(pivots))
    basis = sp.zeros(10, len(free))
    for k, col in enumerate(free):
        if col < 10:
            basis[col,k] = 1
        for i, pivot in enumerate(pivots):
            if pivot < 10:
                basis[pivot,k] = -R[i,col]
    leading = basis.columnspace()
    return sp.Matrix.hstack(*leading) if leading else sp.zeros(10,0)


def report(max_order=4):
    print("order  rows  columns    rank of full system / projected dimension")
    for j, (_, A) in enumerate(systems(max_order)):
        out = []
        for parameter in [0, sp.Rational(1,3), -1, 1]:
            B = A.subs(t, parameter)
            P = projected_basis(B)
            rank = B.rank()
            if P.cols != 10 - rank + B[:,10:].rank():
                raise ValueError("projected dimension mismatch")
            out.append(f"t={parameter}: {rank}/{P.cols}")
            if parameter == 0 and j == 3:
                expected = sp.eye(10)[:, [5,6]]
                if P.cols != 2 or P.row_join(expected).rank() != 2:
                    raise ValueError("unexpected leading obstruction at 0")
        print(f"{j:5d} {A.rows:5d} {A.cols:8d}    " + "   ".join(out), flush=True)


if __name__ == "__main__":
    report()
