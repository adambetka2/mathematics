import sympy as sp

from constraint_cost import adjoint, coords, term, vacuum_data, x, y, z
from projected_jets import generate, projected_basis


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def fields_to_matrix(fields, variables):
    forms = {(i, *mon): c for i, p in enumerate(fields)
             for mon, c in sp.Poly(p, *coords).terms() if c}
    M, rhs = sp.linear_eq_to_matrix(list(forms.values()), variables)
    check(rhs.is_zero_matrix, "affine coercion")
    return tuple(forms.keys()), M


def field_basis(labels, columns):
    for col in columns.columnspace():
        v = sp.zeros(4, 1)
        for (i, a, b, c), q in zip(labels, col):
            v[i] += q*x**a*y**b*z**c
        yield v.applyfunc(sp.expand)


def equations(k, parameter):
    terms = list(generate(k, parameter))
    variables = sum((v[0] for v in terms), ())
    eq = [e for _, _, _, row in terms for e in row.values()]
    A, rhs = sp.linear_eq_to_matrix(eq, variables)
    check(rhs.is_zero_matrix, "unexpected constant")
    fields = [sp.Matrix([N, *Y]) for _, N, Y, _ in terms]
    return variables, fields, A


def projected(k, parameter, verify=False):
    vs, fields, A = equations(k, parameter)
    columns = sp.Matrix.hstack(*A.nullspace())
    check(A*columns == sp.zeros(A.rows, columns.cols), "adjoint kernel")
    check(A.rank() + columns.rank() == len(vs), "rank check")
    check(projected_basis(A).cols == 0, "last test still has a leading value")
    spaces = {}
    for m in range(k + 1):
        labels, F = fields_to_matrix(fields[k-m], vs)
        spaces[m] = list(field_basis(labels, F*columns))
        check(len(spaces[m]) == A.col_join(F).rank() - A.rank(), "image dimension")
    if verify:
        direct_check(k, parameter, fields, vs, columns)
    return spaces


def direct_check(k, parameter, fields, variables, columns):
    from constraint_cost import t
    radius = sp.Symbol("r")
    K = sum((radius**i * term(vacuum_data().subs(t, parameter), i-1)
             for i in range(1, k+1)), sp.zeros(3))
    for j in range(columns.cols):
        mapping = dict(zip(variables, columns[:, j]))
        v = sum((radius**i * F.xreplace(mapping) for i, F in enumerate(fields)),
                sp.zeros(4, 1))
        alpha, beta = adjoint(K, v[0], v[1:, :])
        for eq in list(alpha) + list(beta):
            for powers, c in sp.Poly(eq, radius, *coords).terms():
                check(not c or powers[0] > k, f"unexpected residual in column {j}")
    print(f"  direct adjoint substitution passed for {columns.cols} independent jets")


def equal_span(basis, other):
    polynomials = [sp.Matrix(b) for b in basis + other]
    variables = sp.symbols(f"q0:{len(polynomials)}")
    expression = sum((a*v for a, v in zip(variables, polynomials)), sp.zeros(4, 1))
    M = fields_to_matrix(expression, variables)[1]
    return M.rank() == M[:, :len(basis)].rank() == M[:, len(basis):].rank()


def elementary(a=0, b=0, c=0, d=0):
    return sp.Matrix([a,b,c,d])


def verify_center(spaces):
    N, X, Y, Z = sp.eye(4).columnspace()
    axial = elementary(0, 0, -z, y)
    spin = elementary(0, -y, x, 0)
    leading = [N, x*N, X, Y, Z, axial]
    expected = leading + [(2*y-z)*N, spin]
    check(equal_span(spaces[3], [Y, Z]), "transverse pair")
    check(equal_span(spaces[2], expected), "order-two projection")
    vs, fields, A = equations(2, 0)
    labels, F = fields_to_matrix(fields[0], vs)
    leading_computed = list(field_basis(labels, F*sp.Matrix.hstack(*A.nullspace())))
    check(equal_span(leading_computed, leading), "six leading tests")
    def pair(v):
        return -sp.diff(v[0], y)
    check(all(pair(v) == 0 for v in leading), "counterexample must pass the leading test")
    check(pair((2*y-z)*N) == -2, "wrong additional charge")
    print("  higher coefficients add lapse 2y-z and rotation (-y,x,0)")
    print("  rho = partial_y psi, J = 0 passes all six leading tests and fails the first extra one")


def report():
    for t0, k, profile in [(0, 4, [22, 15, 8, 2, 0]),
                           (1, 3, [19, 11, 4, 0]),
                           (-1, 3, [19, 11, 4, 0]),
                           (sp.Rational(1, 3), 3, [19, 11, 4, 0])]:
        print(f"t = {t0}, through order {k}", flush=True)
        s = projected(k, t0, verify=t0 in (0, 1))
        dims = [len(s[m]) for m in range(k+1)]
        print("  fixed-source codimensions", dims)
        check(dims == profile, "unexpected profile")
        for m in range(k):
            check(equal_span(s[m],s[m]+s[m+1]), "obstructions must be nested")
        if t0 == 0:
            verify_center(s)




def verify_nonzero():
    from constraint_cost import t
    variables, fields, A = equations(3, t)
    active = [j for j in range(len(variables)) if not A[:,j].is_zero_matrix]
    free = sorted(set(range(len(variables))) - set(active))
    rows = (0,1,3,15,17,20,43,45,52,54,61,92,95,97,108,110)
    d = sp.factor(A[list(rows),active].det(method="domain-ge"))
    check(len(active) == 16 and len(free) == 24, "free column count")
    check(sp.expand(d + 1024*t**11*(7*t**2+6)/4782969) == 0, "pivot formula")
    check(min(free) >= 10, "leading value persists")
    print("all real t != 0, constraint pivot", d)
    for m, (rank, determinant) in enumerate([(19,25*t), (11,-2), (4,1), (0,1)]):
        _, M = fields_to_matrix(fields[3-m], variables)
        W = M[:,free]
        rows = list(W.subs(t,1).T.rref()[1])
        cols = list(W[rows,:].subs(t,1).rref()[1])
        pivot = sp.factor(W[rows,cols].det(method="domain-ge"))
        check(len(rows) == rank and sp.expand(pivot-determinant) == 0, "observable pivot")
        check(sp.polys.matrices.DomainMatrix.from_Matrix(W).to_field().rank() == rank,
              "generic rank exceeds claimed bound")
        print(f"  m={m}, rank {rank}, minor {pivot}")


if __name__ == "__main__":
    verify_nonzero()
    report()
