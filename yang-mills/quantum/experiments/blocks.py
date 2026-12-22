from sympy import Matrix, Rational, eye


def certificate(G, H, B, K, C, d, eps):
    if not (0 < d <= 1 and 0 <= eps < 1):
        raise ValueError("Expected 0 < d <= 1 and 0 <= eps < 1")
    cost = (1 - eps)**2 * G - d**2 * C.T * H * C
    residual = (eps**2 - 1) * G + B * C + C.T * B.T - C.T * K * C
    return cost.is_positive_semidefinite, residual.is_positive_semidefinite


def correlations(T, F, J):
    return F.T * F, J.T * J, F.T * J - F.T * T * J, J.T * J - 2*J.T * T * J + J.T * T**2 * J


def check():
    F = Matrix([[0, 0, 0], [1, 1, 2], [1, -1, 0], [0, 0, 0]])
    J = Matrix([[0, 0, 0], [1, 0, 1], [0, 1, 1], [0, 0, 0]])
    C = Matrix([[12, 12, 24], [8, -8, 0], [0, 0, 0]]) / 9
    d, eps = Rational(1, 2), Rational(1, 3)
    reference = None
    for mu in (d, Rational(1, 1000), Rational(1, 10**12)):
        T = Matrix.diag(1, 1 - d, Rational(1, 4), 1 - mu)
        data = correlations(T, F, J)
        if reference is None:
            reference = data
        assert data == reference
        assert data[0].rank() == data[1].rank() == 2
        assert certificate(*data, C, d, eps) == (True, True)
        assert (eye(4) - T) * J * C == (1 - eps) * F
        extra = eye(4)[:, 3]
        assert (eye(4) - T) * extra == mu * extra
        full = correlations(T, F.row_join(extra), J.row_join(extra))
        Cfull = Matrix.diag(C, (1 - eps) / mu)
        assert certificate(*full, Cfull, d, eps) == (mu >= d, True)
        assert certificate(*full, Cfull, mu, eps) == (True, True)
        print(f"mu={mu}  visible d=1/2 passes  full d=1/2 passes={mu >= d}  sharp full d={mu}")


if __name__ == "__main__":
    check()
