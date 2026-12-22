import numpy as np
from scipy.linalg import eigh


def radial(G, squared=False, cutoff=64):
    n = np.arange(cutoff, dtype=float)
    k = n * (n + 2)
    a = n[1:-1]
    c0 = np.diag(np.ones(cutoff - 1) / 2, 1)
    c0 += c0.T
    c1 = np.diag(np.sqrt(a * (a + 3) / ((a + 1) * (a + 2))) / 2, 1)
    c1 += c1.T
    X = np.zeros((cutoff - 1, cutoff))
    X[:, 1:] = np.diag(-np.sqrt(k[1:]) / 2)
    B = np.zeros_like(X)
    for i in range(cutoff):
        if i + 1 < cutoff:
            B[i, i] = -np.sqrt((i + 3) / (i + 1)) / 4
        if i > 1:
            B[i - 2, i] = np.sqrt((i - 1) / (i + 1)) / 4
    b = G * G
    h0 = np.diag(k) - b * (c0 @ c0 if squared else c0)
    h1 = np.diag(k[1:]) - b * (c1 @ c1 if squared else c1)
    F = b * (c1 @ B + B @ c0 if squared else B)
    assert np.max(np.abs(h1 @ X - X @ h0 - F)) < 3e-10
    assert np.max(np.abs((X.T @ B + B.T @ X) * (4/3) - c0)) < 2e-12
    e, U = eigh(h0, driver="evd")
    m, V = eigh(h1, driver="evd")
    m -= e[0]
    e -= e[0]
    assert m[0] > 1/3
    return e, m, U, V.T @ X @ U, V.T @ B @ U, V.T @ F @ U, U.T @ c0 @ U


def pair_check(G, T, R, cutoff=64):
    e, m, _, X, B, F, w = radial(G, cutoff=cutoff)
    u = T / 2
    assert R <= u
    mu, lam = m[:, None], e[None, :]
    def integrated(width):
        rate = np.abs(mu - lam)
        coeff = np.full_like(rate, width)
        np.divide(-np.expm1(-width * rate), rate, out=coeff, where=rate > 0)
        return F * coeff * np.exp(-(u - width) * lam - width * np.minimum(mu, lam))
    z = integrated(R)
    b = B * np.exp(-u * e)
    Y = X * np.exp(-u * e)
    tail = X * np.exp(-R * mu - (u - R) * lam)
    assert np.max(np.abs(z + tail - Y)) < 1e-10
    Z = F * np.exp(-u * e)
    A = Y.T @ Y - (Y.T @ Z + Z.T @ Y) / 3
    assert np.max(np.abs(A - np.diag(A.diagonal()))) < 1e-9
    current = Z.T @ Y - Y.T @ Z
    expect = -(G ** 2 / 4) * (e[:, None] - e[None, :]) * w
    expect *= np.exp(-u * (e[:, None] + e[None, :]))
    assert np.max(np.abs(current - expect)) < 1e-9
    state = (4/3) * (z.T @ b[:, 0] + b.T @ z[:, 0])
    corr = np.sum(np.exp(-T * e[1:]) * w[1:, 0] ** 2)
    appr = np.sum(state[1:] ** 2)
    weights = B[:, 0] ** 2
    kernel = -np.expm1(-2 * R * m) / m
    g0, g1, g2 = [np.sum(weights * np.exp(-(T - k * R) * m) * kernel**k)
                  for k in range(3)]
    wick = (4 * G * G / 3)**2 / 3 * (g0 * g2 + g1 * g1)
    assert abs(np.linalg.norm(Y[:, 0] - z[:, 0]) - np.linalg.norm(tail[:, 0])) < 2e-11
    return np.array([corr, appr, wick, appr - wick, np.linalg.norm(tail[:, 0])])


def sign_check(G, squared, cutoff):
    e, m, U, *_ = radial(G, squared, cutoff)
    theta = np.pi * np.arange(1, 8192) / 8192
    phi = np.sqrt(2 / 8192) * np.sin(theta[:, None] * np.arange(1, cutoff+1)) @ U
    f = np.clip(2 * np.cos(theta), -1, 1)
    overlap = phi.T @ (f * phi[:, 0])
    var = np.sum(overlap[1:]**2)
    assert var <= 1 + 1e-11
    if squared:
        assert abs(overlap[0]) < 0.02
    return np.array([e[1], m[0], var, np.sum(np.exp(-e[1:]) * overlap[1:]**2)])


if __name__ == "__main__":
    print("One SU(2) square. Electric time, centered w. Wilson G=2, T=1.6.")
    print("      R        direct        paired       crossed   fourth cumul.   tail norm")
    for R in [0.1, 0.25, 0.5, 0.75]:
        y = pair_check(2., 1.6, R)
        np.testing.assert_allclose(y, pair_check(2., 1.6, R, 96), rtol=1e-7, atol=1e-12)
        print(f"{R:7.3f} " + " ".join(f"{z:13.6e}" for z in y))
    print("Clipped sign. Electric time 1. l=1 is the intermediate triplet.")
    print("potential     G       singlet           l=1       variance    correlation")
    for squared in [False, True]:
        for G in [2, 4, 6, 8, 10, 12]:
            y = sign_check(G, squared, 64)
            z = sign_check(G, squared, 96)
            np.testing.assert_allclose(y[:2], z[:2], rtol=1e-5, atol=1e-10)
            np.testing.assert_allclose(y[2:], z[2:], rtol=1e-4, atol=3e-6)
            print(f"{'squared' if squared else 'Wilson':10s} {G:4d} " +
                  " ".join(f"{x:13.6e}" for x in z))
    print("Commutator, plaquette Ward, time integral, energy, current and truncation checks passed.")
