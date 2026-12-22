from itertools import combinations, product
from math import pi, sqrt

import numpy as np
import sympy as sp
from scipy.linalg import eigh, eigh_tridiagonal

from weak_box import adj, basis, group, inv, mul, one, word

rng = np.random.default_rng(873612)


def signed_frame():
    q = sp.Matrix(sp.symbols("q:4"))
    a, b, c, d = q
    v = sp.Matrix([[-b, a, -d, c], [-c, d, a, -b], [-d, -c, b, a]]) / 2

    def grad(g):
        return (v * sp.Matrix([sp.diff(g, x) for x in q])).expand()

    def jac(x):
        return (x.jacobian(q) * v.T).expand()

    def lap(g):
        return sp.expand(sp.trace(jac(grad(g))))

    ell = a + b * d / 2 - c**2 / 3
    f = b + a * c - b**2 + d * b * c
    score = grad(ell)
    potential = sp.expand(lap(ell) + score.dot(score))

    def gen(g):
        return sp.expand(-lap(g) - 2 * score.dot(grad(g)))

    h = grad(f)
    ah = h.applyfunc(gen)
    daf = grad(gen(f))
    m = jac(score)
    n = jac(h)
    k = (m - m.T) / 2
    sym = (m + m.T) / 2
    hessian = jac(grad(potential))
    assert (daf - ah + 2 * m * h).expand() == sp.zeros(3, 1)
    assert (m.applyfunc(gen) + hessian - 2 * m * m.T).expand() == sp.zeros(3, 3)
    terms = [
        daf.dot(daf),
        ah.dot(ah),
        2 * h.dot(hessian * h),
        4 * ((m * h).dot(m * h) - (m.T * h).dot(m.T * h)),
        -4 * ah.dot(k * h),
        -4 * sp.trace(sym * n * n.T),
    ]
    fn = sp.lambdify(tuple(q), [ell, *terms], "numpy", cse=True)

    def integral(size):
        u, weight = np.polynomial.legendre.leggauss(size)
        t = 2 * pi * np.arange(2 * size) / (2 * size)
        u, t, p = np.meshgrid((1 + u) / 2, t, t, indexing="ij")
        vals = np.array(
            fn(
                np.sqrt(u) * np.cos(t),
                np.sqrt(u) * np.sin(t),
                np.sqrt(1 - u) * np.cos(p),
                np.sqrt(1 - u) * np.sin(p),
            )
        )
        wt = weight[:, None, None] * np.exp(2 * vals[0])
        return (vals[1:] * wt).sum((1, 2, 3)) / wt.sum()

    v1 = integral(16)
    v2 = integral(24)
    np.testing.assert_allclose(v1, v2, atol=2e-12, rtol=0)
    err = abs(v2[0] - v2[1:].sum())
    assert err < 2e-12
    assert min(abs(v2[3:])) > 1e-6
    print(
        "Signed frame identity. Auxiliary SU(2) vacuum, both differentiated equations exact."
    )
    print(
        "  LHS, kinetic, magnetic, order, skew, contraction:", *(f"{x:.8f}" for x in v2)
    )
    print(f"  integrated residual {err:.2e}")


def torus(n=5):
    sites = list(product(range(n), repeat=3))
    links = [(x, i) for x in sites for i in range(3)]
    index = {x: i for i, x in enumerate(links)}

    def shift(x, i):
        return tuple((a + (i == j)) % n for j, a in enumerate(x))

    def faces():
        for x in sites:
            for i, j in combinations(range(3), 2):
                yield (
                    x,
                    i,
                    j,
                    [
                        index[k]
                        for k in [(x, i), (shift(x, i), j), (shift(x, j), i), (x, j)]
                    ],
                )

    plaq = list(faces())
    modes = 4 * (np.sin(np.array(sites) * pi / n) ** 2).sum(axis=1)
    flat_trace = 6 * np.sqrt(modes).sum() / sqrt(8)
    ident = np.eye(3)
    for noise in [0.0, 0.04, 0.2]:
        u = np.array([group(noise * xi) for xi in rng.normal(size=(len(links), 3))])
        g = np.zeros((3 * len(links), 3 * len(sites)))
        for l, (x, i) in enumerate(links):
            for y, block in [(x, -ident), (shift(x, i), adj(u[l]))]:
                kk = sites.index(y)
                g[3 * l : 3 * l + 3, 3 * kk : 3 * kk + 3] = block
        h = rng.normal(size=g.shape[0])
        if noise:
            h -= g @ np.linalg.solve(g.T @ g, g.T @ h)
        else:
            h -= g[:, 3:] @ np.linalg.solve(g[:, 3:].T @ g[:, 3:], g[:, 3:].T @ h)
        assert np.linalg.norm(g.T @ h) < 1e-10
        h = h.reshape(-1, 3)
        hs = h.reshape(-1, 3, 3)
        rough = sum(np.linalg.norm(g @ hs[:, i, :].ravel()) ** 2 for i in range(3))
        jacobian = np.zeros((4 * len(plaq), 3 * len(links)))
        loopcost = field = quadratic = curl = 0.0
        for k, (x, i, j, edges) in enumerate(plaq):
            factors = list(u[edges])
            for z in [2, 3]:
                factors[z] = inv * factors[z]
            hol = word(factors)
            if i == 0:
                loopcost += (
                    np.linalg.norm((adj(hol) - ident) @ hs[sites.index(x)].T) ** 2
                )
            field += np.linalg.norm(hol - one) * np.sum(h[edges] ** 2)
            a, b, c, d = edges
            curl += np.sum((h[a] + adj(u[a]) @ h[b] - adj(u[d]) @ h[c] - h[d]) ** 2)
            deriv = []
            for z, l in enumerate(edges):
                pieces = []
                for t in range(3):
                    r = mul(basis[t], u[l])
                    rr = inv * r if z >= 2 else r
                    pieces.append(rr)
                    varied = factors.copy()
                    varied[z] = rr
                    jacobian[4 * k : 4 * k + 4, 3 * l + t] = word(varied) / sqrt(2)
                deriv.append(h[l] @ np.array(pieces))
                quadratic += hol[0] * np.sum(h[l] ** 2) / 4
            for z, w in combinations(range(4), 2):
                varied = factors.copy()
                varied[z], varied[w] = deriv[z], deriv[w]
                quadratic -= 2 * word(varied)[0]
        assert loopcost <= 16 * rough + 1e-8
        assert abs(curl - rough) <= 2 * field + 1e-8
        assert abs(2 * quadratic - rough / 2) <= 3 * field + 1e-8
        e = np.sqrt(np.maximum(eigh(jacobian.T @ jacobian, eigvals_only=True), 0)).sum()
        if noise == 0:
            assert abs(e - flat_trace) < 1e-4
        heat = np.sqrt(np.maximum(eigh(g.T @ g, eigvals_only=True), 0)).sum()
        assert heat + 1e-6 >= 3 * np.sqrt(modes).sum()
        print(
            f"  torus {n} noise {noise:.2f} tr|J|/site {e / len(sites):.7f} "
            f"max allowed 1, magnetic ratio {abs(2 * quadratic - rough / 2) / (3 * field or 1):.5f} "
            f"return ratio {loopcost / (16 * rough):.5f}"
        )
    print(f"  flat reference per site {flat_trace / len(sites):.7f}")


def one_face():
    print("One square, scaled physical gap and scaled vacuum energy")
    print("  b          gap/sqrt(b)       ground/sqrt(b)")
    for b in [1, 16, 256, 4096, 65536, 1048576]:

        def spectrum(n, b=b):
            x = np.arange(n)
            return eigh_tridiagonal(
                x * (x + 2) + b,
                np.full(n - 1, -b / 2),
                select="i",
                select_range=(0, 1),
                eigvals_only=True,
            ) / sqrt(b)

        pair = spectrum(512)
        np.testing.assert_allclose(pair, spectrum(768), atol=1e-9, rtol=0)
        print(f"  {b:7}     {pair[1] - pair[0]:.7f}         {pair[0]:.7f}")
    print(f"  harmonic    {sqrt(8):.7f}         {3 / sqrt(2):.7f}")
    assert abs(pair[1] - pair[0] - sqrt(8)) < 0.002


if __name__ == "__main__":
    signed_frame()
    torus()
    one_face()
