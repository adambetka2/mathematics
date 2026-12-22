from functools import lru_cache
from math import sqrt

import numpy as np
from scipy.optimize import brentq
from scipy.special import ive, roots_chebyu, roots_legendre


def close(got, expected, tol=3e-10):
    np.testing.assert_allclose(got, expected, atol=tol, rtol=tol)


@lru_cache(None)
def rule(order):
    return roots_legendre(order)


def m0(k):
    return 2 * ive(1, k) / k


def moment(k):
    return ive(2, k) / ive(1, k)


def radial(center, sigma, order):
    x, w = rule(order)
    low = np.maximum(-12., -center / sigma)
    half = (12 - low) / 2
    z = low + half * (1 + x)
    r = center + sigma * z
    return r, w * half * sigma * r**3 * np.exp(-z*z/2)


def bridge(beta, s, order=144):
    a = 1 - s
    sigma = sqrt(s*a/beta)
    r, weight = radial(1., sigma, order)
    h, k = beta*r/s, beta*r/a
    weight *= m0(h) * m0(k)
    total = weight.sum()
    close(total / (2*sigma**4*m0(beta)), 1.)
    weight /= total
    m = moment(k)
    dm = 1 - 3*m/k - m*m
    v = weight @ (m*m)
    energy = weight @ ((beta*dm/a)**2 + 3*(m/r)**2)
    cross = weight @ (m * moment(h))
    close(cross, moment(beta))
    return v, energy


def check_paired_lift(beta, q):
    budget = beta*(1 - q*q)

    def balance(s):
        return bridge(beta, s)[1] + bridge(beta, 1-s)[1] - 2*budget

    s = brentq(balance, .0001, .5)
    close(balance(s), 0.)
    z, w = roots_chebyu(96)
    w *= (2/np.pi) * np.exp(beta*(z-1)) / m0(beta)
    close(w.sum(), 1.)
    close(w @ z, q)
    a = 1-s
    d = np.sqrt(a*a+s*s+2*s*a*z)[:, None]
    sigma = sqrt(s*a/beta)
    r, radial_weight = radial(d, sigma, 144)
    j = r*d/sigma**2
    radial_weight *= m0(j) / (2*sigma**4)
    close(radial_weight.sum(axis=1), 1.)

    mj = moment(j)
    score = (r*(1-3*mj/j) - d*mj) / sigma**2

    def axial(t):
        measure = radial_weight * moment(beta*r/(1-t))
        h = (measure * mj).sum(axis=1)
        dh = (measure * score).sum(axis=1)
        radius = d[:, 0]
        return np.array([h/radius, a*s*(radius*dh-h)/radius**3])

    left, right = axial(s), axial(a)
    A, Ap = a*left + s*right
    B, Bp = s*left + a*right
    conditional = w @ (A + z*B) / 2
    close(conditional, q)
    overlap = w @ (B + z*A) / 2
    close(overlap, (bridge(beta, s)[0] + bridge(beta, a)[0]) / 2)
    norm2 = w @ (A*A + 2*z*A*B + B*B) / 4
    energy = w @ (3*(A*A+B*B) + 2*(1-z*z) *
                  (A*Bp+B*Ap + Ap*Ap+Bp*Bp+2*z*Ap*Bp)) / 4
    assert q*q-1e-10 <= norm2 <= 1+1e-10 and overlap >= q-1e-10
    assert 0 < 2*energy <= budget + 1e-10
    for n in (1, 2, 8, 32):
        j = np.arange(n)
        coeff = q**(n-1-j)
        prediction = conditional * (coeff @ (q**j))
        lag = np.abs(j[:, None]-j)
        C = np.where(lag == 0, norm2, overlap*conditional*q**(lag-1))
        close(prediction, n*q**n)
        assert prediction**2 <= coeff @ C @ coeff + 1e-10
        assert 2*energy*(coeff @ coeff) <= beta*(1-q**(2*n)) + 1e-10
    return s, 2*energy/budget


def check_wilson(beta):
    q = moment(beta)
    budget = beta*(1-q*q)
    differences = []
    step = 2e-4
    for s in (.01, .05, .13, .23, .37, .5, .68, .85, .93, .99):
        vm2, vm1, vp1, vp2 = [bridge(beta, s+i*step, 112)[0]
                              for i in (-2, -1, 1, 2)]
        dv = (vm2 - 8*vm1 + 8*vp1 - vp2) / (12*step)
        v, energy = bridge(beta, s, 192)
        assert q*q <= v <= 1 and energy > 0
        differences.append(abs(beta*dv-energy))
    derivative_error = max(differences)
    assert derivative_error < 2e-8

    endpoint_errors = []
    for side, expected in [(0, q*q), (1, 1.)]:
        values = [bridge(beta, abs(side - i*2e-5))[0] for i in (1, 2, 3)]
        endpoint_errors.append(abs(np.dot([3., -3., 1.], values) - expected))
    assert max(endpoint_errors) < 1e-9

    def integrate(order):
        nodes, weights = rule(order)
        return weights @ [bridge(beta, (x+1)/2)[1] for x in nodes] / 2

    coarse, fine = integrate(64), integrate(128)
    close(coarse, fine, 2e-9)
    close(fine, budget, 2e-10)
    s, ratio = check_paired_lift(beta, q)
    print(f"{beta:5g}  {q:.9f}  {derivative_error:.2e}    "
          f"{max(endpoint_errors):.2e}    {abs(fine-budget):.2e}    "
          f"{s:.6f}    {ratio:.7f}")


def check_gaussian():
    n = 127
    indices = np.arange(n+1)
    weights = np.ones(n+1)
    weights[[0, -1]] = .5
    ratios = []
    for q in (.05, .25, .5, .9, .99, .9999):
        beta = q / (1-q*q)
        K = (1+q)/(1-q)
        s, w = rule(128)
        s = (s+1)/2
        a = 1-s
        var_z = a*a + 2*a*s*q + s*s + a*s/beta
        slope = (s + a*q)/var_z
        close(slope*(a+s*q), q)
        close(w @ (slope*slope) / 2, beta*(1-q*q))

        C = q ** np.abs(indices[:, None] - indices[None, :])
        var_rate = weights @ C @ weights / n
        correction = (1+q)**2 * (-np.expm1(n*np.log(q))) / (2*n*(1-q)**2)
        close(var_rate, K-correction)
        assert 0 < var_rate <= K
        innovations = np.eye(n+1)[1:] - q*np.eye(n+1)[:-1]
        close(innovations @ C @ innovations.T, (1-q*q)*np.eye(n))
        cov = C @ innovations.sum(axis=0)
        close((cov[:-1]+cov[1:])/2,
              (1+q) - (1+q)**2 * q**indices[:-1]/2)
        close(K*beta*(1-q)**2, q)
        ratio = sqrt(K*beta) * (1-q*q)/(2*q)
        close(ratio, (1+q)/(2*sqrt(q)))
        ratios.append(ratio)
    assert np.all(np.diff(ratios) < 0) and 1 <= ratios[-1] < 1+2e-9
    print(f"Gaussian AR(1) bridge, innovations and susceptibility passed at "
          f"{len(ratios)} correlations. Bound (7) exact. Ratio for (6) at q=0.9999: {ratios[-1]:.12f}")


if __name__ == "__main__":
    print("S^3 Wilson bridge. Absolute errors, paired time and energy fraction.")
    print(" beta  q            beta*v'-e   endpoints   integral    s           2E/budget")
    for coupling in (.5, 2., 10., 40.):
        check_wilson(coupling)
    check_gaussian()
