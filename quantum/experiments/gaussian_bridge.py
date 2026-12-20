"""Deterministic checks for GaussianBridge.md using NumPy and SciPy.

Run from math with uv run python -B quantum/experiments/gaussian_bridge.py.  The Wilson example
uses one unprojected SU(2) link with Haar marginals and f(y) = 2 Re(y).
All integrals below use quadrature. No sampled paths or external data.
"""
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
    """Haar average exp(k*(x_0-1)). Quadrature nodes have k>0."""
    return 2 * ive(1, k) / k


def moment(k):
    return ive(2, k) / ive(1, k)


def radial(center, sigma, order):
    """Radial volume times the centered Gaussian, truncated at 12 sigmas."""
    x, w = rule(order)
    low = np.maximum(-12., -center / sigma)
    half = (12 - low) / 2
    z = low + half * (1 + x)
    r = center + sigma * z
    return r, w * half * sigma * r**3 * np.exp(-z*z/2)


def bridge(beta, s, order=144):
    """Return v_s, the ambient gradient energy and a cross moment."""
    a = 1 - s
    sigma = sqrt(s*a/beta)
    r, weight = radial(1., sigma, order)
    h, k = beta*r/s, beta*r/a
    weight *= m0(h) * m0(k)
    total = weight.sum()
    # Heat-kernel composition, including the 2*pi^2 surface area of S^3.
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
    """Reconstruct g from the conditional Gaussian, including both gradients."""
    budget = beta*(1 - q*q)

    def balance(s):
        return bridge(beta, s)[1] + bridge(beta, 1-s)[1] - 2*budget

    s = brentq(balance, .0001, .5)
    close(balance(s), 0.)
    # z = x.y has Haar weight (2/pi)*sqrt(1-z^2) before the Wilson tilt.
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

    # At given endpoints, the Gaussian has mean a*x+s*y of length d.
    # Given its radius r, the axial cosine has mean m(j) and second
    # moment 1-3*m(j)/j. Differentiate in d by the Gaussian score.
    mj = moment(j)
    score = (r*(1-3*mj/j) - d*mj) / sigma**2

    def axial(t):
        measure = radial_weight * moment(beta*r/(1-t))
        h = (measure * mj).sum(axis=1)
        dh = (measure * score).sum(axis=1)
        radius = d[:, 0]
        return np.array([h/radius, a*s*(radius*dh-h)/radius**3])

    left, right = axial(s), axial(a)
    # g = A(z) x_0 + B(z) y_0, primes denote z derivatives.
    A, Ap = a*left + s*right
    B, Bp = s*left + a*right
    conditional = w @ (A + z*B) / 2  # Jg = conditional*f by rotation symmetry
    close(conditional, q)
    overlap = w @ (B + z*A) / 2
    close(overlap, (bridge(beta, s)[0] + bridge(beta, a)[0]) / 2)
    # Orientation averages E[x_0^2]=1/4 and E[x_0*y_0]=z/4.
    norm2 = w @ (A*A + 2*z*A*B + B*B) / 4
    energy = w @ (3*(A*A+B*B) + 2*(1-z*z) *
                  (A*Bp+B*Ap + Ap*Ap+Bp*Bp+2*z*Ap*Bp)) / 4
    assert q*q-1e-10 <= norm2 <= 1+1e-10 and overlap >= q-1e-10
    assert 0 < 2*energy <= budget + 1e-10
    # Block lift for one eigenmode. At lag k>0, <Rg,T^(k-1)Jg>
    # is the covariance of two edge readings.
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
    # Independent five-point derivative of v. Evaluate the energy separately
    # at higher radial order so its agreement is not a quadrature identity.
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

    # Quadratic extrapolation from inside the interval at each endpoint.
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
    """Scalar Gaussian chain with stationary variance one, f(y)=y."""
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
        slope = (s + a*q)/var_z  # Gaussian regression of Y on Z_s
        close(slope*(a+s*q), q)
        close(w @ (slope*slope) / 2, beta*(1-q*q))

        # Y = sum_i (X_i+X_{i+1})/2. Verify the finite susceptibility
        # and the innovation covariance by direct Toeplitz multiplication.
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
        close(K*beta*(1-q)**2, q)  # sharp time-symmetric bound (7)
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
