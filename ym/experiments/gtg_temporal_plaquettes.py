"""Deterministic checks for the temporal plaquette and stress shell formulas.

No gauge configurations are sampled from a Yang-Mills measure. The matrix
examples check identities at individual inputs. The shell checks use positive
model spectra with independently specified edges.
"""
from __future__ import annotations

import math

import numpy as np
from scipy.integrate import quad
from scipy.special import kve, logsumexp, roots_genlaguerre, roots_jacobi, roots_legendre


def dagger(u: np.ndarray) -> np.ndarray:
    return u.conj().swapaxes(-2, -1)


def shift(u: np.ndarray, direction: int) -> np.ndarray:
    return np.roll(u, -1, axis=direction)


def plaq(u: np.ndarray, i: int, j: int) -> np.ndarray:
    a, b = u[..., i, :, :], u[..., j, :, :]
    return a @ shift(b, i) @ dagger(shift(a, j)) @ dagger(b)


def advance(u: np.ndarray) -> np.ndarray:
    return np.stack([plaq(u, 3, i) @ u[..., i, :, :] for i in range(4)], axis=-3)


def read(u: np.ndarray) -> np.ndarray:
    # A commutator and a signed combination of orientations. The latter is
    # only a test polynomial. It is not a calibrated physical stress lift.
    p, q = plaq(u, 0, 1), plaq(u, 0, 2)
    tr = lambda a: a.trace(axis1=-2, axis2=-1).real / a.shape[-1]
    return np.stack([1 - tr(p @ q @ dagger(p) @ dagger(q)),
                     sum(tr(plaq(u, i, 3)) - tr(plaq(u, i, (i + 1) % 3))
                         for i in range(3))])


def gauge_check(n: int) -> float:
    rng = np.random.default_rng(12811 + n)
    shape = (4, 4, 4, 4, 4, n, n)
    q, _ = np.linalg.qr(rng.normal(size=shape) + 1j * rng.normal(size=shape))
    q[..., 0] *= np.linalg.det(q).conj()[..., None]
    a = advance(q)
    err = max(np.max(np.abs(a[..., 3, :, :] - q[..., 3, :, :])),
              np.max(np.abs(read(a) - read(shift(q, 3)))),
              np.max(np.abs(read(advance(a)) - read(shift(shift(q, 3), 3)))))
    assert err < 2e-12
    return float(err)


def shell(x: float) -> tuple[float, float]:
    """Return t^2 Q for one shell with x=tm and a cancellation residual.

    Substitute tE=x+s and drop the common exponential exp(-x).
    """
    def radial(j: int, power: int) -> float:
        def integrand(s: float) -> float:
            return (math.exp(-s) * (s + x)**j * (s*(s + 2*x))**(power/2))
        return quad(integrand, 0, math.inf, epsabs=2e-12, epsrel=3e-13, limit=200)[0]

    l, u, v = (radial(j, 5) for j in (1, 2, 3))
    signed = v - 13*u + 35*l
    positive = 15*x**4 * radial(1, 1)
    residue = abs(signed - positive)/(v + 13*u + 35*l)
    radial_residue = abs(u - 7*l - x**2 * radial(0, 5))/(u + 7*l)
    assert max(residue, radial_residue) < 3e-12
    assert -1e-10 <= signed/l <= x*x + 1e-9
    return positive/l, max(residue, radial_residue)


def stencil_check() -> float:
    # Both orientations of relative transfer modes occur at finite period.
    ratios = np.array([0.71, 0.99, 1.0, 1.012, 1.27])
    w = np.array([0.14, 0.27, 0.10, 0.20, 0.29])
    err = 0.0
    for s in (1, 2, 4, 13):
        for k in range(1, 7):
            h = 7.0
            d = h*(1-ratios)
            a = h/s*(1-ratios**s)
            bd = s/h*k*(1+ratios**(-s*k))*(1+a**(2*k+2))
            assert np.all(np.abs(d**k - a**k) <= bd + 2e-12)
            direct = w @ d**k
            shifted = h**k * math.fsum(
                (-1)**j * math.comb(k, j) * (w @ ratios**j) for j in range(k+1))
            err = max(err, abs(shifted-direct)/(h**k * 2**k))
    assert err < 5e-14
    return err


def mixture(t: float, pole: bool) -> float:
    # P = t^-8 for a continuous density proportional to m dm.
    # An additional null pole contributes t^-6 to P and zero to the numerator.
    def moment(k: int) -> float:
        return math.fsum(math.prod(range(a, a+k)) * t**(-a-k)
                         for a in ((6, 8) if pole else (8,)))
    l, u, v = map(moment, (1, 2, 3))
    value = (t*t*v - 13*t*u + 35*l)/(t*t*l)
    target = 64/(6*t**4 + 8*t**2) if pole else 8/t**2
    assert math.isclose(value, target, rel_tol=2e-9, abs_tol=1e-18)
    return value


def curl_control(s: float, t: float, n: int, smear: bool = True) -> float:
    """Return t² times the measured curl excess for dν₂=m^(s-1) dm.

    Use tE and x=r²/E² as integration coordinates. The unsmeared law
    becomes a product of gamma(8+s) and beta(7/2,1+s/2) distributions.
    """
    e, we = roots_genlaguerre(n, 7+s)
    z, wx = roots_jacobi(n, s/2, 2.5)
    x = (z+1)/2
    w = np.outer(we, wx)
    e2 = e[:, None]**2
    r2 = e2*x
    if smear:
        a, wa = roots_legendre(n)
        a = (a+1)/2
        wa *= a**2 * np.exp(-1/(1-a*a))
        # Fourier transform of a fixed compact smooth radial bump.
        arg = np.sqrt(r2)[..., None]*a/(math.pi*t)
        w *= (np.sinc(arg) @ (wa/wa.sum()))**2
    w /= w.sum()
    temporal = np.sum(w*e2)
    spatial = np.sum(w*r2)
    excess = temporal - spatial
    direct = np.sum(w * e2 * (1-x))
    assert math.isclose(excess, direct, rel_tol=1e-12)
    if not smear:
        assert math.isclose(excess, (8+s)*(2+s), rel_tol=5e-12)
    return float(excess)


def sparse_shells(n: int) -> tuple[float, float, float]:
    """The very sparse spectrum in section 7 of the curl note, without smearing.

    Compute logs so both the large spacings and tiny mass weights fit.
    The kernel divided by its value at zero is u³ K₃(u) / 8.
    """
    ml = [-8*math.log(2)]
    for j in range(2, n+7):
        ml.append(2*ml[-1] + j/2*math.log(2))
    tlog = math.log(-24*ml[n-1]) - ml[n-1]
    shift = []
    for j, lm in enumerate(ml, 1):
        lu = tlog + lm
        if lu > 19:  # exponential suppression exceeds all displayed scales
            continue
        if lu < -20:
            lk = 0.  # the small-u error is of order u²
        else:
            u = math.exp(lu)
            lk = 3*lu + math.log(kve(3, u)/8) - u
        shift.append((lm, lk - j*math.log(2)))
    def moment(p: int) -> float:
        return float(logsumexp([p*lm+l for lm, l in shift]))

    lg = moment(4)-moment(2)
    if n >= 3:
        assert abs(lg-2*ml[n]) < 1e-8
    assert 4*tlog + lg > 0
    return tlog/math.log(10), -lg/tlog, (4*tlog+lg)/math.log(10)


def main() -> None:
    print("worst two-shift error", max(gauge_check(n) for n in (2, 3, 4)))
    print("signed transfer stencil error", stencil_check())
    print("worst shell residual", max(shell(x)[1] for x in (0, 0.02, 0.3, 1, 4, 35, 128)))
    print("t       Q[unit mass]       Q[continuum]        Q[pole + continuum]")
    for t in (2., 8., 32., 128., 512.):
        print(f"{t:3g}     {shell(t)[0]/t**2:15.10g}     {mixture(t,False):15.10g}"
              f"         {mixture(t,True):15.10g}")

    print("s       unsmeared t²G     fixed bump t²G at t=8,32,128")
    for s in (0.01, 0.1, 1., 2.):
        exact = curl_control(s, 1., 42, False)
        data = [curl_control(s, t, 64) for t in (8., 32., 128.)]
        check = [curl_control(s, t, 36) for t in (8., 32., 128.)]
        assert np.allclose(data, check, rtol=2e-10, atol=1e-11)
        assert abs(data[-1]-exact) <= 0.01
        print(f"{s:4g}   {exact:13.6f}    " + "   ".join(f"{x:12.6f}" for x in data))

    print("j    log10 t     -log G / log t    log10(t⁴G)")
    for j in (2, 4, 6, 8, 10, 12):
        log_t, power, ratio = sparse_shells(j)
        print(f"{j:2d}   {log_t:9.1f}    {power:12.8f}    {ratio:11.5f}")


if __name__ == "__main__":
    main()
