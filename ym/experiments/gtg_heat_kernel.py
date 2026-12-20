"""Direct checks of the continuous Wilson-flow convention and its cutoff term.

The input for the derivative check is a prescribed small field. The lattice
heat calculation is a covariance integral, with no Monte Carlo samples.
"""
from __future__ import annotations

import math

import numpy as np
from scipy.integrate import quad
from scipy.special import i0e, i1e

from gtg_rigidity_flexibility_probe import (
    qexp_im, su2_grad_P, su2_gtg_observables, su2_wilson_flow_rk3_step,
)


def curl(a: np.ndarray, i: int, j: int) -> np.ndarray:
    return (np.roll(a[..., j, :], -1, axis=i) - a[..., j, :]
            - np.roll(a[..., i, :], -1, axis=j) + a[..., i, :])


def generator(f: np.ndarray) -> np.ndarray:
    return sum(np.roll(f, 1, axis=i) + np.roll(f, -1, axis=i) - 2*f
               for i in range(4))


def check_flow() -> tuple[float, float, float]:
    a = np.random.default_rng(12871).standard_normal((4, 4, 4, 4, 4, 3))/4
    eps = 2.e-5
    u, u0 = qexp_im(eps*a), qexp_im(-eps*a)
    z = (su2_grad_P(u)-su2_grad_P(u0))/(2*eps)
    pairs = [(i, j) for i in range(4) for j in range(i+1, 4)]
    f = {p: curl(a, *p) for p in pairs}
    force_error = max(np.max(np.abs(curl(z, *p)-generator(f[p]))) for p in pairs)
    ds = 0.035
    b = (su2_wilson_flow_rk3_step(u, ds)[..., 1:]
         - su2_wilson_flow_rk3_step(u0, ds)[..., 1:])/(2*eps)
    def step(v: np.ndarray) -> np.ndarray:
        g = generator(v)
        return v + ds*g + ds**2/2*generator(g) + ds**3/6*generator(generator(g))

    step_error = max(np.max(np.abs(curl(b, *p)-step(f[p]))) for p in pairs)
    p = [(pairs[i], pairs[-i-1]) for i in range(3)]
    cj = np.mean([2*np.sum(np.cross(f[i], f[j])**2, axis=-1) for i, j in p])
    cm = (su2_gtg_observables(u)[1]+su2_gtg_observables(u0)[1])/(2*eps**4)
    comm_error = abs(cm/cj-1)
    assert max(force_error, step_error, comm_error) < 1.e-7
    return force_error, step_error, comm_error


def variance(s: float) -> float:
    return s**2/2*i0e(4*s)**4


def clover_variance(s: float) -> float:
    # Schwinger parameter r = 2*s/z splits the four momentum angles.
    def density(z: float) -> float:
        if z == 0:
            return 0.
        x = 4*s/z
        a, b = i0e(x), i1e(x)
        return 4*s**3/z**2 * (b/x) * ((a+b)/2) * a**2

    return quad(density, 0., 1., epsabs=1.e-16, epsrel=2.e-13)[0]


def check_clover_symbol(s: float = .25, n: int = 48) -> None:
    # A direct independent 4D midpoint grid. Only the undefined zero mode
    # requires care, so symmetrize over the six planes before summing.
    q = 4*np.sin(math.pi*(np.arange(n)+.5)/n)**2
    xs = [q.reshape((1,)*j + (n,) + (1,)*(2-j)) for j in range(3)]
    result = 0.
    for q0 in q:
        qs = [q0] + xs
        lam = sum(qs)
        w = sum((x+y)*(1-x/4)*(1-y/4) for i, x in enumerate(qs) for y in qs[i+1:])/6
        result += np.mean(w*np.exp(-2*s*lam)/lam)
    value = s**2*result/n
    assert math.isclose(value, clover_variance(s), rel_tol=1.e-7), value


def verify_heat(s: float, n: int = 8192) -> None:
    x = 4*s
    # Angular integral and its first moment without using Bessel functions.
    def moment(j: int) -> float:
        def integrand(a: float) -> float:
            q = 2*math.sin(a/2)**2
            return q**j*math.exp(-x*q)
        return quad(integrand, 0., math.pi, epsabs=1.e-15, epsrel=2.e-13)[0]/math.pi
    w = [moment(j) for j in range(3)]
    np.testing.assert_allclose(w[0]-(1+2*x)*w[1]+x*w[2], 0, atol=1e-14)
    assert (32*x+1)*w[0] <= 64*x*x*w[1]
    # The four momentum directions factor after summing equal face variances.
    q = 4*np.sin(math.pi*np.arange(n)/n)**2
    v = s**2/2*np.mean(np.exp(-2*s*q))**4
    assert math.isclose(v, variance(s), rel_tol=2.e-13)
    assert math.isclose(s**2/2*w[0]**4, v, rel_tol=2.e-13)
    assert 3*variance(4*s)**2 <= 128*x*(v**2-variance(4*s)**2)


def improved_variance(s: float, n: int = 8192) -> float:
    # Each of eight neighbors has weight 1/16, the center has weight 1/2.
    lam = 4*np.sin(math.pi*np.arange(n)/n)**2
    a, d, e = (np.mean(lam**j*np.exp(-2*s*lam)) for j in range(3))
    return s**2/2*(a**4 - 4*d*a**3/8 + (4*e*a**3+12*d*d*a*a)/256)


def check_stencils() -> None:
    print("s    s^2 times one-step loss after first-order improvement")
    for s in (1., 4., 16., 64., 256., 1024.):
        loss = s*s*(1-(improved_variance(4*s)/improved_variance(s))**2)
        print(f"{s:6g}   {loss:15.10f}")
    assert abs(loss-45/4096) < 3.e-5
    # Cancel the Jacobian in four coordinates. Compute the angular integral
    # directly at both infinite order and a sequence of finite orders.
    for s in (.25, .75, 1., 2., 4., 16., 64.):
        def relative(order: int | None) -> float:
            def angular(k: float) -> float:
                t = math.sin(k/2)**2
                if order is None:
                    return math.exp(-8*s*t)*math.cos(k/2)
                term, value = 1., 1.
                for j in range(1, order+1):
                    term *= t*(j-1.25)/j
                    value += term
                return math.exp(-8*s*t)*value**2
            a = quad(angular, 0., math.pi, epsabs=1.e-14, epsrel=2.e-13)[0]/math.pi
            return 64*math.pi**2*s*s*a**4

        exact = math.erf(math.sqrt(8*s))**4
        assert math.isclose(relative(None), exact, abs_tol=3.e-14)
        values = [relative(j) for j in (0, 1, 2, 4, 8, 16, 32)] + [exact]
        assert all(b <= a + 5.e-14 for a, b in zip(values, values[1:]))
        m = math.ceil(3*s/math.log(2))
        err = abs(relative(m)-1.)
        assert err < (1+s*s)*math.exp(-3*s)+5.e-14
        print(f"s={s:5g}  order={m:3d}  relative variance error={err:.4e}")


def main() -> None:
    print("Force, RK3 and commutator errors", check_flow())
    print("s    v(s)/v(infinity)    C_scaled(4s)/C_scaled(s)     s times loss")
    for s in (.25, .4, .8, 1., 2., 4., 16., 64., 256., 1024.):
        verify_heat(s)
        ratio = (variance(4*s)/variance(s))**2
        loss = s*(1-ratio)
        print(f"{s:6g}   {variance(s)*128*math.pi**2:13.9f}    {ratio:19.12f}    {loss:14.10f}")
    assert abs(loss-3/16) < 3.e-5
    print("Scaled ratio at 0.8 versus 0.4", (variance(.8)/variance(.4))**2)
    check_stencils()
    check_clover_symbol()
    print("s    v_cl(s)/v(infinity) C_scaled(4s)/C_scaled(s)     s times gain")
    for s in (.25, .4, .8, 1., 2., 4., 16., 64., 256., 1024.):
        v = clover_variance(s)
        ratio = (clover_variance(4*s)/v)**2
        gain = s*(ratio-1)
        print(f"{s:6g}   {v*128*math.pi**2:13.9f}    {ratio:19.12f}    {gain:14.10f}")
    assert abs(gain-1/16) < 3.e-5
    assert abs(s*(v*128*math.pi**2-1)+1/24) < 3.e-5
    print("Gaussian SU(2) commutator ratio", (3*8/2)/(3/2)**2)


if __name__ == "__main__":
    main()

