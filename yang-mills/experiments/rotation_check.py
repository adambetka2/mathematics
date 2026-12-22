import math
import numpy as np
from scipy.special import kv, roots_chebyu, roots_legendre


def grid():
    cases = 0
    for c in range(128, 385):
        for delta in range(65):
            shift = 32 if delta < 32 else 0
            lower = math.floor((c + delta/2 - shift)/64)*64 + shift
            for mid in (lower, lower+64):
                x, y = mid-delta/2, mid+delta/2
                assert 32 <= x <= y <= 480
                assert all(16 <= v % 64 <= 48 for v in (x, y))
                assert (x//64 != y//64) == (delta >= 32)
                cases += 1
    return cases


def directions(order):
    t, wt = roots_chebyu(order)
    z, wz = roots_legendre(6)
    t, z, p = np.meshgrid(t, z, np.arange(12)*math.pi/6, indexing="ij")
    r = np.sqrt((1-t*t)*(1-z*z))
    ns = np.stack([r*np.cos(p), r*np.sin(p), np.sqrt(1-t*t)*z, t], axis=-1)
    weights = wt[:, None, None]*wz[None, :, None]*(math.pi/6)*np.ones_like(t)
    assert abs(weights.sum()-2*math.pi**2) < 1e-12
    return ns.reshape(-1, 4), weights.ravel()


def shear(u, v):
    return (u[..., :, None]*v[..., None, :]+v[..., :, None]*u[..., None, :])/2


def covariance(x, mass):
    r = np.linalg.norm(x, axis=-1)
    unit = x/r[..., None]
    if mass == 0:
        a = 1/(2*math.pi**2*r**4)
        b = 4*a
    else:
        a = mass**2*kv(2, mass*r)/(4*math.pi**2*r**2)
        b = mass**3*kv(3, mass*r)/(4*math.pi**2*r)
    return a[..., None, None]*np.eye(4) - b[..., None, None]*shear(unit, unit)


def ward(mass, radius, order):
    p, q, r, x = np.eye(4)
    n, w = directions(order)
    omega_n = n[:, 2, None]*p - n[:, 0, None]*r
    target, central, flux = shear(p, q), shear(r, q), shear(n, omega_n)
    d = covariance(x, mass)
    pair = 2*np.trace(target @ d @ target @ d)
    matrix = (flux @ covariance(radius*n, mass) @ central @ d
              @ target @ covariance(x-radius*n, mass))
    triple = 8*radius**4*np.sum(w*np.trace(matrix, axis1=1, axis2=2))
    return triple/pair


if __name__ == "__main__":
    print("Grid placements checked", grid())
    k = 8**4*4*math.pi**2/3
    coeff = 3*math.sqrt(13/2)/(2*math.pi)
    print("K, lambda, product threshold", k, coeff, 1/(coeff*(16*k)**2))
    print("mass radius   flux / two-point   quadrature change")
    for mass in (0., 1., 4.):
        for radius in (0.125, 0.375, 0.625):
            value = ward(mass, radius, 80)
            change = abs(value-ward(mass, radius, 56))
            print(f"{mass:4.1f} {radius:6.3f} {value:18.12f} {change:16.3g}")
            assert abs(abs(value)-1) < 1e-10 and change < 1e-10
