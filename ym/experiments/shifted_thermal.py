"""Numerical checks of shift-thermal.md and shift-toron-sign.md.

No T=0 extrapolation. Compare the discrete scalar spectrum with the
temporal product. Compute the angular finite-part integral separately
by spatial Gauss quadrature and time Fourier series. The sign certificate
uses only shifted_toron_sign.py, independent of this script.
"""

from itertools import product

import numpy as np
from numpy import pi
from scipy.special import erfc


def grid(radius):
    n = np.array(list(product(range(-radius, radius+1), repeat=3)))
    d = (n*n).sum(-1)
    return n[(d > 0) & (d <= radius**2)]


def shapes(theta):
    n = grid(10)
    r = 2*pi*np.linalg.norm(n, axis=1)
    c = np.cos(2*pi*n[:, 0]*theta)
    x = np.cosh(r)
    xi = np.log1p((1-c)/(x-1)).sum()
    j = np.sum(2*np.sinh(r)/r*(1-c)/((x-1)*(x-c)))
    return xi, j


def discrete(side, shift):
    t = 2*pi / side
    p = np.arange(side)
    # O(L^3) space, looping over time frequency.
    x, y, z = np.meshgrid(p, p, p, indexing="ij")
    a = 2*((1-np.cos(t*x))+(1-np.cos(t*y))+(1-np.cos(t*z)))
    h = (np.sin(t*x)**2 + np.sin(t*y)**2 + np.sin(t*z)**2)*4
    cosh = np.cosh(side * np.arccosh(1+a.ravel()[1:]/2))
    xi = np.log1p((1-np.cos(t*x.ravel()[1:]*shift))/(cosh-1)).sum()
    shear = t*shift*x/side
    direct = 0.
    lap = 0.
    for k in p:
        q = t*k + shear
        d0 = a+2*(1-np.cos(t*k))
        d1 = a+2*(1-np.cos(q))
        if k == 0:
            d0[0, 0, 0] = d1[0, 0, 0] = 1.
        direct += np.log(d1/d0).sum()
        # sum of second derivatives of log lambda with respect to p
        lap += np.sum(8*(1/d1-1/d0)-(h+4*np.sin(q)**2)/d1**2
                      + (h+4*np.sin(t*k)**2)/d0**2)
    assert abs(xi-direct) < 1e-8
    return xi, lap/side**2, direct-xi


def vacuum_shape(x, split=pi):
    """Ewald evaluation of the change in the first term of B, zero minus x."""
    n = grid(4)
    d = (n*n).sum(-1)
    s = (1-np.cos(x@n.T)) @ ((1+split*d)*np.exp(-split*d)/d**2)

    def ewald(r):
        return 2*np.sqrt(split)*np.exp(-r*r/(4*split))-np.sqrt(pi)*r*erfc(r/(2*np.sqrt(split)))

    v = ewald(0)-ewald(np.linalg.norm(x, axis=-1))
    for p in 2*pi*n:
        v += ewald(np.linalg.norm(p))-ewald(np.linalg.norm(x+p, axis=-1))
    return -s/pi**2-v/np.sqrt(pi)


def time_integral(x, theta, order, radius):
    # The denominator of the zero spatial mode is summed exactly against
    # every retained Fourier mode. Sample only the remaining smooth product.
    k = grid(radius)
    p = 2*pi*k
    qref = np.exp(-np.linalg.norm(p, axis=-1))
    w = 2*pi*theta*k[:, 0]
    c0 = np.log1p(-qref).sum()*2
    xi = np.log1p(2*qref*(1-np.cos(w))/(1-qref)**2).sum()
    vac = np.exp(2*(vacuum_shape(x)+c0))
    x2 = (x*x).sum(-1)[:, None]
    d = np.sqrt((p*p).sum(-1)+x2+2*x@p.T)
    q = np.exp(-d)
    t = np.arange(order)*2*pi/order
    j = np.arange(1, order//2+1)
    powers = q
    c = []
    shifted = []
    for a in j:
        c.append(powers.sum(1)*4/a)
        shifted.append((powers@np.exp(1j*a*w))*4/a)
        if a < j[-1]:
            powers = powers*q
    q0 = np.exp(-np.sqrt(x2))
    t0 = 1-q0**2
    v = 1+q0**2

    def integrate(coeff):
        logr = (np.stack(coeff, axis=1)@np.exp(1j*j[:, None]*t)).real
        f = np.fft.fft(np.exp(logr), axis=-1).real/order
        ix = np.minimum(np.arange(order), order-np.arange(order))
        return (f*(1+ix*t0/v)*q0**ix).sum(-1) * (v[:, 0]/t0[:, 0]**3)

    return vac*(integrate(shifted)*np.exp(2*xi)-integrate(c))


def quadrature(theta, spatial_order, time_order, radius):
    # Three pyramids in the octant. The last two give equal integrals.
    z, w = np.polynomial.legendre.leggauss(spatial_order)
    z = (z+1)/2
    w /= 2
    weights = np.einsum("i,j,k->ijk", w*z*z, w, w).ravel()
    x = np.moveaxis(np.meshgrid(z, z, z, indexing="ij"), 0, -1).reshape(-1, 3)
    x[:, 1:] *= x[:, :1]
    total = 0.
    for j in range(2):
        pts = x[:, [j, 1-j, 2]]*pi
        for start in range(0, len(pts), 512):
            q = pts[start:start+512]
            diff = time_integral(q, theta, time_order, radius)
            total += (1+j)*np.dot(weights[start:start+512], diff)
    return 32*pi**2*total


if __name__ == "__main__":
    print("half shift, scalar determinant, momentum Laplacian difference, direct minus product")
    for side in (4, 8, 16, 32, 64):
        xi, lap, err = discrete(side, side//2)
        print(f"L={side:<4d} {xi: .10f} {lap: .10f} {err: .2g}")
    x0, j0 = shapes(.5)
    print(f"limit {x0: .10f} {-j0: .10f}")
    assert abs(lap+j0) + abs(xi-x0) < .001

    print("theta, Xi, J, SU(2) finite part coefficient at two quadrature orders")
    for theta in (.125, .25, 1/3, .5):
        a = quadrature(theta, 7, 16, 5)
        b = quadrature(theta, 11, 24, 7)
        xi, j = shapes(theta)
        print(f"{theta:.6f}  {xi:.10f}  {j:.10f}  {a:.10f}  {b:.10f}")
        assert abs(b-a) < 1.e-5

