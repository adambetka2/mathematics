"""Checks for VacuumBalance.md. Run from math with uv run python -B quantum/experiments/vacuum_balance.py."""
from fractions import Fraction as Q
from math import comb

import numpy as np
from scipy.linalg import eigh, eigh_tridiagonal

if __package__:
    from .interactions import moment, ritz_matrices
else:
    from interactions import moment, ritz_matrices


def exact():
    # Coordinates (z, p) with p = xy and z = w - p.
    pp = moment(2, 2, 0)
    zp = moment(1, 1, 1) - pp
    zz = moment(0, 0, 2) - 2*zp - pp
    assert (zz, zp, pp) == (Q(3, 16), 0, Q(1, 16))
    # T(p) = 6p - z/2, T(w) = 9w/2.
    a, b = Q(9, 2)+Q(1, 2), -Q(1, 2)
    c, d = Q(9, 2)-6, Q(6)
    assert b*zz == c*pp
    det = a*d-b*c
    vz, vp = d/(18*det), -c/(18*det)
    constrained = 1/(18*a)
    free, fixed = zz*vz/18, zz*constrained/18
    assert (vz, vp, constrained) == (Q(4, 351), Q(1, 351), Q(1, 90))
    assert (free, fixed, fixed/free) == (Q(1, 8424), Q(1, 8640), Q(39, 40))
    assert 2*zz*vz == Q(1, 234) and 2*pp*vp == Q(1, 2808)
    print(f"Exact leading savings  unrestricted {free}  fixed joint traces {fixed}  fraction {fixed/free}")
    print(f"Exact leading means    z {2*zz*vz}  excess xy {2*pp*vp}")


def one_face(s, x, weights):
    """Character basis, with a derivative in the half-trace coordinate."""
    j = np.arange(20, dtype=float)
    diagonal = j*(j+2)
    _, vectors = eigh_tridiagonal(diagonal, np.full(len(j)-1, -s/2))
    v = vectors[:, 0]
    value = np.zeros_like(x)
    slope = np.zeros_like(x)
    prev, now, dprev, dnow = 0., 1., 0., 0.
    for coeff in v:
        value += coeff*now
        slope += coeff*dnow
        prev, now, dprev, dnow = now, 2*x*now-prev, dnow, 2*(now+x*dnow)-dprev
    mean = np.dot(v[1:], v[:-1])
    energy = diagonal @ (v*v) - s*mean
    assert abs(weights @ (value*value)-1) < 1e-13
    assert abs(weights @ (x*value*value)-mean) < 1e-13
    return energy, mean, value, slope/value


def check(s, t, matrices, order=24):
    theta = np.pi*np.arange(1, order+1)/(order+1)
    nodes = np.cos(theta)
    weights = 2*np.sin(theta)**2/(order+1)
    es, rs, fs, ds = one_face(s, nodes, weights)
    et, rt, ft, dt = one_face(t, nodes, weights)
    axis, axial = np.polynomial.legendre.leggauss(order)
    x, y = nodes[:, None, None], nodes[None, :, None]
    z = np.sqrt((1-x*x)*(1-y*y))*axis
    p, w = x*y, x*y+z
    haar = weights[:, None, None]*weights[None, :, None]*axial/2
    mu = haar*(fs[:, None, None]*ft[None, :, None])**2
    drive = .5*z*ds[:, None, None]*dt[None, :, None]
    assert abs((mu*z*drive).sum()-3*rs*rt/8) < 1e-14

    # Evaluate a finite trial, separately checking its conditional normalization.
    q = s*t
    a = q/45
    assert abs(a) < 1
    assert np.max(abs(((1+a*z)*axial/2).sum(axis=2)-1)) < 1e-13
    gpp = y*y*(1-x*x) + x*x*(1-y*y) + p*z/2
    gwp = .75*(y*(y-x*w)+x*(x-y*w))
    gzz = 1.5*(1-w*w) + gpp - 2*gwp
    assert gzz.min() > -1e-13
    trial = (mu*(a*z*drive - a*a/4*gzz/(1+a*z))).sum()

    # Free ground state from a generalized eigenproblem in x^i y^j w^k.
    gains = []
    for degree in (6, 8):
        size = comb(degree+3, 3)
        g, k, mx, my = (m[:size, :size] for m in matrices)
        vals, vecs = eigh(k-s*mx-t*my, g, subset_by_index=[0, 0])
        gains.append(es+et-vals[0])
    free = gains[-1]
    assert 0 < trial < free and abs(gains[0]-free) < 1e-9
    # Evaluate the larger-loop observable independently by Haar quadrature.
    psi = np.zeros_like(z)
    powers = ((i, j, h-i-j) for h in range(degree+1) for i in range(h+1)
              for j in range(h-i+1))
    for coeff, (i, j, k) in zip(vecs[:, 0], powers, strict=True):
        psi += coeff*(x**i)*(y**j)*(w**k)
    rho = haar*psi**2
    assert abs(rho.sum()-1) < 1e-12
    orientation = (rho*z).sum()
    assert orientation*q > 0 and (rho*drive).sum() > free
    if max(abs(s), abs(t)) <= .1:
        assert abs(8424*free/q**2-1) < .002
        assert abs(8640*trial/q**2-1) < .002
        assert abs(234*orientation/q-1) < .002
        assert abs(trial/free-39/40) < .0005
    print(f"{s:5.2f} {t:5.2f}  {trial:.9e}  {free:.9e}  {trial/free:.7f}  "
          f"{orientation/q:.8f}  {abs(gains[0]-free):.2e}")


if __name__ == "__main__":
    exact()
    print("\nFloating point estimates. The finite trial is not optimized.")
    print("    s     t   fixed trial      free Ritz        fraction   <z>/(st)    Ritz change")
    mats = ritz_matrices(8)
    for pair in ((.05, .05), (.1, .1), (.25, .4), (1., 1.), (1., -1.), (2., 3.)):
        check(*pair, mats)
