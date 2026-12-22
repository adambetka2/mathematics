from fractions import Fraction as F
from itertools import combinations, product
from math import exp, sqrt

import numpy as np
from scipy.linalg import eigh_tridiagonal


def clebsch(max_twice_spin):
    peak = F(0)
    all_max = []
    for n, m in product(range(1, max_twice_spin + 1), repeat=2):
        numerator = sum((k + 1) * abs(n*(n+2) + m*(m+2) - k*(k+2))
                        for k in range(abs(n-m), n+m+1, 2))
        value = F(numerator, 8*(n+1)*(m+1)*n*m)
        assert value <= F(3, 8)
        if value > peak:
            peak, all_max = value, []
        if value == peak:
            all_max.append((n, m))
    print("SU(2) angular contraction for twice-spins 1..%d" % max_twice_spin,
          "maximum", peak, "at", all_max)
    eps = np.array([[0, 1], [-1, 0]])
    singlets = np.kron(eps, eps).reshape(16)
    other = singlets.reshape(2, 2, 2, 2).transpose(0, 2, 1, 3).reshape(16)
    norm = np.linalg.norm(np.outer(singlets, other) / 2, ord='nuc')
    assert abs(norm - 2) < 1e-14
    print("Nuclear norm of one half-trace %.12f" % norm)


def signs(n):
    def sign(x, axis):
        return (-1)**sum(x[:axis])

    def shifted(x, i):
        y = list(x)
        y[i] = (y[i] + 1) % n
        return y

    checked = 0
    for x in product(range(n), repeat=3):
        for i, j in combinations(range(3), 2):
            s = sign(x, i)*sign(shifted(x, i), j)*sign(shifted(x, j), i)*sign(x, j)
            assert s == -1
            checked += 1
    print("Periodic side", n, "flipped faces", checked)


def estimates(b):
    r = sqrt(1-16*b/3)
    U, a = 1-r, 8*b/3
    x = (r+a+1.5 - sqrt((r+a-1.5)**2+6*a*U))/2
    t = U/(1-2*x/3)
    assert 0 <= t <= 1+1e-12
    assert abs(r+(1-t)*a-x) < 1e-12
    assert abs(t*(1-2*x/3)-U) < 1e-12
    if b <= 0.1:
        assert U <= 0.317 and 3*x >= 2.322
    return 3*r, 3*x, 3*exp(-2/3*(1/r**2-1))


def band_checks():
    u, t, x = F(317, 1000), F(656, 1000), F(774, 1000)
    assert F(1)-F(16, 30) >= (1-u)**2
    assert (1-t)*u**2/2+t*u <= 1-x and u <= t*(1-2*x/3)
    for k in range(1875):
        estimates(k/10000)
    print("b           basic     optimized    transport      (energies divided by kappa)")
    for b in (0, 0.01, 0.05, 0.10, 0.15, 0.18):
        print("%4.2f   %11.8f   %11.8f   %11.5g" % ((b,) + estimates(b)))
    print("Angular bound for b<=0.1, tau*kappa=1, %.8f" % (exp(2.322)*sqrt(1-exp(-2.322))))


def collective_check(n=6):
    links = {}
    faces = 0
    for x in product(range(n), repeat=3):
        for i, j in combinations(range(3), 2):
            for axis, offset in ((i, j), (j, i)):
                y = list(x)
                y[offset] = (y[offset]+1) % n
                for base in (x, tuple(y)):
                    links.setdefault((base, axis), []).append(faces)
            faces += 1
    counts = np.zeros((faces, faces), dtype=int)
    for group in links.values():
        assert len(group) == 4
        for p, q in combinations(group, 2):
            counts[p, q] += 1
            counts[q, p] += 1
    assert counts.max() == 1 and np.all(counts.sum(axis=1) == 12)
    energies = ((F(1, 4), F(9, 2)), (F(3, 4), F(13, 2)))
    pair = F(1, 12) + sum(weight/(3-energy)/4 for weight, energy in energies)
    own = F(1, 4)*(F(1, 3)-F(1, 5))+F(1, 12)
    assert own+24*pair == F(-71, 420)
    print("Band with", faces, "faces, neighbors 12, pair", pair, "lowest", own+24*pair)
    U, V, h = [F(0), F(8, 3)], [F(3)], {}
    for k in range(1, 7):
        if k >= 2:
            U.append(sum(U[i]*U[k-i] for i in range(1, k))/2)
            h[k] = U[k]+2*sum(V[i]*U[k-i] for i in range(k-1))
        V.append(3*sum(V[i]*U[k-i] for i in range(k)))
    assert h[2] == F(224, 9) and h[4] == F(183808, 81)
    u = F(184, 1000)
    assert (1-u)**2 < F(2, 3)
    assert (F(1, 2)+1/(F(1, 3)-u))*u**2 < F(1, 4)
    b = F(1, 210)
    assert h[4]+2**22*b*b < 2400
    assert (2400+F(128, 9)*F(71, 420))/(F(1, 3)-F(128, 9)*b*b) < 7220
    assert 7220*b*b < F(71, 420)
    print("Majorant coefficients h2, h4 =", h[2], h[4], "and verified fourth-order constant 7220")


def spectrum(b, dim):
    n = np.arange(dim, dtype=float)
    return eigh_tridiagonal(n*(n+2), np.full(dim-1, -0.5*b), lapack_driver="stev")


def face(b, dim=32, points=480):
    E, V = spectrum(b, dim)
    g = E[1] - E[0]
    W = (V[1:].T @ V[:-1] + V[:-1].T @ V[1:]) / 2
    delta = W[1, 1]-W[0, 0]
    theta = ((np.arange(points)+0.5)*np.pi/points)[:, None]
    k = np.arange(1, dim+1)
    coeff = 2 * W[1:, 0] / (E[1:]-E[0])**2
    columns = np.column_stack((V[:, :2], V[:, 1:] @ coeff))
    y, z, v = (np.sin(k*theta) @ columns).T
    dy, dz, dv = ((k*np.cos(k*theta)) @ columns).T
    ddy, _, ddv = ((-k**2*np.sin(k*theta)) @ columns).T
    rho = 2*y*y/points
    df = (dz-dy*z/y)/y
    w = v/y
    dw = (dv-dy*w)/y
    ddw = (ddv-2*dy*dw-ddy*w)/y
    assert abs(rho.sum()-1) < 1e-11
    kinetic = rho*df**2
    assert abs(kinetic.sum()-g) < 1e-10
    strain = kinetic @ ddw / kinetic.sum()
    h = 2e-5
    def gap(c):
        return np.diff(spectrum(c, dim)[0][:2])[0]
    neg_deriv = (gap(b-h)-gap(b+h))/(2*h)
    assert abs(2*g*strain-delta) < 1e-10
    assert abs(neg_deriv-delta) < 2e-8
    return g, strain, delta, 2*g*strain-delta, neg_deriv-delta


def face_checks():
    print("Single plaquette, independent checks of delta W = 2*gap*S = -gap'")
    print("b          gap          S        delta W      transport err   derivative err")
    for b in (0.01, 0.1, 0.5, 2.0, 4.0, 8.0):
        values = face(b)
        check = face(b, dim=48, points=960)
        assert np.max(np.abs(np.subtract(values[:3], check[:3]))) < 1e-10
        print("%4.2f   %10.7f  %11.8f  %11.8f    %12.3g    %12.3g" % ((b,) + values))
    assert abs((face(0.001)[0]-3)/1e-6-7/60) < 1e-6


if __name__ == "__main__":
    clebsch(64)
    for length in (6, 8, 10):
        signs(length)
    band_checks()
    collective_check()
    face_checks()
