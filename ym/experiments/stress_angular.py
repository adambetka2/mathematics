"""Finite sections of the Wilson weighted angular contraction.

The first check uses the circle restriction of a tilted quaternion density.
The second uses the central SU(2) multiplier on actual class functions.
"""
import numpy as np
from scipy.special import ive, roots_chebyu


def hermitian(A):
    return (A+A.T.conj())/2


def check(G, c, eta):
    C = np.diag(c)
    T = np.diag(1/(1+eta*c))
    scale = np.linalg.norm(G, ord=2)
    a = min(np.linalg.eigvalsh(hermitian(G@C)))/scale
    b = min(np.linalg.eigvalsh(G-T@G@T))/scale
    assert min(a, b) > -2.e-12
    return a, b


def circle(k, delta, n):
    modes = np.arange(-n, n+1)
    G = ive(abs(modes[:, None] - modes), k)
    c = np.cosh(delta*modes)
    # Shift the weight by -i delta/2 and the polynomial by +i delta/2.
    # Compare complex forms, before averaging signs or taking real parts.
    t = 2*np.pi*np.arange(2048)/2048
    rng = np.random.default_rng(20261220)
    g = rng.normal(size=len(modes))+1j*rng.normal(size=len(modes))
    wave = np.exp(1j*t[:, None]*modes)
    lhs = np.mean(np.exp(k*(np.cos(t)-1)) *
                  np.conj(wave@g)*(wave@(np.exp(-delta*modes)*g)))
    rhs = np.mean(np.exp(k*(np.cos(t-1j*delta/2)-1)) *
                  np.abs(wave@(np.exp(-delta*modes/2)*g))**2)
    err = abs(lhs-rhs)/max(1., abs(rhs))
    assert err < 1.e-11
    return err, *check(G, c, .025)


def su2(k, delta, n):
    l = np.arange(n+1)
    x, w = roots_chebyu(256)
    theta = np.arccos(x)
    chars = np.sin(np.outer(theta, l+1))/np.sin(theta)[:, None]
    G = chars.T@((w*np.exp(k*(x-1)))[:, None]*chars)
    # Character evaluated at an imaginary rotation.
    c = np.sinh((l+1)*delta)/((l+1)*np.sinh(delta))
    assert np.min(c-np.cosh(delta*np.sqrt(l*(l+2)/3))) >= -1.e-13
    return check(G, c, .025)


if __name__ == '__main__':
    print("tilt n shift_error circle_form circle_contraction su2_form su2_contraction")
    for k in (.2, 1., 3., 6., 12.):
        for n in (8, 24, 48):
            d = .6/(1+k)
            vals = (*circle(k, d, n), *su2(k, d, n))
            print(k, n, *('%.4g' % v for v in vals))
