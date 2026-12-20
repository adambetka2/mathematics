"""Checks for gtg-noisy-pin.md.

The quaternion identities use an exact degree-four rule. The rotor uses
scaled Bessel functions. A separate coupled circle example uses deterministic
periodic quadrature on a finite transfer matrix. None is a 4D gap measurement.
"""
from math import sqrt

import numpy as np
from scipy.special import ive

from gtg_signed_response import mixed, qdesign


def qmul(p, q):
    """Broadcast multiplication of unit quaternions."""
    u, v = p[..., 1:], q[..., 1:]
    a, b = p[..., :1], q[..., :1]
    return np.concatenate((a*b-(u*v).sum(axis=-1, keepdims=True),
                           a*v+b*u+np.cross(u, v)), axis=-1)


def frame():
    """Right insertions followed by derivatives under left rotations."""
    rng = np.random.default_rng(907)
    design = qdesign()
    pairs = rng.normal(size=(11, 2, 4))
    pairs /= np.linalg.norm(pairs, axis=-1, keepdims=True)
    identity = np.eye(4)[0]
    pairs[0, :, :] = identity
    pairs[1, 1, :] = pairs[1, 0, :]
    gram_error = deriv_error = 0.
    for p0, q0 in pairs:
        p = qmul(p0, design)
        q = qmul(q0, design)
        c = np.cross(p[:, None, 1:], q[None, :, 1:])
        v = []
        for axis in np.eye(4)[1:]:
            dp = qmul(axis, p)
            dc = np.cross(dp[:, None, 1:], q[None, :, 1:])
            val = -8*(4*(c*dc).sum(axis=2)+2*(p[:, 0]*dp[:, 0])[:, None])
            v.append(val)
            h = 2.e-5
            w = np.cos(h)*identity
            u = np.sin(h)*axis
            fd = -8*(mixed(qmul(w+u, p), q)-mixed(qmul(w-u, p), q))/(2*h)
            deriv_error = max(deriv_error, np.max(abs(fd-val)))
        mat = np.array(v).reshape(3, -1)
        gram_error = max(gram_error, np.max(abs(mat @ mat.T/mat.shape[1]
                                                   - 224/9*np.eye(3))))
    assert gram_error < 2.e-12 and deriv_error < 3.e-8
    print("SU(2) frame errors, Gram and derivative", gram_error, deriv_error)


def a(b):
    return 1-4*ive(2, b)/(b*ive(1, b))


def rotors():
    print("Two rotors, certified fraction with three choices of precision")
    print("        b         b        sqrt(b)   sqrt(32b)")
    for b in (1, 8, 64, 512, 4096, 32768, 10**6, 10**7):
        rho = a(b)**2
        fractions = np.array([32*rho**2*a(lam)**4/((2*b+lam)*(1-rho**2))
                              for lam in (b, sqrt(b), sqrt(32*b))])
        assert (fractions > 0).all() and (fractions < 1).all()
        print(f"{b:9d}", " ".join(f"{r:11.8f}" for r in fractions))
    assert abs(fractions[0]-2/3) < 3.e-6
    assert abs(sqrt(b)*(1-fractions[2])-4*sqrt(2)) < .01


def diag_product(u, v):
    return np.einsum("ij,ji->i", u, v)


def circles(n, b, half_period=6, s=2, lag=2):
    """Two coupled circles with observation precision b.

    All expectations are computed by matrix products. For the triangular
    bound, compute the largest eigenvalue at *each* observed pair, allowing
    the second coefficient to use the first clean angle.
    """
    assert 2 <= s and 1 <= lag <= half_period-2*(s-1)-1
    length = 2*half_period
    x = 2*np.pi*np.indices((n, n)).reshape(2, -1).T/n
    m = n**2
    g = np.cos(x[:, 0]-x[:, 1])
    angle = x[None, :, :] - x[:, None, :]
    pair = np.cos(angle).sum(axis=2)
    force = b*np.sin(angle)
    kernel = np.exp(b*(pair+(g[:, None]+g[None, :])/2))
    kernel /= np.max(kernel)*n
    k = [np.eye(m)]
    for _ in range(length):
        k.append(k[-1] @ kernel)
    z = np.trace(k[-1])
    p = np.diag(k[-1])/z
    g = g - p @ g

    def read(j):
        return np.sum((g[:, None]*g[None, :])*k[2*j]*k[length-2*j].T)/z

    drop = read(s-1)-read(s)
    B = [kernel*force[:, :, e] for e in range(2)]

    def first(j):
        return np.stack([diag_product((u @ k[j-1])*g, k[length-j])/z
                         for u in B], axis=1)

    raw = first(s)-first(length-s)-first(s+lag)+first(length-s-lag)
    cov = np.empty((m, 2, 2))
    for e in range(2):
        for f in range(2):
            diag = diag_product(B[e]*force[:, :, f], k[length-1])
            cross = diag_product(B[e] @ k[length-2], B[f].T)
            cov[:, e, f] = 2*(diag-cross)/z  # Includes the marginal p.
    assert np.max(abs(cov[:, 0, 1]-cov[:, 1, 0])) < 2.e-14
    assert np.min(np.linalg.eigvalsh(cov)) > -2.e-14

    q = np.exp(b*pair)
    q /= q.sum(axis=1, keepdims=True)
    py = p @ q
    obs = q.T @ raw
    noisy = np.sum(obs**2/py[:, None])

    def joint(v):
        return (q*v[:, None]).reshape(n, n, m).sum(axis=1).T

    pyx = joint(p)
    assert np.max(abs(pyx.sum(axis=1)-py)) < 1.e-14
    tri = np.sum(obs[:, 0]**2/py)+np.sum(joint(raw[:, 1])**2/pyx)
    mat = np.zeros((m, n+1, n+1))
    mat[:, 0, 0] = (q.T @ cov[:, 0, 0])/py
    mat[:, 1:, 0] = mat[:, 0, 1:] = (
        joint(cov[:, 0, 1])/np.sqrt(pyx*py[:, None]))
    idx = np.arange(1, n+1)
    mat[:, idx, idx] = joint(cov[:, 1, 1])/pyx
    top = np.linalg.eigvalsh(mat)[:, -1].max()
    cost = 4*b+b
    assert 0 < top < cost and drop > 0
    assert 0 < noisy <= tri*(1+1.e-12) and 2*tri < cost*drop
    return np.array([top/cost, 2*noisy/(cost*drop), 2*tri/(cost*drop)])


if __name__ == "__main__":
    frame()
    rotors()
    print("Coupled circles, maximal cost fraction and two lower bounds / drop")
    for beta in (.45, 1.1, 2.4):
        r0, r1 = [circles(n, beta) for n in (16, 20)]
        print(f"b={beta:4.2f}", r1, "grid change", np.max(abs(r0-r1)))
        assert np.max(abs(r0-r1)) < .001
