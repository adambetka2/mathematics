"""Independent finite tests for the blocked thermal calculation.

One real-space Bloch block with a rooted-tree constraint versus
the gauge-free alias formula. Then sample the lattice shape before
and after exact integration of a linear block. No statistical inputs.
"""
from functools import cache
from itertools import product

import numpy as np
from numpy import pi

axes = np.eye(4, dtype=int)


def verify(error, tolerance=5e-10):
    if not abs(error) < tolerance:
        raise ArithmeticError((error, tolerance))


def bloch(m, p):
    """Literal link and vertex maps in one cell with four Bloch phases."""
    h = m // 2
    sites = list(product(range(-h, h+1), repeat=4))
    ids = {x: i for i, x in enumerate(sites)}
    nv = len(sites)
    ne = 4*nv

    def phase_id(x):
        offset = (x+h)//m
        return np.exp(1j*np.dot(p, offset)), ids[tuple(x-offset*m)]

    def edge(x, j):
        z, index = phase_id(x)
        return z, 4*index+j

    grad = np.zeros((ne, nv), complex)
    avg = np.zeros((4, ne), complex)
    paths = np.zeros(ne, complex)
    keep = np.ones(ne, bool)
    for v, point in enumerate(sites):
        x = np.array(point)
        for j in range(4):
            w, tail = phase_id(x+axes[j])
            grad[4*v+j, tail] += w
            grad[4*v+j, v] -= 1
            for t in range(m):
                w, a = edge(x+t*axes[j], j)
                avg[j, a] += w/nv

        # A particular order of paths suffices for the gauge correction.
        y = np.zeros(4, int)
        for j in range(4):
            for _ in range(abs(x[j])):
                z = y + np.sign(x[j])*axes[j]
                w, a = edge(y if x[j] > 0 else z, j)
                paths[a] += w*np.sign(x[j])/nv
                keep[a] = False
                y = z

    d = np.expm1(1j*p)
    Q = avg-d[:, None]*paths
    error = Q @ grad
    error[:, ids[(0,)*4]] -= d
    verify(np.linalg.norm(error))
    verify(np.count_nonzero(keep)-(3*nv+1))
    return np.array(sites), Q, keep


def fiber(p, theta):
    g = np.expm1(1j*p)
    lam = np.vdot(g, g).real
    D = lam*np.eye(4)-np.outer(g, g.conj())
    K = D + theta*(D * (1.0+np.cos(p))) @ D
    return K, g, lam


def logdet(a):
    sign, log = np.linalg.slogdet(a)
    verify(sign-1, 1.e-8)
    return log


def shape(K, d):
    return logdet(K+np.outer(d, d.conj()))/2 - np.log(np.vdot(d, d).real)


def direct_check(m, p, theta):
    sites, Q, keep = bloch(m, p)
    q = (p+2*pi*sites)/m
    d = np.expm1(1j*p)
    fourier = np.exp(1j*sites @ q.T)/m**2
    transform = np.kron(fourier, np.eye(4))[keep]
    cap = np.empty((len(sites), 4))
    Kq = np.empty((len(sites), 4, 4), complex)
    alias = 0.
    high = np.eye(4, dtype=complex)
    for j, k in enumerate(q):
        K, g, lam = fiber(k, theta)
        Kq[j] = K
        cap[j] = np.abs(g)
        alias += shape(K, g)
        B = np.diag(np.mean(np.exp(1j*sites @ k))
                    * np.exp(1j*k[:, None]*np.arange(m)).sum(axis=1))
        if (sites[j] == 0).all():
            inv = np.linalg.inv(B)
            H = m**4 * inv.conj().T @ K @ inv
        else:
            C = np.linalg.inv(K+np.outer(g, g.conj()))
            high += (B @ C @ B.conj().T)/m**4
        verify(abs(lam-(cap[j]**2).sum()))
    expected = np.linalg.solve(np.eye(4)+H@high, H)
    Q = Q[:, keep]
    applied = (transform.reshape(len(Q.T), -1, 1, 4) @ Kq).reshape(transform.shape)
    M = applied @ transform.conj().T + Q.conj().T @ Q
    conditional = np.linalg.solve(M, Q.conj().T)
    measured = np.eye(4) - Q @ conditional
    err = np.linalg.norm(measured-expected)
    verify(err)
    verify(np.linalg.norm(measured@d))
    return err, alias - shape(measured, d)-logdet(M)/2


@cache
def offsets(m):
    return np.array(list(product(range(-(m//2), m//2+1), repeat=4)))


def diagonal(m, p, massless):
    """One contribution to the diagonal covariance modulo gradients."""
    q = (p[:, None, :]+2*pi*offsets(m)[None, :, :])/m
    b = (np.sinc(m*q/(2*pi))/np.sinc(q/(2*pi)))**2
    weights = np.prod(b, axis=-1)/m**2
    if massless:
        weights /= (4*np.sin(q/2)**2).sum(axis=-1)
    return (weights[:, :, None]*b).sum(axis=1)


def sampled(m, r, shift):
    points = np.indices((r,)*4).reshape(4, -1).T[1:]
    points = ((points+r//2) % r)-r//2
    p = points*2*pi/r
    p[:, -1] += (shift/r)*p[:, 0]
    p[:, -1] = (p[:, -1]+pi) % (2*pi)-pi
    result = np.zeros(len(p))
    for j in range(0, len(p), 200):
        x = p[j:j+200]
        t = 1.+diagonal(m, x, True)
        result[j:j+200] = -.5*np.log(
            np.prod(t, axis=1)*np.sum(4*np.sin(x/2)**2/t, axis=1)
        )
    return result


def xi(n):
    k = np.indices((n,)*3).reshape(3, -1).T[1:]
    w = np.arccosh(1+(2*np.sin(pi*k/n)**2).sum(axis=1))
    return np.log1p(2*(k[:, 0] % 2)/(np.cosh(n*w)-1)).sum()


def report():
    print("tree gauge versus alias Schur complement at m=3")
    points = np.array([[.2, -.4, .58, .77], [2.4, -2.85, .3, -1.7],
                       [pi, .0, .0, .0], [.05, .07, .04, -.015]])
    for theta in [0., .013, .21]:
        checks = np.array([direct_check(3, p, theta) for p in points])
        spread = np.ptp(checks[:, 1])
        verify(spread)
        print(f"theta={theta:.3f}   max err={max(checks[:, 0]):.3e}   "
              f"logdet constant={checks[:, 1].mean():.12g}   spread={spread:.3e}")
    print("half shift, one exact linear block")
    print(" m    r    Xi(fine)        coarse shape    difference     Xi(coarse Wilson)")
    for m in [3, 5]:
        for r in ([2, 4, 6, 8, 10, 12, 16, 20, 24] if m == 3 else [2, 4, 6, 8]):
            x = xi(m*r)
            y = np.sum(sampled(m, r, r//2)-sampled(m, r, 0), dtype=np.longdouble)
            # A finite-grid envelope only, separate from the strip proof.
            verify(x-y, np.exp(-r/2))
            print(f"{m:2d} {r:4d}    {x:.11f}   {y:.11f}   {x-y:+.4e}     {xi(r):.11f}")


if __name__ == "__main__":
    report()

