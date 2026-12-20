"""Independent tests for the shift-information notes.

The four-dimensional estimates in the notes are proofs on paper. The
ring computation here has a single spatial square and any number of
temporal steps. It checks both diagonal laws and all normalization terms.
"""
from math import cos, sin, log, pi

import numpy as np
from scipy.special import ive, roots_legendre


def mean(s):
    return ive(2, s)/ive(1, s) if s else 0.


def logz(s):
    return s + log(2*ive(1, s)/s) if s else 0.


def single():
    ratios = []
    for h in (0., .1, 1., 3., 10., 50., 500., 2000.):
        for k in (0., .2, .5, 1., 3., 7., 50., 500., 2000.):
            for t in np.linspace(-1., 1., 23):
                if (k == h and t == 1) or not k+h:
                    continue
                m = mean(h)
                v = m/h if h else .25
                kl = logz(k) - logz(h) - m*(k*t-h)
                q = (k*t-h)**2*(3*v) + k**2*(1-t*t)*(1-v)
                ratios.append(kl*(4+max(h, k))/q)
    assert min(ratios) > 1/9
    print(f"one-spin KL, {len(ratios)} tests, minimum scaled ratio {min(ratios):.8f}")


def characters(x, dims):
    a = np.arccos(np.clip(x, -1, 1))
    return np.sin(a[..., None]*dims)/np.sin(a[..., None])


def ring(b, s, n, theta, order, modes):
    """Normalized SU(2) ring with time coupling b, spatial coupling s."""
    dims = np.arange(1, modes+1)
    w = (ive(dims, b)/ive(1, b))**4
    # Magnetic weight exp(s*(tau-1)) in the character basis.
    B = ive(abs(dims[:, None]-dims), s) - ive(dims[:, None]+dims, s)
    A = np.diag(w)
    for _ in range(1, n):
        A = (A @ B)*w
        A /= np.max(A)
    assert np.max(abs(A-A.T)) < 1e-13
    # First link shift T sends the spatial holonomy X to U X.
    t = np.arange(1, order+1)*pi/(order+1)
    x, mu = np.cos(t), 2*np.sin(t)**2/(order+1)
    z, omega = roots_legendre(order)
    joint = mu[:, None]*(omega/2)
    y = cos(theta)*x[:, None] - sin(theta)*np.sin(t)[:, None]*z
    u, v = characters(x, dims), characters(y, dims)
    fx = np.sum((u @ A)*u, axis=-1)[:, None]
    fy = np.sum((v @ A)*v, axis=-1)
    r = np.sum((u @ A)[:, None, :]*v, axis=-1)
    assert min(fx.min(), fy.min(), r.min()) > 0
    delta = (np.log(fx)+np.log(fy))/2 - np.log(r)
    assert delta.min() > -1e-11
    d = 1-cos(theta)
    price = b*mean(6*b) - 4*b**2/(9*(4+6*b)**2)
    out = []
    for m in (0., s):
        density = fx*np.exp(m*(x[:, None]-1))
        density2 = fy*np.exp(m*(y-1))
        norm = (joint*density).sum()
        assert abs((joint*density2).sum()/norm-1) < 1e-13
        def avg(f):
            return np.sum(joint*density*f)/norm
        value = avg(delta)
        kl = avg(np.log(density)-np.log(density2))
        mag = m*avg(x[:, None]-y)/2
        np.testing.assert_allclose(mag, d*m*avg(x[:, None])/2, atol=1e-12)
        np.testing.assert_allclose(value+kl/2-mag, avg(np.log(fx/r)), atol=1e-12)
        assert kl > -1e-11 and value+kl/2 <= d*price+mag + 1e-12
        out.extend((value, kl/2, d*price+mag))
    return np.array(out)


def cylinders():
    print("square ring at beta_time = beta_space and twist angle 0.21")
    print("  beta  n     delta, KL/2, RHS (open slice)         delta, KL/2, RHS (physical slice)")
    for b in (.5, 2., 4., 7.):
        for n in (1, 2, 4, 8):
            low = ring(b, b, n, .21, 28, 15)
            high = ring(b, b, n, .21, 50, 23)
            np.testing.assert_allclose(low, high, atol=2e-10, rtol=2e-10)
            print(f"{b:6.2f} {n:2d} " + " ".join(f"{p:13.6g}" for p in high))


def basis_su(n):
    v = []
    for i in range(n):
        for j in range(i+1, n):
            a = np.zeros((n, n))
            a[i, j] = 1
            v.extend((a-a.T, 1j*(a+a.T)))
        if i:
            a = np.zeros(n)
            a[:i], a[i] = 1, -i
            v.append(1j*np.diag(a)*np.sqrt(2/(i*(i+1))))
    return np.array(v)*np.sqrt(n/2)


def tensor():
    rng = np.random.default_rng(6004)
    for n in (2, 3, 4, 5, 6):
        E = basis_su(n)
        assert len(E) == n*n-1
        g = np.einsum("aij,bij->ab", E.conj(), E).real/n
        np.testing.assert_allclose(g, np.eye(n*n-1), atol=1e-13)
        p = E[:, None] @ E
        c = np.einsum("abij,cji->abc", p, E).real/n
        gram = np.einsum("abc,abd->cd", c, c)
        np.testing.assert_allclose(gram, n*n*np.eye(n*n-1)/2, atol=1e-12)
        # Haar integration here needs only the conjugation average of a
        # traceless matrix. Use the n^2 unitary shift and clock matrices.
        a, b = [np.tensordot(rng.normal(size=len(E)), E, axes=1) for _ in range(2)]
        total = 0.
        for j in range(n):
            for k in range(n):
                q = np.roll(np.diag(np.exp(2j*pi*np.arange(n)*j/n)), k, axis=0)
                cmat = a + q @ b @ q.conj().T
                t = np.einsum("abij,ji->ab", p, cmat).real/n
                total += np.sum(t*t)/n**2
        size = np.sum(abs(a)**2+abs(b)**2)/n
        np.testing.assert_allclose(total/size, n**2/2, atol=1e-12)
        print(f"SU({n}) normalized mixed derivative norm squared {total/size:.8f}")


if __name__ == "__main__":
    single()
    tensor()
    cylinders()
