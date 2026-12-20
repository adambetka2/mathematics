"""Finite-spin checks of the local thermal rule in notes/strand.md.

This checks the signed comparison independently of SU(2) concentration.
A nontrivial seam rotation and inhomogeneous fields are allowed.
"""
import numpy as np


def cross(mat):
    # Max column ratio divided by min column ratio for each row pair.
    ratios = mat[:, None, :] / mat[None, :, :]
    h, l = ratios.max(axis=-1), ratios.min(axis=-1)
    return ((h - l) / (h + l)).max()


def chain(mats):
    m = np.eye(mats.shape[1])
    for step in mats:
        m = m @ step
    return m


def thermal(d, s, r, b, order):
    """d[i,x,y] is the bond deficit. s[i,x] is the site deficit."""
    period, size = s.shape
    assert 2 * r + 1 < period
    site = np.exp(-b * s) / size
    free = np.log(site.sum(axis=1)).sum()
    exact = np.log(np.trace(chain(site[:, :, None] * np.exp(-b * d))))
    lower, derivative, budget = free, free, 0.
    ts, ws = np.polynomial.legendre.leggauss(order)
    for t, w in zip(.5 * (1 + ts), .5 * ws):
        m = site[:, :, None] * np.exp(-t * b * d)
        for i in range(period):
            a = chain(m[np.arange(i-r, i) % period])
            c = chain(m[np.arange(i+1, i+1+r) % period])
            pins = (a @ (m[i] * d[i]) @ c) / (a @ m[i] @ c)
            tail = chain(m[np.arange(i+1, i+period) % period])
            true = np.trace((m[i] * d[i]) @ tail) / np.trace(m[i] @ tail)
            assert pins.min() - 1e-10 <= true <= pins.max() + 1e-10
            assert cross(a @ m[i] @ c) <= cross(a)*cross(m[i])*cross(c) + 1e-10
            price = 4 * (cross(a) + cross(c))
            assert pins.max() - true <= price + 1e-10
            lower -= w * b * pins.max()
            derivative -= w * b * true
            budget += w * b * price
    assert abs(exact - derivative) < 1e-9
    assert -1e-9 <= exact - lower <= budget + 1e-9
    return exact, lower, budget


def main():
    rng = np.random.default_rng(38)
    spin = np.vstack((np.eye(4), -np.eye(4)))
    print('case           T   r     log Z        loss     price bound')
    for name in ['aligned', 'rough', 'flat']:
        for period in (10, 20):
            d = np.tile(1 - spin @ spin.T, (period, 1, 1))
            # Left multiplication by the quaternion i on the seam.
            rotated = spin[:, [1, 0, 3, 2]] * np.array([-1, 1, -1, 1])
            d[-1] = 1 - spin @ rotated.T
            h = rng.normal(size=(period, 4))
            h /= np.linalg.norm(h, axis=1, keepdims=True)
            if name == 'aligned':
                h = 3.5 * spin[0] + .5 * h
            elif name == 'flat':
                h *= 0.
            s = 4 - h @ spin.T
            prev = np.inf
            for r in (1, 2, 4):
                z, lower, price = thermal(d, s, r, 1.7, 48)
                assert z - lower <= prev + 1e-9
                prev = z - lower
                print(f'{name:12s} {period:3d} {r:3d} {z:10.4f}  {prev:10.3e}  {price:10.3e}')


if __name__ == '__main__':
    main()
