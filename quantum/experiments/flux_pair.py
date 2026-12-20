"""Checks for FluxPair.md. Run from math with uv run python -B quantum/experiments/flux_pair.py."""
from itertools import permutations, product
from math import exp, log, sqrt
from random import Random

import numpy as np


edges = [(2, 3), (1, 3), (1, 2), (0, 1), (0, 2), (0, 3)]
labels = range(8)
chi = np.array([[(-1) ** (k & e).bit_count() for e in labels] for k in labels])
twists = np.arange(64)  # m + 8 k
pair = chi[twists[:, None] // 8, twists[None, :] % 8]
pair = pair * pair.T


def relabel(p):
    indices = [edges.index(tuple(sorted((p[i], p[j])))) for i, j in edges]
    return np.array([sum(((x >> i) & 1) << j for i, j in enumerate(indices))
                     for x in twists])


def check_transform():
    # Test every pair of backgrounds and every permutation, no sampling.
    z = ((37 * twists + 17) % 103) ** 2
    raw = z.reshape(8, 8).T
    f8 = raw @ chi
    assert np.array_equal(f8 @ chi, 8 * raw)
    assert np.sum(f8 * f8.T) == z @ pair @ z
    for p in permutations(range(4)):
        s = relabel(p)
        assert np.array_equal(pair[np.ix_(s, s)], pair)
        f = z[s].reshape(8, 8).T @ chi
        assert np.sum(f * f.T) == z @ pair @ z
    print("Opposite-edge signs and Fourier normalization passed for 24 × 64² cases.")


def check_phase(F):
    A = F / F[0, 0]
    B = A @ chi
    assert A.min() >= -1e-12 and B.min() >= -1e-12
    for p in permutations(range(4)):
        flat = B.T.ravel()
        assert np.allclose(flat, flat[relabel(p)], atol=1e-11, rtol=0)
    cross = A * A.T
    eps = cross.sum() - 1
    a = A[0, 1]
    tol = 1e-11
    assert a * (1-a) <= 4 * eps/3 + tol
    assert max(A[0, 1:].max(), A[1:, 0].max()) >= .1 - tol
    if a >= .5:
        assert max(B.T.ravel()[1:]) <= 8 * eps/3 + tol
        assert min(A[0]) >= 1 - 8 * eps/3 - tol
    else:
        assert np.max(A[0, 1:]) <= 8 * eps/3 + tol
        assert 1 - np.min(B)/B[0, 0] <= 48 * eps + 2 * sqrt(3 * eps) + tol
    return eps


def check_endpoints():
    for d in (0, 1e-5, .0125, .25, .6, 1):
        F = np.zeros((8, 8))
        F[0, :] = 1-d
        F[:, 0] += d
        assert abs(check_phase(F) - 14 * d * (1-d)) < 1e-11
        B = 1 - d * ((1-chi)/2)
        assert abs(check_phase(B @ chi / 8) - 7*d*d/4) < 1e-11
    assert (1 - 16**2 * 64 * 2**-22 / 3)**4 / 16**3 > 64 * 2**-22 / 3
    print("Both flux endpoints, square-root error family and switch constants passed.")


def comm(i, j):
    # Signs of commutators in Q8 modulo its center, with 0=1, 1=i, 2=j, 3=k.
    return -1 if i and j and i != j else 1


def direct_q8(x):
    # One vertex on a four-torus. The center signs on links drop out.
    raw = np.zeros(64)
    for a in product(range(4), repeat=4):
        for mask in twists:
            power = sum(comm(a[i], a[j]) * (-1)**int((mask >> h) & 1)
                        for h, (i, j) in enumerate(edges))
            raw[mask] += x**power / 256
    return raw.reshape(8, 8).T


def spectra(x):
    # Physical Q8 transfer on a one-site spatial cube at exp(beta)=x.
    # After the electric Fourier transform, imposing Gauss law means
    # keeping only triples whose labels on the odd links XOR to zero.
    out = {}
    for e in labels:
        odd = [(e >> i) & 1 for i in range(3)]
        q = np.array([a for a in product(range(4), repeat=3)
                      if not (a[0]*odd[0] ^ a[1]*odd[1] ^ a[2]*odd[2])])
        K = np.ones((len(q), len(q)))
        for i in range(3):
            sig = (-1)**odd[i]
            same = q[:, i, None] == q[None, :, i]
            K *= np.where(same, x + sig/x, 1+sig) / 8
        for m in labels:
            power = np.array([sum(comm(a[j-1], a[k-1]) * (-1)**((m >> h) & 1)
                                  for h, (j, k) in enumerate(edges[:3])) for a in q])
            D = x**(power/2)
            v = np.linalg.eigvalsh(D[:, None] * K * D[None, :])
            assert v.min() >= -1e-10
            out[m, e] = np.maximum(0, v)
    return out


def check_transfer():
    for x in (1., 1.05, 2., 5.):
        V = spectra(x)
        top = V[0, 0].max()
        assert max(v.max() for v in V.values()) <= top*(1+1e-12)

        def F(t):
            return np.array([[np.sum((V[m, e]/top)**t) for e in labels] for m in labels])

        assert np.allclose(F(1) @ chi * top, direct_q8(x), atol=1e-10, rtol=1e-11)
        check_phase(F(1))
        for t in (1, 2, 5, 10):
            A, B = F(t), F(2*t)
            for C in (A, B):
                assert np.min(C @ chi) >= -1e-10
            p, q = (np.sum(C*C.T) - 1 for C in (A, B))
            assert q <= p*p + 1e-11
            cost = 2*(2*log(A[0, 0])-log(B[0, 0])) + (p+1)/A[0, 0]**2 - 1
            assert log(p+1) <= cost + 1e-11
        print(f"Q8 exp(beta)={x:g} direct integral, Gauss projection and paired traces passed.")


def check_isolation():
    rng = Random(71)
    for _ in range(1000):
        s = rng.randrange(3, 500)
        n = rng.randrange(3*s, 6*s)
        L = rng.uniform(2*log(24), 22)
        eta = exp(-L)
        r = (1-8*eta*rng.random())**(1/n)
        # One top eigenvalue plus unrelated sectors sharing the budget at s.
        tails = np.array([rng.random() for _ in range(rng.randrange(1, 30))])
        tails *= (1 + 8*eta - r**s)*rng.random() / tails.sum()
        assert 1-r**n <= 32*eta + 1e-11
        assert tails.sum() <= 24*eta + 1e-11
        assert -log(tails.max()) / s >= L/(2*s)
    print("1,000 spectral isolation checks passed.")


if __name__ == "__main__":
    check_transform()
    check_endpoints()
    check_transfer()
    check_isolation()
