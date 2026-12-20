"""Finite Gibbs check. Run with uv run python -B quantum/experiments/locality_check.py (NumPy)."""
from itertools import product
from math import comb, isqrt

import numpy as np


def main():
    n = 8
    spins = np.array(list(product((-1, 1), repeat=n)))
    weight = np.exp(.37*(spins*np.roll(spins, 1, axis=1)).sum(axis=1))
    weight /= weight.sum()
    I = np.eye(len(spins))
    P, p, gamma = [], [], []
    for i in range(n):
        field = spins[:, (i-1) % n] + spins[:, (i+1) % n]
        prob = (1 + np.tanh(.37*field))/2
        plus = np.arange(len(spins)) | (1 << (n-1-i))
        minus = plus ^ (1 << (n-1-i))
        P.append(prob[:, None]*I[plus] + (1-prob[:, None])*I[minus])
        p.append((3. + field)/5)
        gamma.append(I - p[i][:, None]*(I-P[i]))

    colors = [range(j, n, 2) for j in (0, 1)]
    Q = np.zeros_like(I)
    for color in colors:
        block = I
        for i in color:
            block = gamma[i] @ block
        Q += block/2
    root = np.sqrt(weight)
    H = root[:, None]*Q/root[None, :]
    assert np.max(abs(H-H.T)) < 1e-12
    x, U = np.linalg.eigh(H)
    assert x.min() >= -1e-12 and x.max() <= 1+1e-12
    L = spins[:, n//2]
    for N in (4, 9, 32, 100):
        d = isqrt(N)
        # Chebyshev recurrence and its polynomial quotient (1-T_j)/(1-x).
        T, B = [np.ones_like(x), x], [np.zeros_like(x), np.ones_like(x)]
        for j in range(1, N):
            T.append(2*x*T[j]-T[j-1])
            B.append(2+2*x*B[j]-B[j-1])
        walk = [(abs(2*j-N), comb(N, j)/2**N) for j in range(N+1)]
        assert np.max(abs(sum(w*T[j] for j, w in walk)-x**N)) < 1e-10
        S = sum(w*(1-T[j]) for j, w in walk if j <= d)
        poly = sum(w*B[j] for j, w in walk if j <= d)
        assert np.max(abs(S-(1-x)*poly)) < 1e-10
        assert poly.min() >= -1e-10 and poly.max() <= N+1e-10
        assert S.min() >= -1e-10 and np.max(S-1+x**N) < 1e-10
        X = (U @ (poly * (U.T @ (root*L))))/root
        Z = X-Q@X
        # A round reads at most one extra neighbor in either direction.
        for i in range(n):
            flip = np.arange(len(spins)) ^ (1 << (n-1-i))
            if abs(i-n//2) >= d:
                assert np.max(abs(X-X[flip])) < 1e-10
            if abs(i-n//2) > d:
                assert np.max(abs(Z-Z[flip])) < 1e-10
        energy = weight @ (X*Z)
        terms = np.zeros_like(X)
        cost = 0.
        Y = X
        for color in colors:
            current = X
            for i in color:
                z = p[i]*(current-P[i]@current)/2
                terms += z
                cost += weight @ (z*z/p[i])
                current = gamma[i] @ current
                Y = gamma[i] @ Y
        assert np.max(abs(terms-Z)) < 1e-10
        assert cost <= energy/2 + 1e-10
        loss = sum(weight @ (p[i]*(Y-P[i]@Y)**2) for i in range(n))
        assert loss <= 4*2*(1+2)**2*energy + 1e-10
        print(f"N={N} d={d} cost/energy={cost/energy:.6f} sweep/energy={loss/energy:.6f}")


if __name__ == "__main__":
    main()
