from itertools import product

import numpy as np


def moving_mirror():
    n, R = 12, 3
    x = np.array(list(product((-1, 1), repeat=n)), dtype=float)
    bond = (x * np.roll(x, 1, axis=1)).sum(axis=1)
    G = np.roll(x, 1, axis=1) * np.roll(x, -1, axis=1)
    S0 = G[:, ::2*R].sum(axis=1)
    S1 = G[:, R::2*R].sum(axis=1)
    negative = False
    for b in (.1, .7, 1.1):
        for lam in (.02, .2, 1., 2.):
            a = np.exp(b*bond - lam*S0)
            p = a / a.sum()
            negative |= p @ S0 < 0
            assert p @ S1 >= -1e-12
            assert np.log(a.sum()) + lam*(p @ S1) <= np.log(a @ np.exp(lam*S1)) + 1e-12
            assert np.log(a.sum()) - np.log(np.exp(b*bond).sum()) >= (
                -lam*np.exp(b*bond) @ S0/np.exp(b*bond).sum()-1e-12)
    assert negative
    print("Moving-mirror comparison passed on 12 rings, including negative marked pairings.")


def averages(momentum, M):
    return np.mean(np.exp(1j*momentum[:, None]*np.arange(M)), axis=1)


def refinement():
    p = (np.arange(4096)+.5)/4096 * 2 - 1
    X = np.column_stack([np.ones_like(p), 1j*p])
    X /= np.linalg.norm(X, axis=0)
    s, M = 127, 64
    N = (s+2)*(M-1)
    A = averages(p, M)
    norm_mean = np.linalg.norm(A[:, None]*X, 2)
    assert norm_mean < .25
    for b in (1, 5, 23, 1000):
        q = np.exp(-2*b*np.arcsinh(np.abs(np.sin(p/(2*b)))))
        Y = ((1-q**N)/(1-q))[:, None]*X
        residual = X - (1-q)[:, None]*Y
        assert np.linalg.norm(Y, 2) <= N
        assert np.allclose(residual, (q**N)[:, None]*X, atol=1e-12, rtol=0)
        assert np.linalg.norm(residual, 2) <= norm_mean + np.sqrt(8/(s+1)) < .5
    print(f"Two-source norm of the spatial mean {norm_mean:.6f}. One price N={N} at four meshes.")

    for width in (1., .01, .0001, .000001):
        q = np.exp(-2*np.arcsinh(np.abs(np.sin(width*p/2))))
        x = X[:, 0]
        avg = np.linalg.norm(averages(width*p, M)*x)
        loss = np.linalg.norm((q**N)*x)
        assert loss <= avg + np.sqrt(8/(s+1))
        print(f"Width {width:g}   mean norm {avg:.6f}   residual {loss:.6f}")
    assert loss > .99


if __name__ == "__main__":
    moving_mirror()
    refinement()
