"""Independent SU(2) corner checks and the Maxwell-limit electric response.

The limiting integral is a Gaussian reference integral, not a measured gap.
Tables use deterministic quadrature for the covariance and scrambled Sobol
quadrature for the twelve-dimensional observable.
"""
from itertools import product
from math import sqrt
import numpy as np
from scipy.integrate import quad
from scipy.special import ive, ndtri
from scipy.stats import qmc


def creators(n):
    k = np.arange(n+1)
    return (np.eye(n+2, n+1)*np.sqrt(n+1.-k),
            np.eye(n+2, n+1, -1)*np.sqrt(k+1.))


def generators(n):
    a, b = creators(n)
    raised = b.T @ a
    return ((raised+raised.T)/2, (raised-raised.T)/(2j),
            np.diag(n/2-np.arange(n+1)))


def check_corners():
    for n, m in product(range(8), repeat=2):
        a, b = creators(n)
        c, d = creators(m)
        det = np.kron(a, d) - np.kron(b, c)
        factor = (n+2)*(m+2)
        A = (np.eye((n+1)*(m+1))/2 - 2/factor * sum(
            np.kron(x, y) for x, y in zip(generators(n), generators(m))))
        assert np.allclose(det.T@det/factor, A, atol=1e-13)
        spec = np.concatenate([np.full(l+1, .5 -
             (l*(l+2)-n*(n+2)-m*(m+2))/(4*factor))
             for l in range(n+m, abs(n-m)-1, -2)])
        assert np.max(abs(np.linalg.eigvalsh(A)-spec)) < 1e-12
    print("64 corner operators: creation matrix, generator and full spectrum agree")


def check_star():
    # Project six spin-1/2 legs to exact singlets. Pair directions as 01,23,45.
    def lift(op, i):
        return np.kron(np.kron(np.eye(2**i), op), np.eye(2**(5-i)))
    J = [[lift(op, i) for op in generators(1)] for i in range(6)]
    total = sum((sum(c) @ sum(c) for c in zip(*J)))
    ev, V = np.linalg.eigh(total)
    P = V[:, ev < 1e-10]
    assert P.shape[1] == 5
    corners = sum(np.eye(64)/2-2/9*sum(a@b for a, b in zip(J[i],J[j]))
                  for i in range(6) for j in range(i) if i//2 != j//2)
    costs = np.linalg.eigvalsh(P.conj().T@corners@P)
    assert min(costs) >= 6-1e-11
    print("six spin-1/2 legs: summed corner eigenvalues", np.round(costs, 9))


def covariance():
    # e^(-8t) I_0(2t)^2 [I_0(2t) - I_1(2t)]^2
    def integrand(t):
        a, b = ive(0, 2*t), ive(1, 2*t)
        return a*a*(a-b)**2
    b = quad(integrand, 0, np.inf, epsabs=5e-14, epsrel=5e-13, limit=200)[0]
    c = .5-4*b
    mat = np.array([np.roll([.5,b,c,b], k) for k in range(4)])
    assert np.min(np.linalg.eigvalsh(mat)) > 0
    return mat


def grid_check(L):
    # Independent momentum-space calculation of temporal electric covariance.
    x = 2*np.pi*np.arange(L)/L
    a = 1-np.cos(x)
    s = 2*(a[:,None,None]+a[None,:,None]+a[None,None,:])
    s[0,0,0] = np.inf
    green = sum(1/(s+2*v) for v in a)/L
    diag = 2*np.mean(green*(a[:,None,None]+a[None,:,None]))
    adj = np.mean(green*a[:,None,None]*a[None,:,None])
    opp = -2*np.mean(green*np.cos(x[:,None,None])*(a[:,None,None]+a[None,:,None]))
    return np.array([diag, adj, opp, adj])


def trial(chol, seed, power):
    # An entire scrambled Sobol net, evaluated in small blocks.
    sampler = qmc.Sobol(12, scramble=True, seed=seed)
    blocks = 2**(power-12)
    total = 0.
    for _ in range(blocks):
        v = ndtri(sampler.random(2**12)).reshape(-1,4,3)
        p = chol @ v
        r = np.linalg.norm(p, axis=2)
        u = p/r[:,:,None]
        angular = ((1+(u*np.roll(u,1,axis=1)).sum(axis=2))/2).prod(axis=1)
        total += np.mean(r.sum(axis=1)**2 * angular/4)
    return total/blocks


if __name__ == "__main__":
    check_corners()
    check_star()
    C = covariance()
    print("continuum-cutoff limit of electric covariance, first row", C[0])
    for L in (12,24,48,96):
        row = grid_check(L)
        err = max(abs(row-C[0]))
        assert err < 2/L**4
        print(f"momentum grid {L:2d}^4   max absolute error {err:.4e}")
    logs = []
    for power in (14,17,19):
        runs = np.array([trial(np.linalg.cholesky(C), k+500, power) for k in range(8)])
        logs.append(np.mean(runs))
        print(f"8 x 2^{power} Sobol points   response {runs.mean():.7f}   "
              f"replicate standard error {runs.std(ddof=1)/sqrt(len(runs)):.2e}")
    assert abs(logs[-1]-logs[-2]) < .003
    print("Response is a dimensionless force norm squared divided by beta.")
