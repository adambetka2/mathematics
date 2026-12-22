from itertools import product
from functools import lru_cache
import numpy as np


@lru_cache(maxsize=None)
def sector(k):
    source = [w for w in product((-1, 0, 1), repeat=k) if sum(w) == 0]
    target = [w for w in product((-1, 0, 1), repeat=k) if sum(w) == 1]
    row = {w:i for i,w in enumerate(target)}
    raise_spin = np.zeros((len(row),len(source)))
    for i,w in enumerate(source):
        for j,s in enumerate(w):
            if s < 1:
                u = w[:j]+(s+1,)+w[j+1:]
                raise_spin[row[u],i] += np.sqrt(2.)
    return raise_spin.T@raise_spin, np.diag([sum(s*s for s in w) for w in source])


def formula(B, g):
    return min(2*B, 8*B*g/(3*B+g+np.hypot(3*B-g,2*np.sqrt(B*g))))


def spectrum():
    print("B = 1. Minimum by particle count, including nonsymmetric spin tensors.")
    print("   g         k=1        k=2        k=3        k=4        k=5        k=6      formula")
    for g in (.05,.5,1.,2.,4.,40.):
        lows = []
        for k in range(1,7):
            J2, transverse = sector(k)
            lows.append(np.linalg.eigvalsh(J2+g*transverse)[0])
        exact = formula(1., g)
        assert abs(min(lows)-exact) < 2e-11
        assert abs(lows[1]-(3+g-np.sqrt((3-g)**2+4*g))) < 1e-12
        print(f"{g:6.2f}"+"".join(f"{z:11.6f}" for z in lows+[exact]))
    for k in range(1,7):
        J2, transverse = sector(k)
        assert abs(np.linalg.eigvalsh(transverse)[0]) < 1e-12
        if k%2 == 0:
            assert abs(np.linalg.eigvalsh(J2)[0]) < 1e-12


def link():
    c, wt = np.polynomial.legendre.leggauss(192)
    print("\nNonuniform single link. Test v=a+l*Rw and constant w.")
    print(" beta       l       mismatch       electric      score term    identity error")
    for beta,l in ((0.,.5),(1.,-.3),(8.,.1),(100.,0.),(100.,1.)):
        p = wt*np.exp(beta*(c-1))
        p /= p.sum()
        mass = 2+2*l*c+l*l
        M = p@mass
        D = p@(1+(l-1)**2+2*(l-1)*c)
        E = 2*l*l
        score = p@(beta*(1-c*c))
        err = abs(M-D-2*l-score)
        d, e = D/M,E/M
        z = np.sqrt((p@((1-c*c)*mass))*beta*beta/M)
        assert err < 5e-11
        assert z*z <= 3*beta+2*z*np.sqrt(e)+1e-10
        assert 1-d <= np.sqrt(2*e)+z*np.sqrt(d/2)+1e-10
        assert e > .25 or d > 1/(100*(1+beta))
        print(f"{beta:5.1f} {l:8.2f} {d:14.7f} {e:14.7f} {score:14.7f} {err:14.2e}")


if __name__ == "__main__":
    spectrum()
    link()
    print("All checks passed.")
