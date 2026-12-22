from functools import lru_cache
from itertools import combinations
from math import pi

import numpy as np
from scipy.special import ive, roots_legendre


E = np.eye(4, dtype=int)
sign = np.array([-1, 1, 1, 1])
forms = list(combinations(range(4), 2))
basis = np.zeros((4, 4, 6))
for a, (i, j) in enumerate(forms):
    basis[i, j, a] = 1.
    basis[j, i, a] = -1.
stress = np.einsum("ira,jrb->ijab", basis, basis)
stress = (stress + stress.swapaxes(2, 3))/2
stress -= np.einsum("ij,ab->ijab", E/4., np.einsum("iiab->ab",stress))


def wick(K):
    return 6*np.einsum("i,j,ijab,ijab", sign, sign, stress, K @ stress @ K.T)


def leading_K(z):
    r2 = z@z
    reflector = E - 2*np.outer(z,z)/r2
    return np.einsum("ija,ijb->ab", basis,
                     np.einsum("ik,jl,klb->ijb",reflector,reflector,basis))/(2*pi**2*r2**2)


def leading_C2(z):
    return 12/pi**4*(4*z[0]**2/(z@z)-1)**2/(z@z)**4


def leading_C3(z):
    t, x = float(z[0])**2, float(z[1:]@z[1:])
    return (192/pi**4)*(63*t**3-191*x*t*t+77*x*x*t-5*x**3)/(x+t)**8


def gaussian_calculator(n, maxdist, *, return_curl=False):
    u, wt = roots_legendre(n)
    v = (1+u)/2
    t = (v/(1-v))**2
    wt = wt*v/(1-v)**3
    modes = np.arange(maxdist+8, dtype=float)[:,None]
    x = 2*t
    table = ive(modes, np.minimum(x, 1e8)[None,:])
    tail = x > 1e8
    arg = x[None,tail]
    term = np.ones((len(modes), len(arg[0])))
    total = term.copy()
    for j in range(1,5):
        term *= -(4*modes**2-(2*j-1)**2)/(8*arg*j)
        total += term
    table[:,tail] = total/np.sqrt(2*pi*arg)
    if not np.all(np.isfinite(table)):
        raise ArithmeticError("nonfinite Bessel values")

    @lru_cache(maxsize=None)
    def green(idx):
        i,j,k,l = idx
        return float(wt @ (table[i]*table[j]*table[k]*table[l]))

    def G(x):
        return green(tuple(sorted(abs(x))))

    def lattice_K(z):
        out = np.zeros((6,6))
        for a,(i,j) in enumerate(forms):
            for b,(k,l) in enumerate(forms):
                for u,v,sg in ((i,j,1),(j,i,-1)):
                    for r,s,sh in ((k,l,1),(l,k,-1)):
                        if v != s:
                            continue
                        for h1 in (-1,1):
                            for h2 in (-1,1):
                                d = z+h2*E[r]-h1*E[u]
                                out[a,b] += sg*sh*h1*h2*(2*G(d)+G(d+E[v])+G(d-E[v]))/16
        return out

    def c2(z):
        return wick(lattice_K(z))

    def c3(z):
        base = c2(z)
        return sum(-s*(c2(z+2*d)+c2(z-2*d)-2*base)/4 for s,d in zip(sign,E))
    if abs(G(0*E[0])-G(E[0])-1/8)>1e-10:
        raise ArithmeticError("Green function unit source")
    return lattice_K if return_curl else c3


def main():
    for z in [np.array([3., 1., 1., 0.]), np.array([4., -1., 2., .5]), 7.*E[0]]:
        if abs(wick(leading_K(z))/leading_C2(z)-1)>1e-12:
            raise ArithmeticError("full Maxwell tensor trace")
        h = .00015
        numerical = sum(-s*(leading_C2(z+h*d)+leading_C2(z-h*d)-2*leading_C2(z))/h**2
                        for s,d in zip(sign,E))
        if abs(numerical/leading_C3(z)-1)>2e-6:
            raise ArithmeticError("derivative signs")
    print("Clover Gaussian reference. Exact continuum constants from independent Wick and derivative checks.")
    print(" t     axial/leading       x=t / axial       t*(1-ratio at sqrt(t))")
    ratios = []
    for order in [160, 280]:
        c3 = gaussian_calculator(order, 200)
        for t in (16, 36, 64, 100):
            z = t*E[0]
            direct = c3(z)
            row = (direct/leading_C3(z), c3(z+t*E[1])/direct,
                   t*(1-c3(z+round(t**.5)*E[1])/direct))
            if order == 280:
                print(f"{t:3}      {row[0]:.7f}         {row[1]:.7f}           {row[2]:.7f}")
        ratios.append(row)
    if not np.all(np.isfinite(ratios)) or np.max(abs(np.subtract(*ratios))) > 1e-3:
        raise ArithmeticError("increase Green-function quadrature order")
    if abs(row[0]-1) > .01 or abs(row[1]+1/288) > .0001 or abs(row[2]-695/63) > 1:
        raise ArithmeticError("Maxwell large distance comparison")
    print(f"Limits    1                 {-1/288:.7f}           {695/63:.7f}")


if __name__ == "__main__":
    main()
