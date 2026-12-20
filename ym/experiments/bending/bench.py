"""Independent finite tests for the analytic reductions. Run with uv run python -B."""
from fractions import Fraction as F
from math import comb, exp, sqrt, prod
import mpmath as mp
import numpy as np
from scipy.optimize import brentq
from scipy.special import roots_legendre
from projection import direct_ball, spectral_ball
from colors import check as color_check

mp.mp.dps = 95


def lens():
    x, w = roots_legendre(110)
    s = (1+x)/2
    ell = 24/5*s**2*(1-s)**3*(3*s*s+9*s+8)
    ker = -72*s**7+192*s**5-216*s**3+96*s*s
    v = 4*np.outer(s*s, 1-x*x)
    W = np.outer(w/2, w/2)
    assert abs(w @ ell/2 - 1) < 1e-13

    def test(b):
        z = b*v/2
        ans = np.sum(W*ell[:, None]*(1-(1+z)*np.exp(-z)))
        old = 1-np.sum(W*ker[:, None]*np.exp(-z))
        assert abs(ans-old) < 1e-12
        return ans

    a = brentq(lambda b: test(b)-.5, 0, 25)
    for b in [.05, 1, 4, a, 17]:
        assert max(abs(test(b)-q) for q in (direct_ball(b), spectral_ball(b))) < 3e-11
    # Pure power t^-10 at finite time, R = lambda*t.
    def uv(lam):
        z = lam**2*v
        return np.sum(W*ell[:, None]*(1-(1+6*z)/(1+z)**6))
    lam = brentq(lambda r: uv(r)-.5, 0, 2)
    print(f"Affine ball   a(1/2)={a:.11f}   pure t^-10 R(1/2)/t={lam:.11f}")


def hidden():
    # Integer horizontal coordinates correspond to times j log(2).
    indices = [1, 2, 4, 8]
    c = [1]
    for j in indices:
        for _ in range(4):
            c = [a-2**j*b for a, b in zip(c+[0], [0]+c)]
    N = sum(map(abs, c))
    assert N == prod((1+2**j)**4 for j in indices)
    eps = F(1, 2*10**12*N)
    assert all(1+eps*a > F(1, 2) for a in c[1:])
    for j in indices:
        for order in range(4):
            # x d/dx acts by the coefficient index. Covers every time jet through 3.
            assert sum(F(a*n**order, 2**(j*n)) for n, a in enumerate(c)) == 0

    def pair(j):
        x = F(1, 2**j)
        # Compare band integration with the closed formula. Both omit the factor 1/t.
        d = x
        u = sum(((n > 0) + eps*a)*x**n*(1-x) for n, a in enumerate(c)) + x**len(c)
        assert u-d == eps*(1-x)*prod((1-2**k*x)**4 for k in indices)
        return d, u
    print(f"Matched 16 exact samples including derivatives   first band density={float(eps):.5e}")
    for j in indices+[64, 128, 256]:
        d, u = pair(j)
        d2, u2 = pair(j+1)
        print(f"  t/log2={j:3d}  U/S={float(u/d):.5e}   S(t+h)/S(t)={float(d2*j/(d*(j+1))):.8f}"
              f"   U(t+h)/U(t)={float(u2*j/(u*(j+1))):.8f}")
    assert float(u2*j/(u*(j+1))) > .995


def filters():
    def R(g, a, t, k):
        return mp.fsum((-1)**i*comb(k, i)*mp.exp(-g*i)*(t/(t+i))**a for i in range(k+1))
    print("Fixed shift h=1. Return P and relative score for D(t)=t^-alpha exp(-g*t)")
    for g, a, k in [(1, 4.5, 4), (1, 4.5, 6), (0, 10, 4), (0, 10, 6)]:
        row = []
        for j in [8, 12, 16, 20]:
            t = mp.mpf(2)**j
            L = R(g, a, t, k)**2/R(g, a, 2*t, k)
            P = 2**mp.mpf(a)*t**(k-a)*L
            row.append(float(P))
        assert (row[0] < row[-1]) == (g == 1 and k > a)
        if g == 0:
            limit = mp.mpf(2)**(a+k)*mp.rf(a, k)
            assert abs(P*t**a/limit-1) < .0001
        else:
            assert abs(L-(1-mp.exp(-g))**k) < .00002
        print(f"  g={g} alpha={a} k={k}   P for j=8,12,16,20", " ".join(f"{p:.4e}" for p in row),
              f"   L(last)={float(L):.6g}")
    for g in [0, .1, 1, 2]:
        a = mp.mpf('1.5')
        T = mp.mpf(2)**22
        def frac(j):
            r = mp.sqrt(T*T+2*j*T)
            return (T/r)**a*mp.exp(-g*(r-T))
        Q = 1-2*frac(1)+frac(2)
        assert abs(Q-R(g, a, T, 2)**2/R(g, a, 2*T, 2)) < mp.mpf('0.000002')


def shapes():
    q, B = exp(-1), 1/11
    k = np.add.outer(np.arange(3), np.arange(3))
    v = np.array([q*q*(1-2*B), -2*q, 1.])
    for A in [-10, 0, 2/11, 100]:
        H = q**k*(1+A*k+B*k*k)
        assert abs(v @ H @ v + 4*q**4*B**2) < 1e-14
    error = 4*q**4*B**2/np.sum(abs(v))**2
    assert error > 1/6000
    print(f"Five-point shear separation from radial positive spectra >= {error:.10f}")
    for t in [.1, 1, 10, 100]:
        for h in [0, .1, 2, 100]:
            r = np.sqrt(t*t+k*h)
            H = .45*np.exp(-2*(r-t))+.55*(t/r)**3
            assert np.linalg.eigvalsh(H).min() > -1.e-13


def spin():
    p = lambda n: F(n*(n+2), n+1)
    c = lambda n: F(n*(n+2), 2)
    for n in range(1, 49):
        for m in range(n, 49):
            cs = [(j+1)*(n*(n+2)+m*(m+2)-j*(j+2)) for j in range(m-n, m+n+1, 2)]
            assert sum(cs) == 0
            mean = F(sum(map(abs, cs)), 4*(n+1)*(m+1))
            assert mean <= p(n)*p(m)/3
            assert (mean == p(n)*p(m)/3) == (n == 1)
    A = (18*p(2)/c(2)+12*(6+6*(6*p(1)+p(2))/(6*c(1)+c(2))))/36
    assert A == F(161, 39)
    def disc(b):
        return 1-16*b/3+(F(64, 9)-4*A/3)*b*b+F(32, 9)*A*F(2, 57)*b**3
    assert disc(F(2003, 10000)) > 0
    f = 6*sqrt(disc(F(1, 5)))
    assert f > .249
    print(f"SU(2) 1176 nonzero pairs, A={A}   6 sqrt(D(0.2))={f:.9f}")


def current():
    # Exact finite Gram representations for positive atomic measures.
    for n in [1, 3, 9, 47]:
        a, t = 1./n, 2.
        E = np.array([.01, .5, 1., 8.])
        v = np.array([.15, .55, .25, .05])*np.exp(-t*E)
        x = np.exp(-a*E)
        C = (x**np.arange(2*n+1)[:, None])@v
        g = x**np.arange(n)[:, None]*np.sqrt(v*(1-x))
        G = g.sum(axis=0)
        assert abs(G@G - sum(C[:n]-C[n:2*n])) < 2.e-14
        assert G@G <= n*(C[0]-C[n])+1.e-14
        j = G*(n*C[n])/(G@G)
        K = a*(j@j)/C[0]
        assert a*n*C[n]**2 <= K*C[0]*(C[0]-C[n])+1.e-14
    print("Current norm, telescoping and finite bound pass at 4 cutoffs")


if __name__ == "__main__":
    lens()
    hidden()
    filters()
    shapes()
    current()
    spin()
    color_check()
