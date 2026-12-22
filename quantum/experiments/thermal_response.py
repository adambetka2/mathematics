from fractions import Fraction as Q
from math import exp, log, sqrt

import numpy as np
from scipy.special import ive, roots_chebyu


def tests():
    assert 27*Q(1, 3024) == Q(1, 112)
    assert Q(1, 111)+Q(1, 110) < Q(1, 55)
    assert Q(784, 3024) == Q(7, 27)
    assert Q(1, 55)**2/(1-Q(1, 55)**2) == Q(1, 3024)
    print("Sufficient per-step covariance bound", Q(1, 3025))
    print("Physical energy constant", log(27/7))
    print("Local mean coefficient", 1/(3025*36*3**6))
    T = 160
    bound = Q(36*3**6*16*T**8, 36**2 * 2**(T//2-1))
    assert bound < Q(1, 3025)
    assert Q(T+1, T)**16 < 2
    print("Strong interval bound at T=160", float(bound))


def face_weight(x, beta, mean):
    from scipy.integrate import quad

    left = x <= mean
    u = (1+x) if left else (1-x)

    def integrand(t):
        y = u*t*t-1 if left else 1-u*t*t
        sign = 1. if left else -1.
        return (sign*(mean-y)*2*t*t*sqrt(2-u*t*t)*exp(beta*(y-x)))

    return quad(integrand, 0., 1., epsabs=1e-14, epsrel=1e-12)[0]/(2-u)**1.5


def check_faces():
    x, w = roots_chebyu(160)
    c, a = np.polynomial.legendre.leggauss(100)
    X = x[:, None]
    Y = np.sqrt(1-X*X)*c
    print("\nFull Wilson one-link identity, arbitrary fixed exterior staple fields")
    print(" beta   largest absolute error")
    for b in (0., .2, 1., 3., 12., 50.):
        mean = ive(2, b)/ive(1, b) if b else 0.
        h = np.array([face_weight(z, b, mean) for z in x])
        assert h.min() >= (1-mean)/3 - 1e-12 and h.max() <= (1+mean)/3 + 1e-12
        assert np.max(b*h*(1+x)) <= 1+1e-12
        error = 0.
        for parallel, transverse in ((0., 0.), (-1., 0.), (5., 0.), (-4., .1), (.9, 3.2)):
            other = parallel*X+transverse*Y
            exponent = b*(X+other)
            weights = w[:, None]*a*np.exp(exponent-exponent.max())
            residual = X-mean-b*h[:, None]*(parallel-X*other)
            error = max(error, abs(np.sum(weights*residual)/weights.sum()))
        assert error < 1e-11
        print(f"{b:5.1f}  {error:11.2e}")


def response(t, kernel, derivative):
    assert t % 8 == 0 and t >= 8
    d = t//8
    lam, V = np.linalg.eigh(kernel)
    assert lam.min() > -1e-12*lam.max() and lam[-2] < lam[-1]
    T = kernel/lam[-1]
    A = derivative/lam[-1]
    power = lambda n: np.linalg.matrix_power(T, n)
    Z = np.trace(power(t))
    mu = np.trace(A @ power(t-1))/Z
    B = A - mu*T

    def covariance(k):
        left = power(t//2-1+k)
        right = power(t//2-1-k)
        return np.trace(B @ left @ B @ right)/Z

    c0, c1, c2 = (covariance(j*d) for j in range(3))
    dd = (c2-4*c1+3*c0)/2
    filt = c0 - (c1-c0)**2/dd if dd > 1e-20 else c0

    r = np.maximum(0., lam/lam[-1])
    U = V.T @ A @ V
    U = (U+U.T)/2
    a = np.diag(U).copy()
    excess = np.sum(r[:-1]**(t-1)*(a[:-1]-a[-1]*r[:-1]))/np.sum(r**t)
    U -= np.diag((a[-1]+excess)*r)
    U[-1, -1] = -excess
    col, row = r[:, None], r[None, :]
    S = U*(col*row)**(t/4-.5)/sqrt(Z)
    D = U*(col*row)**(t/4-.5-d)*(col**d-row**d)**2/(2*sqrt(Z))
    D2 = (D*D).sum()
    mid = (S*S).sum()
    assert abs(mid-c0) < 1e-11*(1+mid)
    assert abs(D2-dd) < 1e-11*(1+D2)
    assert abs((S*D).sum()-(c1-c0)) < 1e-11*(1+abs(c1-c0))
    reduced = S - (S*D).sum()/D2 * D if D2 else S
    gram = (reduced*reduced).sum()
    assert abs(filt-gram) < 1e-10*(1+c0)
    diag = np.diag(S) @ np.diag(S)
    assert diag <= gram + 1e-14 and gram <= c0 + 1e-11

    w = sqrt(np.sum(r[:-1]**t)/np.sum(r**t))
    dlog = t*excess
    slope = (1-w*w)*dlog/(2*w)
    assert 4*slope**2 <= t*t*diag + 1e-12
    return w, slope, mid, gram, diag


def two_levels(turn, rate):
    r = .7
    angle = .33
    c, s = np.cos(angle), np.sin(angle)
    R = np.array([[c, -s], [s, c]])
    H = R @ np.diag([1., r]) @ R.T
    A = R @ np.array([[0., (1-r)*turn], [(1-r)*turn, rate]]) @ R.T
    return H, A


def square(beta, n):
    x, weights = roots_chebyu(3*n)
    U = np.empty((n, len(x)))
    U[0] = 1.
    U[1] = 2*x
    for i in range(2, n):
        U[i] = 2*x*U[i-1]-U[i-2]
    b = 2*weights/np.pi*np.exp(beta*(x-1)/2)
    F, G = (U*b) @ U.T, (U*(b*(x-1)/2)) @ U.T
    j = np.arange(1, n+1)
    I = ive(j, beta)
    Ip = (ive(j-1, beta)+ive(j+1, beta))/2
    r = I/I[0]
    h = r**4
    dh = 4*r**3*(Ip-r*Ip[0])/I[0]
    left = (G*h) @ F
    T = (F*h) @ F
    A = left + left.T + (F*dh) @ F
    return (T+T.T)/2, (A+A.T)/2


def square_slope(beta, n, t):
    def w(b):
        lam = np.linalg.eigvalsh(square(b, n)[0])
        r = (lam[:-1]/lam[-1])**t
        return sqrt(r.sum()/(1+r.sum()))
    eps = 2e-5
    return (w(beta+eps)-w(beta-eps))/(2*eps)


if __name__ == "__main__":
    tests()
    check_faces()
    print("\nTwo-level checks at period 16")
    print("  turns   dr        w             dw            middle         filtered         diagonal")
    for rotation, rate in ((0., .3), (3., 0.), (3., .3), (20., .3)):
        result = response(16, *two_levels(rotation, rate))
        assert abs(result[3]-result[4]) < 1e-13
        print(f"{rotation:6.1f} {rate:5.1f}", " ".join(f"{z:14.6e}" for z in result))

    print("\nSingle SU(2) spatial square with periodic time. No spatial refinement.")
    print(" beta   t     w              dw             middle         filtered         diagonal")
    for b in (1., 3., 6., 12., 24.):
        for t in (8, 16):
            lo = np.array(response(t, *square(b, 28)))
            hi = np.array(response(t, *square(b, 44)))
            assert np.allclose(lo, hi, atol=2e-13, rtol=2e-6)
            assert abs(hi[1]-square_slope(b, 44, t)) < 1e-8*abs(hi[1])+3e-13
            print(f"{b:5.1f} {t:3d}", " ".join(f"{z:14.6e}" for z in hi))
