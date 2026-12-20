"""SU(3) fixed-box weak-coupling coefficients, not simulations at running beta."""
from itertools import combinations
from math import pi, expm1
import numpy as np

PAIRS = list(combinations(range(4), 2))
SIGNS = np.array([1 if i == 0 else -1 for i, j in PAIRS])
DIM = 8


def curl(h):
    out = np.zeros((6,6))
    for a,(i,j) in enumerate(PAIRS):
        for b,(k,l) in enumerate(PAIRS):
            out[a,b] = ((j==l)*h[i,k] - (j==k)*h[i,l]
                        - (i==l)*h[j,k] + (i==k)*h[j,l])
    return out


def direct(m,t,x):
    # Independent four-dimensional periodic Green function.
    lam = (2*np.sin(np.arange(m)*pi/m))**2
    z = sum(lam.reshape([m if j==i else 1 for j in range(4)]) for i in range(4))
    z.flat[0] = np.inf
    green = np.fft.ifftn(1/z).real
    def g(a):
        return green[tuple(a % m)]
    a = np.array([t,x,0,0])
    eye = np.eye(4,dtype=int)
    return curl(np.array([[g(a+i-j)-g(a+i)-g(a-j)+g(a)
                           for j in eye] for i in eye]))


def readings(r,d,t,offset=0):
    m = r*d
    step = t*d+offset
    assert 1 < step < m-1
    # The sum over temporal momenta is analytic. Slice one spatial index.
    freq = 2*pi*np.fft.fftfreq(m)
    y,z = np.meshgrid(freq,freq,indexing='ij')
    ans = np.zeros((2,4,4),complex)
    xi = 0.
    for x in freq:
        v = [np.expm1(1j*u) for u in (x,y,z)]
        lam = sum(abs(u)**2 for u in v)
        w = 2*np.arcsinh(np.sqrt(lam)/2)
        if x == 0:
            w[0,0] = np.inf
        q = np.exp(-m*w)
        xi += np.log1p(4*np.sin(d*x/2)**2*q/(1-q)**2).sum()
        # Stable form of the inverse one-dimensional difference operator.
        def g(s):
            return ((np.exp(-(s+1)*w)+np.exp(-(m-s+1)*w))
                    / ((1-np.exp(-2*w))*(1-q)))
        a = g(step)
        b,c = g(step+1)-a, g(step-1)-a
        h = np.empty((4,4),complex)
        h[0,0] = -(lam*a).sum() - (1/m if x == 0 else 0)
        for i,u in enumerate(v,1):
            h[0,i] = (b*u.conjugate()).sum()
            h[i,0] = (c*u).sum()
            for j,vj in enumerate(v,1):
                h[i,j] = (u*vj.conjugate()*a).sum()
        ans[0] += h
        ans[1] += np.exp(1j*d*x)*h
    assert np.max(abs(ans.imag)) < 1e-8
    kernels = [curl(h.real*d**4/m**3) for h in ans]
    for k in kernels:
        assert abs(np.trace(k)+3/r**4) < 1e-10
    def pair(k):
        return DIM/2*np.sum(k**2*np.outer(SIGNS,SIGNS))
    return kernels, 2*(pair(kernels[0])-pair(kernels[1])), -2*expm1(-DIM*xi)


def reflected(r,d,t):
    # Mirroring the earlier endpoint moves each temporal plaquette back
    # one lattice site. Spatial plaquettes stay at the original time.
    base,_,seam = readings(r,d,t)
    late,_,_ = readings(r,d,t,1)
    def pair(k,l):
        cov = np.where(SIGNS[None,:] > 0,l,k)
        wick = DIM/2*np.sum(cov**2*np.outer(SIGNS,SIGNS))
        mixed = DIM/(3*r**4)*np.trace(cov)
        return wick+mixed
    return 2*(pair(base[0],late[0])-pair(base[1],late[1])),seam


def infinite(t):
    def pair(x):
        s = t*t+x*x
        return 4*DIM/pi**4*((1-2*t*t/s)**2-.25)/s**4
    return 2*(pair(0)-pair(1))


if __name__ == '__main__':
    for r,d in [(8,1),(8,2),(12,2)]:
        k,_,_ = readings(r,d,3)
        for i in (0,1):
            np.testing.assert_allclose(k[i],direct(r*d,3*d,i*d)*d**4,atol=2e-13)
    print("Independent 4D Fourier check passed")
    print("R D  reflected B(t=3)/infinite  R^2*seam")
    for r,d in [(12,1),(12,3),(12,9),(24,3),(36,3)]:
        b,seam = reflected(r,d,3)
        print(r,d,b/infinite(3),r*r*seam)
    for t in (3,10,100,1000):
        print("t, ratio, scaled contrast",t,infinite(t+1)/infinite(t),
              infinite(t)*t**10*pi**4/(56*DIM))
