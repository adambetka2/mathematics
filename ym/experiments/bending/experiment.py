from pathlib import Path
from math import pi
import sys

import numpy as np
from scipy.special import kve, roots_jacobi, roots_laguerre, roots_legendre
import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import clover_check as lattice


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def near(actual, expected, label, rtol=2e-10, atol=1e-12):
    if not np.allclose(actual, expected, rtol=rtol, atol=atol, equal_nan=False):
        raise ArithmeticError(f"{label} {actual} vs {expected}")


def exact():
    u, r, a, w, x = sp.symbols("u r a w x", positive=True)
    s = (-1, -sp.Rational(1, 2), sp.Rational(1, 2), 1)
    V = sp.Matrix([[(r*j)**i for j in s] for i in range(4)])
    inv = V.inv()
    check(sp.simplify(inv[:,3]*r**3) == sp.Matrix([-2, 4, -4, 2])/3, "tilt weights")
    for j in range(4):
        check((inv[:, j]*r**j).applyfunc(sp.simplify).diff(r).is_zero_matrix, "cost order")
    T = sp.zeros(16, 16)
    for i in range(4):
        for j in range(i+1):
            T[4*i:4*i+4, 4*j:4*j+4] = V.applyfunc(lambda y: y.coeff(r, i-j))
    ranks = []
    for j in range(4):
        J = sp.eye(16)[:, 4*j:4*j+4]
        ranks.append(T.row_join(J).rank()-T.rank())
    check(ranks == [3, 2, 1, 0], "projected jet ranks")
    helix = sp.Matrix([a*sp.cos(w*x), a*sp.sin(w*x), sp.sqrt(1-a*a*w*w)*x])
    normal = sp.Matrix([-sp.cos(w*x), -sp.sin(w*x), 0])
    check(sp.trigsimp(helix.diff(x).dot(helix.diff(x))) == 1, "unit speed")
    check(sp.trigsimp(helix.diff(x).dot(normal.diff(x))) == -a*w**2, "normal sign")
    y, z = sp.symbols("y z", real=True)
    bump = (1-x*x-y*y-z*z)**2
    q = -sp.diff(bump, y, 2)-sp.diff(bump, z, 2)
    check(sp.expand(q - 8*(1-x*x-2*y*y-2*z*z)) == 0, "Hamiltonian constraint")
    inner = (2-5*u)*sp.sqrt(1-u)
    check(sp.simplify(2*sp.diff(u*(1-u)**sp.Rational(3, 2), u) - inner) == 0,
          "ball weights")
    check(sp.integrate(inner, (u,0,1)) == 0, "zero total mass")
    print("Exact helix, interpolation, Hamiltonian and ball identities passed.")
    print("Codimension at allowed costs r^0, r^-1, r^-2, r^-3 =", ranks)


def free_scaled(r, m):
    r = np.asarray(r, dtype=float)
    c = 1/(4*pi**2)
    if m == 0:
        g, gp = c/r**2, -2*c/r**3
    else:
        g, gp = c*m*kve(1,m*r)/r, -c*m**2*kve(2,m*r)/r
    gpp = m*m*g - 3*gp/r
    gppp = m*m*gp - 3*gpp/r + 3*gp/r**2
    a = gp/r
    b = gpp-a
    derivative = 3*a*b/r + gpp*gppp + 2*m*m*gp*gpp + m**4*g*gp
    return -derivative/r+4*(b*b+m*m*gp*gp)/r**2


def free_pair(t, m, order):
    u, weights = roots_laguerre(order)
    p = np.sqrt((u/t)*(2*m+u/t))
    ep = m+u/t
    z, wz = roots_legendre(4)
    a = p[:,None]*z
    transverse2 = p[:,None]**2-a*a
    ww = np.outer(p*weights, wz/2)
    left = a[:,:,None,None]
    right = a[None,None,:,:]
    scalar = ep[:,None,None,None]*ep[None,None,:,None]+m*m+left*right
    square = (scalar**2+transverse2[:,:,None,None]*transverse2[None,None,:,:]/2)/4
    kernel = (left+right)**2*square
    return np.einsum("ij,kl,ijkl",ww,ww,kernel)/(8*pi**4*t*t)


def ball(t, b, relative, n=96):
    x, w = roots_jacobi(n, .5, 0)
    u = (1+x)/2
    w = w/(2*np.sqrt(2))
    r = np.sqrt(t*t+t*b*u)
    dt = t*b*u/(r+t)
    v = relative(r, dt)
    numerator = np.sum(w*(2-5*u)*(v-1))
    denominator = np.sum(w*u*(1-u)*t/r*v)
    check(np.all(np.isfinite(v)) and denominator > 0, "ball quadrature")
    return numerator/(b*denominator)


def free_test(t, m, b=1.):
    return ball(t,b,lambda r,dt: np.exp(-2*m*dt)*free_scaled(r,m)/free_scaled(t,m))


def transverse():
    for m in (0., .1, 1.):
        for t in (2.,8.,128.):
            val = free_scaled(t,m)
            near(free_pair(t,m,112),val,"Wick vs pair",rtol=.0002,atol=0.)
            if m == 0:
                near(val*t**10,28/pi**4, "massless constant")
    print("Independent position-space and spectral stress contractions passed.")
    for b in (.1, 1., 15.):
        for m in (.001,.4,2.,35.):
            near(ball(12.,b,lambda r,dt: np.exp(-m*dt)),m,"pure exponential",rtol=5e-9)
    print("Pure exponentials recovered without a time fit.")
    print("Time      free m=0       free m=1    free m=1 plus 1e-30 gapless weight")
    for t in [2.,8.,16.,32.,64.,128.,512.,2048.]:
        zero, one = free_test(t,0.), free_test(t,1.)
        check(10/np.sqrt(t*t+t)-1e-12 <= zero <= 10/t+1e-12,"gapless bracket")
        check(2 < one, "massive lower spectral edge")
        a = np.exp(-2*(t-2))*free_scaled(t,1.)/free_scaled(2.,1.)
        b = 1e-30*(2/t)**10
        def mixture(r, dt):
            massive = np.exp(-2*dt)*free_scaled(r,1.)/free_scaled(t,1.)
            return (a*massive+b*(t/r)**10)/(a+b)
        mixed = ball(t,1.,mixture)
        print(f"{t:4.0f}      {zero:10.7f}     {one:10.7f}        {mixed:10.7f}")
        if t == 32:
            check(mixed>2, "early false confidence")
        if t == 128:
            near(mixed,zero,"late crossover")
    check(abs(one-2)<.003, "pair threshold approach")


def clover():
    print("Gaussian reference only. The derivative signs use centered lattice differences.")
    print("Time       axial/leading    t times sideways loss at sqrt(t)     t times ball reading")
    rows = []
    for order in (160,280):
        K = lattice.gaussian_calculator(order,240,return_curl=True)
        s = lattice.stress[1,1]
        def component(z):
            k = K(z)
            return 6*np.sum(s*(k @ s @ k.T))
        def D(z):
            shift = 2*lattice.E[1]
            return (2*component(z)-component(z+shift)-component(z-shift))/4
        for t in (16,36,64,100,144):
            axial = t*lattice.E[0]
            direct = D(axial)
            ratio = D(axial+int(np.sqrt(t))*lattice.E[2])/direct
            avg = ball(t,1.,lambda r,dt: np.array(
                [D(axial+n*lattice.E[2])/direct for n in np.rint(np.sqrt(dt*(r+t))).astype(int)]),
                n=96)
            row = (direct/(168/pi**4*t**-10), t*(1-ratio), t*avg)
            if order==280:
                print(f"{t:4}        {row[0]:10.7f}           {row[1]:10.7f}                    {row[2]:10.7f}")
        rows.append(row)
    near(rows[0], rows[1], "clover order stability", rtol=.0005)
    near(row, [1.,5.,10.], "clover asymptotic", rtol=.08)
    print("Expected limits    1                    5                             10")


if __name__ == "__main__":
    exact()
    transverse()
    clover()
