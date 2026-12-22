from math import exp, pi

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import (i0e, i1e, j1, kv, roots_genlaguerre, roots_jacobi,
                           roots_laguerre, roots_legendre, spherical_jn)

from experiment import check, free_scaled, near


def ball_kernel(s):
    s = np.asarray(s,dtype=float)
    a = np.maximum(1e-8, s)
    phi, phip = 3*spherical_jn(1,a)/a, -3*spherical_jn(2,a)/a
    return np.where(s < .0005, 2*s**4/175, 1-phi**2-5*phip**2)


def coordinates(n):
    v, w = roots_jacobi(n, .5, 0)
    return (v+1)/2,w/w.sum()


def direct_ball(tau):
    u, w = coordinates(64)
    a = np.sqrt(u)
    t = tau*np.outer(a,a)
    scale = np.exp(-tau*(a[:,None]-a[None,:])**2/2)
    integrand = scale*(i0e(t)+5*np.outer(a,a)*i1e(t))
    return 1-w@integrand@w


def spectral_ball(tau):
    u, w = roots_laguerre(96)
    return w @ ball_kernel(np.sqrt(2*tau*u))


def finite_ball(t,m, n=44, b=1.):
    u, w = coordinates(n)
    v, q = roots_legendre(n)
    dot = np.outer(np.sqrt(u),np.sqrt(u))[:,:,None]*np.cos(pi*(1+v))
    s = u[None,:,None]+u[:,None,None]-2*dot
    r = np.sqrt(t*t+t*b*s)
    signal = np.exp(-2*m*t*b*s/(r+t))*free_scaled(r,m)/free_scaled(t,m)
    return 1-w@((signal*(1+5*dot))@(q/2))@w


def tail_by_position(t, m, c):
    def integrand(u):
        r = np.sqrt(t*t+t*u*u)
        growth = np.exp(-2*m*t*u*u/(r+t))
        return c*j1(c*u)*growth*free_scaled(r,m)/free_scaled(t,m)
    val, error = quad(integrand, 0, np.inf, epsabs=2e-10,epsrel=2e-10,limit=800)
    check(error < 1e-8,"radial integration")
    return 1-val


def massless_tail_by_spectrum(t, c):
    q, w = roots_genlaguerre(144,9)
    y = np.sqrt(q*q+c*c*t)
    return w @ (q/y*np.exp(q-y))/w.sum()


def massless_exact(t, c):
    a = c*np.sqrt(t)
    return 2*(a/2)**5*kv(5,a)/24


def check_kernels():
    vals = np.geomspace(.01, 30, 2000)
    kvals = ball_kernel(vals)
    check(np.all((kvals > 0) & (kvals <= 1)), "plane wave residual")
    check(np.all(kvals <= (2/175)*vals**4+1e-13), "affine interpolation estimate")
    print("b Gamma     ball projection by position    by momentum")
    for tau in (0.,.01,.5,2.,5.,12.):
        a,b = direct_ball(tau),spectral_ball(tau)
        near(a,b,"residual integral",atol=2e-11)
        print(f"{tau:7.3f}        {abs(a):.10f}            {b:.10f}")
    near(ball_kernel(0.),0.,'constant removed')


def run():
    check_kernels()
    print("Time       massless ball    massive ball    massless band     massive band")
    for t in (2.,8.,32.,128.,512.,2048.):
        rr = [finite_ball(t, m) for m in (0.,1.)]
        pp = []
        for m in (0.,1.):
            low,high = [tail_by_position(t,m,c) for c in (1.,3.)]
            if m==0:
                for p,c in ((low,1.),(high,3.)):
                    exact = massless_exact(t,c)
                    near(p,exact,"disk transform",atol=1e-9)
                    near(massless_tail_by_spectrum(t,c),exact,"positive spectral tail",
                         rtol=2e-7,atol=1e-60)
                low,high = [massless_exact(t,c) for c in (1.,3.)]
            check(0<=high<=low<1, "band probabilities")
            pp.append(low-high)
        print(f"{t:5.0f}       {rr[0]:.9f}      {rr[1]:.9f}     {pp[0]:.9f}       {pp[1]:.9f}")
    target = exp(-.25)-exp(-2.25)
    near(rr, [0.,spectral_ball(2.)],"ball limit",atol=.0007)
    near(pp,[0.,target],"band limit",atol=.0009)
    print(f"Limits      0                {spectral_ball(2.):.9f}     0                 {target:.9f}")
    radius_test()
    print("All checks passed.")


def kernel_degree(s, L):
    return 1-1.5*sum(n*(n+1)*(2*n+1)*(spherical_jn(n,s)/s)**2 for n in range(1,L+2))


def radius_test():
    from numpy.polynomial.legendre import legvander
    x, w = roots_legendre(120)
    w *= .75*(1-x*x)
    s = np.linspace(.2,35,411)
    for L in (0,1,2,3,6):
        N = L+1
        Q = np.linalg.qr(np.sqrt(w[:,None])*legvander(x,L))[0]
        wave = np.sqrt(w[:,None])*np.exp(1j*np.outer(x,s))
        direct = np.sum(abs(wave-Q @ (Q.T @ wave))**2,axis=0)
        near(kernel_degree(s,L),direct,"polynomial least-squares",atol=2e-13)
        h = 1e-4
        fd = (kernel_degree(s+h,L)-kernel_degree(s-h,L))/(2*h)
        product = 3*N*(N+1)*(N+2)*spherical_jn(N,s)*spherical_jn(N+1,s)/s**2
        near(fd,product,"Bessel telescoping",atol=7e-10)
        check(np.min(product)<0,"one-wave oscillation")
        for a in (1.,7.,35.):
            def integrated(y):
                return quad(lambda k: kernel_degree(k*np.sqrt(y),L)*k*np.exp(-k*k/2),
                            0,13,epsabs=2e-12)[0]
            slope = (integrated(a*np.exp(h))-integrated(a*np.exp(-h)))/h
            positive = (3*N*(N+1)*(N+2)/a)*quad(
                lambda z: spherical_jn(N+1,z)**2*np.exp(-z*z/(2*a))*((N+2)/z+z/(2*a)),
                0,13*np.sqrt(a),epsabs=1e-14)[0]
            check(slope>0, "positive integrated derivative")
            near(slope, positive, "positive integral identity",atol=2e-9)
    print("Polynomial QR, oscillation and strict averaged slope agree for degrees 0, 1, 2, 3, 6.")
    critical = brentq(lambda a:direct_ball(a)-.5,.1,30.)
    def by_spectrum(a):
        return quad(lambda k:float(ball_kernel(k*np.sqrt(a)))*k*np.exp(-.5*k*k),
                    0,14,epsabs=2e-12)[0]
    near(by_spectrum(critical),.5,"half-height calibration")
    print("Affine calibration at half height =",critical)
    print("Time       massless R50/t     massive R50^2/t    massive Gamma estimate")
    for t in (8.,32.,128.,512.,2048.):
        massless = brentq(lambda x:finite_ball(t,0.,n=28,b=x*x*t)-.5,.1,4.)
        massive = brentq(lambda b:finite_ball(t,1.,n=24,b=b)-.5,.1,7.)
        if t==8.:
            anchor=massless
        near(massless,anchor,"scale-invariant radius")
        near(finite_ball(t,1.,n=38,b=massive),.5,"radius quadrature",atol=1e-8)
        print(f"{t:5.0f}         {massless:.7f}           {massive:.7f}           {critical/massive:.7f}")
    near(massive,critical/2,"diffusive radius limit",rtol=.002)


if __name__ == "__main__":
    run()
