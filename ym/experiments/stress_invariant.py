"""Equation checks on individual invariant-mass shells, without lattice data."""
from math import exp, hypot, pi, sin, sqrt
import numpy as np
from scipy.integrate import quad
from scipy.special import kve


def integral(f):
    return quad(f, 0., 100., epsabs=1e-14, epsrel=2e-11, limit=1200)[0]


def w(p):
    if p < .03:
        x = p*p
        return x*(1/6-x*(1/120-x*(1/5040-x/362880)))
    return 1-sin(p)/p


def direct(m, t, weight):
    # u=t(E-m), dp=E/(tp) du. The output has exp(mt) factored out.
    def f(u):
        p = sqrt(u*(2*m*t+u))/t
        E = m+u/t
        return (2*pi/t)*exp(-u)*p**5*m*m/E*weight(p)
    return integral(f)


def unweighted(m, t, power):
    return integral(lambda u: (2*pi/t)*exp(-u) *
                    (sqrt(u*(2*m*t+u))/t)**(1+power))


def local(m, t):
    # Construct J from K and the contraction of the temporal row.
    j = 15*m**4*unweighted(m, t, 0) + 20*m*m*unweighted(m, t, 2)
    assert abs(j/(m*m*t*t*unweighted(m, t, 4))-1) < 1e-8
    return j


def check_contractions():
    # Continue each boosted spatial polarization back to Euclidean slots.
    wick = np.diag([1j, 1, 1, 1])
    for k in (0., .1, 1., 10.):
        boost = np.eye(4)
        boost[0, 0] = boost[1, 1] = sqrt(1+k)
        boost[0, 1] = boost[1, 0] = sqrt(k)
        for H in (np.eye(3), np.diag([1., -1., 0.]),
                  np.array([[0., 1., 0.], [1., 0., 0.], [0., 0., 0.]])):
            total = 0.
            for i in range(3):
                T = np.zeros((4, 4))
                T[1:, 1:] = np.roll(H, (i, i), axis=(0, 1))
                S = -wick @ boost @ T @ boost.T @ wick
                R = S.trace()*S.diagonal()+2*(S*S).sum(axis=1)
                total += (R.sum()-4*R[0])/3
            expected = (1+4*k/3)*(H.trace()**2+2*(H*H).sum())
            assert abs(total/expected - 1) < 1e-12


def check_transverse():
    # Sum an orthonormal basis for the five rest spin-two polarizations.
    elements = [np.diag([1., -1., 0.])/sqrt(2),
                np.diag([1., 1., -2.])/sqrt(6)]
    for i, j in ((0, 1), (0, 2), (1, 2)):
        x = np.zeros((3, 3))
        x[i, j] = x[j, i] = 1/sqrt(2)
        elements.append(x)
    for k in (.01, .5, 5., 100.):
        B = np.eye(4)
        B[0, 0] = B[1, 1] = sqrt(1+k)
        B[0, 1] = B[1, 0] = sqrt(k)
        modes = np.array([B[:, 1:] @ x @ B[:, 1:].T for x in elements])
        longitudinal = sum(modes[:, 0, 0]**2)/k**2
        assert abs(sum(modes[:, 0, 2]**2)/(k*longitudinal)-.75) < 1e-12
        assert abs(sum(modes[:, 1, 1]**2)/longitudinal/(1+k)**2-1) < 1e-12
        scalar = B[:, 1:] @ B[:, 1:].T
        assert scalar[0, 2] == 0


def check_uv():
    # dnu=m dm gives the scale-invariant raw energy two-point function.
    # At t=1 use x=|p|/E. The raw momentum weight is x^6 E^7.
    def average(f):
        return quad(lambda x: x**6*f(x), 0., 1.)[0]*7
    ratio = integral(lambda E: E**8*exp(-E))/integral(lambda E: E**7*exp(-E))
    assert abs(ratio*average(lambda x: 1-x*x) - 16/9) < 1e-12
    late = integral(lambda E: E**10*exp(-E))/integral(lambda E: E**9*exp(-E))
    late *= 9*quad(lambda x: x**8*(1-x*x), 0., 1.)[0]
    assert abs(late - 20/11) < 1e-12
    k_over_p = 15*average(lambda x: (1-x*x)**2/x**4)
    assert abs(k_over_p - 8) < 1e-12
    assert abs((16/9)*(5/3)/k_over_p - 10/27) < 1e-12


def transform(m, t):
    # Same scaling as direct(). K includes scalar and shear, with shell weight 1.
    def K(v):
        return 30*pi*m**5*kve(1, m*v)/v
    def tail(u):
        v = t+u/m
        return exp(-u)*K(v)/m*(4*v**3/t**7 - .5/v**4)
    return 7*K(t)/(6*t**3) + integral(tail)


if __name__ == "__main__":
    check_contractions()
    check_transverse()
    check_uv()
    worst = 0.
    print("mass time   lower/direct   upper/direct   transform relative error")
    for m in (.05, .5, 1., 5., 25.):
        for t in (.25, 1., 4., 16., 64.):
            a = hypot(t, 1)
            raw = direct(m, t, w)
            low = exp(-m*(a-t))*transform(m, a)
            high = transform(m, t)
            half_d = direct(m, t, lambda p: hypot(p, m)*w(p)/(m*m))
            j_a = exp(-m*(a-t))*local(m, a)/a**3
            lo_j = max(j_a, 7*j_a/6-half_d/a)
            hi_j = 7*local(m, t)/(6*t**3)
            assert lo_j <= raw*(1+1e-9) and raw <= hi_j*(1+1e-9)
            err = abs(high/direct(m, t, lambda p:p*p/6)-1)
            worst = max(worst, err)
            assert low <= raw*(1+1e-9) and raw <= high*(1+1e-9)
            assert err < 1e-8
            print(f"{m:5g} {t:4g}   {low/raw:12.8g}   {high/raw:12.8g}    {err:.3g}")
    print("worst relative error", worst)
