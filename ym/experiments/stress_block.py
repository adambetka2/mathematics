"""Compact divergence trial for a conserved Gaussian improvement tensor in 4D.

The spatial kernel is the first derivative of a compact radial polynomial.
All measured quantities are continuum Gaussian integrals, not Wilson data.
The exponentials common to the numerator and denominator are removed.
"""
from math import exp, pi, sqrt, log
from scipy.integrate import quad
from scipy.special import spherical_jn


def integral(f, end):
    return quad(f, 0, end, epsabs=1e-14, epsrel=3e-11, limit=500)[0]


def smooth_ball(q, radius):
    """Fourier transform of (1 - |x|^2/radius^2)_+^3 on R^3."""
    z = q * radius
    return 4 * pi * radius**3 * (48 / 945 if z == 0 else
                                 48 * spherical_jn(4, z) / z**4)


def shape(radius):
    # g = d_1 f, and integral |grad g|^2 = integral |Laplacian f|^2 / 3.
    g2 = 48 * pi * radius * integral(lambda r: r**4 * (1-r*r)**4, 1)
    dg2 = 4*pi/(3*radius) * integral(
        lambda r: r**2 * (-18 + 60*r*r - 42*r**4)**2, 1)
    return g2, dg2


def w_avg(p):
    # Angular mean of |exp(ip_1/2)-exp(-ip_1/2)|^2.
    if p < .03:
        return p*p*(1/3 - p*p*(1/60 - p*p*(1/2520 - p*p/181440)))
    return 2 * (1 - spherical_jn(0, p))


def measurement(t, mass, radius=2., cutoff=90.):
    """Return exp(mt) B, squared fraction, and its time-odd upper limit."""
    # The radial variable x is t*(sqrt(m^2+p^2)-m), so there is no
    # large-time subtraction and no need to resolve a shrinking peak.
    def p(x):
        return sqrt(x/t * (2*mass + x/t))

    def signal(x):
        return exp(-x) * p(x)**5 * w_avg(p(x)) / (4*pi**2*t)

    def mixed(x):
        r = p(x)
        return (exp(-x/2) * t * (mass+x/t) * r**4 * spherical_jn(1, r/2)
                * smooth_ball(sqrt(t)*r, radius) / pi**2)

    # Rescale integrals before quadrature to keep absolute error meaningful.
    bscale = t**(4.5 if mass else 8)
    nscale = t**(1.5 if mass else 5)
    b = integral(lambda x: signal(x)*bscale, cutoff) / bscale
    numerator = integral(lambda x: mixed(x)*nscale, cutoff) / nscale
    g2, dg2 = shape(radius)
    cost = t**1.5 * ((2 + 2*mass**2/3)*g2 + 2*dg2/(3*t))
    fraction = numerator**2 / (b*cost)
    previous = integral(lambda x: signal(x)*bscale*exp(mass+x/t), cutoff) / bscale
    two_back = integral(lambda x: signal(x)*bscale*exp(2*(mass+x/t)), cutoff) / bscale
    ceiling = (two_back-b)/(two_back+b)
    assert 0 < fraction <= ceiling + 1e-11
    assert fraction**2 <= 3*(2*radius)**2*log(previous/b) + 1e-11
    return b, fraction, ceiling


def massive_limit(mass, radius=2.):
    # Independently integrate in scaled physical space. At late times the
    # Poisson kernel tends to (mass/pi)^(3/2) exp(-mass |u|^2), u=x/sqrt(t).
    g2, _ = shape(radius)
    def integrand(r):
        return (r**4 * (1-(r/radius)**2)**2 *
                (20*mass**2 - 8*mass**3*r*r) * exp(-mass*r*r))
    product = 8*pi/radius**2 * (mass/pi)**1.5 * integral(integrand, radius)
    b = 35*mass**3.5 / (2*(2*pi)**1.5)
    return product**2 / (b*(2+2*mass**2/3)*g2)


def packed(t, mass, radius=2.):
    """Translation-averaged squared response for disjoint fixed balls.

    Compare f to its spatial derivative on the same packing. Spin axes are
    aligned with the difference in the measured stress. No growing radius.
    """
    f0 = smooth_ball(0, radius)
    f2 = 4*pi*radius**3 * integral(lambda u: u*u*(1-u*u)**6, 1)
    g2, dg2 = shape(radius)
    volume = (2*radius)**3
    price = (2 + 2*mass**2/3)*f2 + 2*g2
    dprice = (2 + 2*mass**2/3)*g2 + 2*dg2/3

    def weight(x, order):
        p = sqrt(x/t * (2*mass + x/t))
        value = (t**(4.5 if mass else 8) * exp(-x) * p**5
                 * w_avg(p) / (4*pi**2*t))
        if order == 0:
            return value
        value *= 2*(mass+x/t)*smooth_ball(p, radius)**2
        if order == 2:
            # Angular average of u^2 w(pu) divided by that of w(pu).
            value *= p*p * (1/3 + 4*spherical_jn(2, p)/(3*w_avg(p)) if p else 3/5)
        return value

    b, scalar, dipole = [integral(lambda x: weight(x, order), 90.)
                         for order in range(3)]
    scalar /= b*price*volume
    dipole /= b*dprice*volume
    asym = f0**2/(price*volume) * (2*mass if mass else 16/t)
    dasym = f0**2/(dprice*volume) * (10.8*mass**2/t if mass else 864/t**3)
    return scalar, dipole, asym, dasym


if __name__ == "__main__":
    print("Gaussian conserved improvement tensor, compact radius 2 sqrt(t), time radius 1")
    print("mass       t       exp(mt) B         fraction       odd ceiling")
    for m in (0., 1.):
        for t in (4, 16, 64, 256, 1024, 4096, 65536):
            b, frac, bound = measurement(t, m)
            other = measurement(t, m, cutoff=128.)[1]
            assert abs(frac-other) < 1e-8 * frac
            print(f"{m:.0f}   {t:7d}    {b:13.6e}    {frac:13.6e}    {bound:13.6e}")
        if m:
            asym = massive_limit(m)
            assert abs(asym-frac) < 1e-4 * asym
            print(f"massive fraction limit = {asym:.9f}")
        else:
            assert abs(frac/measurement(t/4, m)[1]*128-1) < .005
            print("massless fraction = O(t^(-7/2))")
    print("\nDisjoint balls, radius 2 fixed, spacing 4, average over translations")
    print("mass       t         scalar      derivative   scalar/asym   deriv/asym")
    for m in (0., 1.):
        for t in (16, 256, 4096, 65536):
            scalar, dipole, asym, dasym = packed(t, m)
            assert 0 < min(scalar, dipole) <= max(scalar, dipole) <= measurement(t, m)[2]
            print(f"{m:.0f}   {t:7d}    {scalar:13.6e}  {dipole:13.6e}  "
                  f"{scalar/asym:11.6f}  {dipole/dasym:11.6f}")
        assert abs(scalar/asym-1) < .001 and abs(dipole/dasym-1) < .001
