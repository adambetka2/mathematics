"""Scalar and transfer controls only. See notes/wightman/decay-countermodels.md."""
from fractions import Fraction
from math import comb, exp, fsum, isclose, log, pi, sin


def moment(order, n, soft):
    # Uniform on alternate subintervals, with binomial mixing.
    d = order + 1
    numerator = sum(comb(order, k) * ((k + 1)**(n+1) - k**(n+1))
                    for k in range(d) if ((order-k) % 2 == 0) == soft)
    return Fraction(numerator, 2**(order-1) * (n+1) * d**n * (n+3)**8)


def matching_polynomials(factors):
    # For a=1, factors are exp(t_i), including 1 for the zero-time jet.
    coeff = [1]
    for c in factors:
        coeff = [x-c*y for x,y in zip(coeff+[0], [0]+coeff)]
    return [max(x,0) for x in coeff], [max(-x,0) for x in coeff]


def jet(poly, c, j):
    return sum(Fraction(w*(-k)**j, c**k) for k,w in enumerate(poly))


def trace(r, mesh):
    return 1 + fsum(2*k*exp(-2*pi*k) for k in range(1, r*mesh+1))


def contrast(r, mesh, n):
    h = 2*pi/r
    total = seam = 0.
    angular = 0.
    assert 0 <= n < r-2
    for k in range(1, r*mesh+1):
        energy = k*h
        angular += 4*sin(energy/2)**2
        seam += 2*angular*exp(-2*pi*k)
        total += h*energy**7 * angular/k * (
            exp(-(n+3)*energy) + exp(-(r-n-1)*energy))
    z = trace(r, mesh)
    return total/z, seam/z


def limit(n):
    t = n+3
    q = exp(-2*pi)
    # Integral of E^7 exp(-tE) * 2(1-sin(E)/E).
    return 2*(5040/t**8 - 720*((t-1j)**-7).imag)/(1+2*q/(1-q)**2)


if __name__ == '__main__':
    factors = [1]*10 + [2]*3 + [3,5,7,11,101]
    soft, hard = matching_polynomials(factors)
    assert soft[0] == 1 and hard[0] == 0 and hard[1] > 0
    for c in set(factors):
        multiplicity = factors.count(c)
        for j in range(multiplicity+1):
            assert (jet(soft,c,j) == jet(hard,c,j)) == (j < multiplicity)
    print("Exact times and derivative multiplicities passed")
    for order in (1, 2, 8, 32, 100):
        for n in range(order+1):
            assert (moment(order,n,True) == moment(order,n,False)) == (n < order)
    print("Exact rational prefix checks passed through order 100")
    print("R   B(4)/limit(4)   R^2*seam    pressure(L=1)")
    for r in (32,128,512,2048,8192):
        mesh = 3
        b, seam = contrast(r,mesh,4)
        pressure = 81*log(trace(2,mesh))-log(trace(6,mesh))
        assert pressure > 151/100000
        print(r, b/limit(4), r*r*seam, pressure)
    assert isclose(b,limit(4),rel_tol=.005)
    for n in (0, 1, 10, 100, 1000):
        ratio = limit(n+1)/limit(n)
        assert 0 < ratio < ((n+3)/(n+4))**8
        print("n", n, "ratio", ratio)
