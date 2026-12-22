from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import sqrt


@cache
def strips(shape, n):
    if n < 0:
        return ()
    a, b, c = shape
    return tuple((a+n-i-j, b+i, c+j) for i in range(min(n, a-b)+1)
                 for j in range(min(n-i, b-c)+1))


@cache
def tensor(x, y):
    a, b = x
    c, d = y
    base = (a+b, b, 0)
    out = Counter()
    for r, sign in ((0, 1), (1, -1)):
        for mid in strips(base, c+d+r):
            for i, j, k in strips(mid, d-r):
                out[i-j, j-k] += sign
    assert min(out.values()) >= 0
    return tuple(sorted((z, m) for z, m in out.items() if m))


def dim(x):
    a, b = x
    return (a+1)*(b+1)*(a+b+2)//2


def cas3(x):
    a, b = x
    return 2*(a*a+a*b+b*b+3*(a+b))


@cache
def moments(x, y):
    size = dim(x)*dim(y)
    tot = first = second = absolute = low = 0
    for z, m in tensor(x, y):
        v = dim(z)*m
        t = cas3(x)+cas3(y)-cas3(z)
        tot += v
        first += t*v
        second += t*t*v
        absolute += abs(t)*v
        if sum(z) < 2:
            low += abs(t)*v
        assert sum(z) <= sum(x)+sum(y)
    assert tot == size and first == 0 and 2*second == size*cas3(x)*cas3(y)
    return F(absolute, 6*size), F(low, 6*size)


def sym(x, y):
    return tuple((a+b)/2 for a, b in zip(moments(x, y), moments(x[::-1], y)))


def weight(x):
    k = min(x)
    j, i = divmod(abs(x[0]-x[1]), 2)
    return F(8*i+14*j, 3) + F(9*k, 2)


def majorant():
    k = F(5, 48)
    f = (1, 0)
    c = F(cas3(f), 3)
    same = adjacent = 0
    for u in [f, f[::-1]]:
        for z, mult in tensor(f, u):
            cz = F(cas3(z), 3)
            shift = abs(2*c-cz)/2
            if cz:
                same += mult*dim(z)**2 * 4*shift*weight(z)/cz / 2
            adjacent += 81*mult*F(dim(z), 9)*shift*(6*c+weight(z))/(6*c+cz) / 2
    seed = (same+12*adjacent)/(4*c)**2
    assert (same, adjacent, seed) == (F(448, 5), F(10770, 187), F(821223, 119680))

    def disc(b):
        u, v = 9*b, seed*b**2
        return (1-2*k*(u+v))**2 - 4*k**2*(F(96, 49)*u*v+F(64, 65)*v*v)

    print("SU(3) identical, adjacent, degree two", same, adjacent, seed)
    for b, floor in [(F(1, 4), F(346, 100)), (F(28, 100), F(679, 1000)),
                     (F(2812, 10000), F(64, 1000))]:
        assert 1 > 2*k*(9*b+seed*b*b) and (4*c)**2*disc(b) > floor**2
        print(f"  b={float(b):.4f}   D={float(disc(b)):.10f}   4 c_F sqrt(D)={4*float(c)*sqrt(disc(b)):.9f}")
    assert disc(F(28121, 100000)) > 0 > disc(F(28122, 100000))


def ten_orders():
    from math import ceil
    k, b = F(5, 48), F(282, 1000)
    scale = 10**9
    def up(q):
        return F(ceil(q*scale), scale)
    w = [F(0), 9*b, up(F(821223, 119680)*b*b)]
    for n in range(3, 11):
        conv = sum(w[i]*w[n-i] for i in range(1, n))
        w.append(up(k * F(16*n, 16*n+1) * conv))
    r = k*sum(x*y for i, x in enumerate(w) for j, y in enumerate(w) if i+j > 10)
    M = sum(w)
    assert M <= F(398654, 100000) and r <= F(68704, 1000000)
    h = F(768, 1000)
    assert r+2*k*M*h+k*h*h < h
    assert 1-2*k*(M+h) >= F(947, 100000)
    assert F(32, 3)*F(947, 100000) > F(101, 1000)
    print("SU(3) b=0.282 weights in billionths", [int(x*scale) for x in w])
    print(f"  M={float(M):.9f}   r={float(r):.12f}   retained={float(1-2*k*(M+h)):.9f}")


def longer_bound(B, degree, floor):
    Q = 10**36
    b = F(B)
    def ceildiv(a, d):
        return (a+d-1)//d
    u, v = 9*b, F(821223, 119680)*b**2
    w = [0, ceildiv(u.numerator*Q, u.denominator),
         ceildiv(v.numerator*Q, v.denominator)]
    paid = 0
    for n in range(2, degree+1):
        convolution = sum(w[i]*w[n-i] for i in range(1, n))
        paid += convolution
        if n > 2:
            w.append(ceildiv(80*n*convolution, 48*(16*n+1)*Q))
    tot = sum(w)
    unpaid = tot**2-paid
    assert unpaid == sum(w[i]*sum(w[degree-i+1:]) for i in range(1, degree+1))
    disc = (48*Q-10*tot)**2-100*unpaid
    s = F(floor)
    assert 10*tot < 48*Q and disc*s.denominator**2 > (48*Q*s.numerator)**2
    print(f"  b={B}  degree={degree}  retained > {floor}  physical lower > {F(32,3)*s}")


def check(n=10):
    k = F(5, 48)
    f = (1, 0)
    blocks = [f, (2, 0), (1, 1)]
    for i, x in enumerate(blocks):
        for y in blocks[i:]:
            a, low = sym(x, y)
            print(f"SU(3) {x} x {y}   mean={a}   low={low}   budget={k*weight(x)*weight(y)}")
            assert 2*low <= a <= k*weight(x)*weight(y)
            if x == f:
                assert a == k*weight(x)*weight(y)
    labels = [(j, d-j) for d in range(1, n+1) for j in range(d+1)]
    minimum = {x: sym(f, x)[0]/(k*weight(f)) for x in labels}
    worst = F(0)
    for x in labels:
        assert minimum[x] <= weight(x) <= F(cas3(x), 3)
        if sum(x) > 1:
            assert weight(x)+F(2, 3) <= sum(x)*weight(f) <= F(cas3(x)-2, 3)
        for y in labels:
            a, low = sym(x, y)
            assert a <= k*weight(x)*weight(y)
            worst = max(worst, a/(k*minimum[x]*minimum[y]))
    print(f"SU(3) {len(labels)**2} ordered pairs through a+b={n} pass")
    print(f"Observed maximum ratio using conjectural fundamental prices only = {worst}")
    majorant()
    ten_orders()
    print("SU(3) higher-order bounds outside Lean")
    for args in [("0.25", 192, "0.3245"), ("0.282", 192, "0.0272"),
                 ("0.2822", 192, "0.0098"), ("0.2822", 1024, "0.01024"),
                 ("0.282232", 1024, "0.00124")]:
        longer_bound(*args)


if __name__ == "__main__":
    check()
