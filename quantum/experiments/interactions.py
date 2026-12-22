from collections import defaultdict
from functools import cache
from fractions import Fraction as Q
from itertools import product
from math import comb, sqrt

import numpy as np
from scipy.linalg import eigh, eigh_tridiagonal


def apply_kernel(f):
    out = defaultdict(lambda: [Q(0), Q(0)])
    for r, (a, b) in f.items():
        p = 3 + r
        for ell, weight in [(Q(3, 2), Q(9, 16)), (Q(-1, 2), Q(3, 16))]:
            w = p - ell
            c = weight * (a + 2*b/p) / (4*p**2)
            d = weight * b / (4*p**2)
            out[w][0] += (c + 2*d/w) / w**2
            out[w][1] += d / w**2
            out[0][0] -= (c + 2*d/w) / w**2
            out[0][1] += (c + d/w) / w
    return out


def average(f):
    return sum(3*(a + b/(3+r))/(3+r) for r, (a, b) in f.items())


def leading(n, pinned):
    f = {0: (Q(1), Q(0))}
    for _ in range(n):
        f = apply_kernel(f)
        m = average(f)
        yield 2*m
        if pinned:
            f[0][0] -= 2*m


def ordered_endpoints(n):
    total = Q(0)
    for channels in product([(3, 1), (-1, 3), (0, -4)], repeat=n-1):
        weight = Q(1, 4**(2*n-1))
        for _, v in channels:
            weight *= v

        @cache
        def visit(state):
            if all(x == 2 for x in state):
                return Q(1)
            subtotal = Q(0)
            for i, stage in enumerate(state):
                if stage == 2:
                    continue
                if stage == 1 and any(state[j] == 0 for j in (i-1, i+1) if 0 <= j < n):
                    continue
                subtotal += visit(state[:i] + (stage+1,) + state[i+1:])
            if not any(state):
                return subtotal
            rate = 6*state.count(1) - sum(
                u for i, (u, _) in enumerate(channels) if state[i] == state[i+1] == 1)
            assert rate > 0
            return 2*subtotal/rate

        total += weight*visit((0,)*n)
        visit.cache_clear()
    return total


def exact_tests(n=12):
    c = [Q(0), *leading(n, False)]
    b = [Q(0), *leading(n, True)]
    assert c[1] == b[1] == Q(1, 351)
    assert c[2] == Q(4909, 315394560)
    assert b[2] == Q(29, 3893760)
    fourth = Q(1, 36)*(Q(1, 4)/Q(9, 2) + Q(3, 4)/Q(13, 2) - Q(1, 6))
    assert fourth == c[1]/24
    assert 1/Q(12*36)-1/Q(9*16*8) == Q(5, 3456)
    assert ordered_endpoints(1) == Q(1, 12)
    for d in range(1, 6):
        assert ordered_endpoints(d+1) == c[d]/24
    nu = [(Q(3, 2), Q(3, 64)), (Q(-1, 2), Q(1, 64))]
    hs = Q(0)
    for i, ri in nu:
        for j, rj in nu:
            h = 6-j
            hs += (2*ri*rj/(6-i-j))*(Q(4, 81)/h + Q(4, 27)/h**2 + Q(2, 9)/h**3)
    pinned_hs = hs - 2*c[2] + c[1]**2
    assert hs == Q(703, 17248140)
    assert pinned_hs == Q(19589, 1103880960)
    assert c[3]/c[2] > Q(61, 10000) and b[3]/c[3] < Q(1, 3)
    assert pinned_hs < (Q(7, 10)*Q(61, 10000))**2
    print("Exact interval orders and integral operator agree through 6 faces.")
    print("d  energy magnitude C[d+1]     free response       pinned response    retained")
    for d in range(1, n+1):
        assert b[d] == c[d] - sum(b[i]*c[d-i] for i in range(1, d))
        assert 0 < b[d] <= c[d]
        if d >= 3:
            assert b[d]/c[d] < Q(1, 3)*Q(7, 10)**(d-3)
        assert Q(1, 702)**d <= c[d]/2 <= Q(1, 126)**d
        print(f"{d:2d}  {float(c[d]/24):.12e}       {float(c[d]/6):.9e}    "
              f"{float(b[d]/6):.9e}    {float(b[d]/c[d]):.8f}")
    for d in (1, 2, 3):
        print(f"d={d} exact C={c[d]/24}  free={c[d]/6}  pinned={b[d]/6}  ratio={b[d]/c[d]}")
    u, v = Q(1140, 1000), Q(888, 1000)
    assert u**2 > Q(12, 11)**3 and v**2 > Q(12, 13)**3
    assert Q(8, 3)*(u+v-2) < Q(1, 12)
    print("Remainder in the absolute row sum at 1/64 is below 1/12.")


@cache
def radial(i, j):
    if i:
        return radial(i-1, j) * Q(2*i-1, 2*(i+j+1))
    if j:
        return radial(0, j-1) * Q(2*j+1, 2*(j+1))
    return Q(1)


@cache
def moment(i, j, k):
    if (i+k) % 2 or (j+k) % 2:
        return Q(0)
    return sum(Q(comb(k, 2*l), 2*l+1)*radial((i+k)//2-l, l)*radial((j+k)//2-l, l)
               for l in range(k//2+1))


def ritz_matrices(degree):
    basis = [(i, j, h-i-j) for h in range(degree+1) for i in range(h+1)
             for j in range(h-i+1)]
    gram, kinetic, px, py = np.zeros((4, len(basis), len(basis)))
    scale = ((4, 1, 3), (1, 4, 3), (3, 3, 6))
    for row, a in enumerate(basis):
        for col, b in enumerate(basis[:row+1]):
            ijk = [x+y for x, y in zip(a, b)]
            i, j, k = ijk
            g = moment(*ijk)
            energy = Q(0)
            for u, au in enumerate(a):
                for v, bv in enumerate(b):
                    if au*bv:
                        t = ijk.copy()
                        t[u] -= 1
                        t[v] -= 1
                        if u != v:
                            t[3-u-v] += 1
                        energy += Q(au*bv*scale[u][v], 4)*(moment(*t)-g)
            for mat, value in [(gram, g), (kinetic, energy), (px, moment(i+1, j, k)),
                               (py, moment(i, j+1, k))]:
                mat[row, col] = mat[col, row] = float(value)
    return gram, kinetic, px, py


def single(s):
    j = np.arange(32, dtype=float)
    energy, vec = eigh_tridiagonal(j*(j+2), np.full(len(j)-1, -s/2), select='i',
                                    select_range=(0, 0), lapack_driver="stebz")
    v = vec[:, 0]
    return energy[0], np.dot(j*(j+2), v*v), np.dot(v[1:], v[:-1])


def variational():
    mats = ritz_matrices(8)
    print("\nTwo adjacent faces. Floating point variational estimates, not error bounds.")
    print(" s     t       energy saved       residual bound    degree 6 to 8 change")
    for s, t in [(0.05, 0.05), (0.25, 0.4), (1., 1.), (1., -1.), (2., 3.)]:
        es, ks, rs = single(s)
        et, kt, rt = single(t)
        var = ks*kt/12
        delta = 1.5*(s*rs/ks + t*rt/kt) - 1
        lower = 2*var/(sqrt(delta**2 + 4*var)+delta)
        e = []
        for n in (6, 8):
            size = comb(n+3, 3)
            g, k, x, y = [a[:size, :size] for a in mats]
            eig = eigh(k-s*x-t*y, g, eigvals_only=True, subset_by_index=[0, 0])[0]
            e.append(es+et-eig)
        assert e[-1] > lower > 0 and e[-1] >= e[0] - 1e-12
        if s == 0.05:
            assert abs(e[-1]/(s*t)**2*8424-1) < 0.002
        print(f"{s:4.2f} {t:5.2f}    {e[-1]:.10e}   {lower:.10e}   {abs(e[-1]-e[0]):.2e}")


def exchange_chain():
    print("\nExchange chain at zero bulk field. Integer identities in the one-flip space.")
    for n in (3, 8, 24, 96):
        j = np.arange(1, n+1)
        eye = np.eye(n, dtype=np.int64)
        diff = eye - np.eye(n, k=-1, dtype=np.int64)
        h = diff.T @ diff
        response = 2*np.minimum.outer(j, j)
        assert np.array_equal(h @ response, 2*eye)
        assert h[0, -1] == 0 and response[0, -1] == 2
        bound = Q(int(j @ h @ j), int(j @ j))
        assert bound == Q(6, (n+1)*(2*n+1))
        print(f"N={n:2d}  gap <= {bound}  free end response 2  fixed interior 0")


def static_test():
    for m in (0., 0.01, 1., 5.):
        for t in (0.03, 0.4, 2.):
            v, sigma = 0.75, 0.6
            drop = -np.linalg.eigvalsh([[0., -t*sigma], [-t*sigma, m-t*v]])[0]
            assert abs(t*v + (t*sigma)**2/drop - drop - m) < 1e-12
            for eps in (0.0001, 0.2, 0.75):
                blind = -np.linalg.eigvalsh([[0., 0., -t], [0., eps, 0.], [-t, 0., 1.]])[0]
                assert abs(blind - (sqrt(1+4*t*t)-1)/2) < 1e-12
    print("Static bound saturates on two levels. A missing third level leaves the curve unchanged.")


if __name__ == "__main__":
    exact_tests()
    variational()
    exchange_chain()
    static_test()
