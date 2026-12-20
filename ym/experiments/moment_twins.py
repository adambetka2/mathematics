"""Exact finite checks for the all-order example. No external dependencies."""
from fractions import Fraction as Q
from itertools import product, combinations

axes = range(4)


def fourth(a, b, c, d):
    """Fourth derivative of |x|^-4 at x = (0,0,0,1)."""
    t = (a, b, c, d)
    double = (a == b and c == d) + (a == c and b == d) + (a == d and b == c)
    mixed = sum(t[i] == t[j] and all(t[k] == 3 for k in axes if k not in (i, j))
                for i, j in combinations(axes, 2))
    return 24*double - 192*mixed + 1920*int(all(k == 3 for k in t))


def pair(a, b, c, d):
    return (fourth(a, b, c, d)
            - (a == b)*sum(fourth(i, i, c, d) for i in axes)
            - (c == d)*sum(fourth(a, b, i, i) for i in axes)
            + (a == b and c == d)*sum(fourth(i, i, j, j) for i, j in product(axes, repeat=2)))


def spin_two(a, b, c, d):
    return Q(pair(a, c, b, d) + pair(a, d, b, c), 2) - Q(pair(a, b, c, d), 3)


def curl(a, b, c, d):
    """Mixed curvature derivatives of 1/(4|x|^2) at the same point."""
    def h(i, j):
        return 2*(i == j == 3) - Q(i == j, 2)
    return ((b == c)*h(a, d) - (b == d)*h(a, c)
            - (a == c)*h(b, d) + (a == d)*h(b, c))


def energy(a, b, c, d):
    return sum(curl(a, i, c, j)*curl(b, i, d, j) + curl(a, i, d, j)*curl(b, i, c, j)
               for i, j in product(axes, repeat=2))


def maxwell(a, b, c, d):
    return (energy(a, b, c, d)
            - Q(a == b, 4)*sum(energy(i, i, c, d) for i in axes)
            - Q(c == d, 4)*sum(energy(a, b, j, j) for j in axes)
            + Q(a == b and c == d, 16)*sum(energy(i, i, j, j) for i, j in product(axes, repeat=2)))


def checks():
    for ids in product(axes, repeat=4):
        assert spin_two(*ids) == 80*maxwell(*ids), ids
    assert sum(pair(i, i, j, j) for i, j in product(axes, repeat=2)) == 9*192
    print("All 256 leading Maxwell stress components match. Double trace factor 192.")
    a = [Q(1)]
    for j in range(1, 36):
        a.append(-2*a[-1]/(2**j-1))
    # For a finite stopping index N, the difference does not vanish.
    # Check the precise uncancelled boundary term and the recurrence.
    for n in range(1, 36):
        assert sum(a[:n+1]) == a[n]/2**n
        for z, k in product([Q(-1), Q(-3, 5), Q(0)], range(7)):
            def mom(n, z, k):
                return sum(a[j]*(2**j+z)**k for j in range(n+1))
            assert mom(n, z, k+1) == (1+z)*mom(n, z, k)-2**(k+1)*mom(n-1, z/2, k)
    print("All rational recurrence checks pass through index 35. Infinite sums checked in Lean.")


if __name__ == "__main__":
    checks()
