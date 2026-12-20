"""Recompute the finite determinants by exact integer interpolation.

Use data only from the original certificates. No kernel calculation, parity
elimination or multiplication of Laurent series is used. Run in this folder
with uv run python independent.py. Sympy is imported by the original data module.
"""
from math import factorial
from order7 import base, block
from curves import curves


def sub(a, b):
    return a[0] - b[0], a[1] - b[1]


def mul(a, b):
    return a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0]


def exact_div(a, b):
    p, q = mul(a, (b[0], -b[1]))
    d = b[0]**2 + b[1]**2
    if not d or p % d or q % d:
        raise ArithmeticError("inexact Gaussian integer division")
    return p//d, q//d


def det(A):
    """Fraction-free elimination over Z[i], including row pivoting."""
    sign, prev = 1, (1, 0)
    n = len(A)
    for k in range(n-1):
        if A[k][k] == (0, 0):
            j = next((j for j in range(k+1, n) if A[j][k] != (0, 0)), None)
            if j is None:
                return 0, 0
            A[k], A[j] = A[j], A[k]
            sign = -sign
        for i in range(k+1, n):
            for j in range(k+1, n):
                A[i][j] = exact_div(sub(mul(A[k][k], A[i][j]),
                                        mul(A[i][k], A[k][j])), prev)
        prev = A[k][k]
    return mul((sign, 0), A[-1][-1])


def certify(n, evaluate):
    """After shifting a Laurent polynomial by n, interpolate at 1,...,2n+1."""
    values = [evaluate(t) for t in range(1, 2*n+2)]
    coeff = [(0, 0)] * (2*n+1)
    basis = [1]
    for j in range(2*n+1):
        d = exact_div(values[0], (factorial(j), 0))
        for i, e in enumerate(basis):
            coeff[i] = sub(coeff[i], mul((-e, 0), d))
        values = [sub(b, a) for a, b in zip(values, values[1:])]
        basis = [a-(j+1)*b for a, b in zip([0]+basis, basis+[0])]
    c, d = coeff[n]
    if c and d:
        raise ArithmeticError("unexpected constant phase")
    constant = abs(c) + abs(d)
    tail = sum(abs(a)+abs(b) for a, b in coeff)-constant
    print("absolute constant", constant, "tail bound", tail)
    if constant <= tail:
        raise ArithmeticError("dominance failed")


def torus(t):
    # Evaluate at x=0. Other x just rotate the paired rows. Drop the
    # nonzero i^(p+q) factor in each column. Replace each paired real and
    # imaginary part by the two complex rows B and conjugate B.
    cols = [(d-j, j) for d in range(1, 8) for j in range(d+1)]
    A = [[(x**p*y**q, 0) for p, q in cols] for X, Y in base
         for x, y in [(X, Y), (-X, -Y)]]
    # The base phase factors t^Y and t^-Y cancel. Shift each of the
    # remaining five rows by three, giving total shift 15 and degree ≤30.
    for X, C in block:
        plus, minus = [], []
        for p, q in cols:
            a = b = c = d = 0
            for y, (u, v) in enumerate(C, -3):
                r = X**p * y**q * t**(3+y)
                s = (-X)**p * (-y)**q * t**(3-y)
                a += r*u
                b += r*v
                c += s*u
                d -= s*v
            plus.append((a, b))
            minus.append((c, d))
        if X:
            A.extend([plus, minus])
        else:
            # 2i times the imaginary part of B_0.
            A.append([sub(a, b) for a, b in zip(plus, minus)])
    if len(A) != 35 or len(cols) != 35:
        raise ValueError("unexpected dimensions")
    return det(A)


def curve(C, t):
    n = len(C[0])
    def entry(row, s):
        a = b = 0
        for j, (u, v) in enumerate(row, 1):
            r, w = (-j*j)**s * t**(n+j), (-j*j)**s * t**(n-j)
            a += u*(r+w)
            b += v*(r-w)
        return a, b
    return det([[entry(row, s) for s in range(len(C))] for row in C])


def low_order(k, case, t):
    """Use both exponential rows instead of each cosine/sine pair."""
    base_pairs, X, amps = case
    cols = [(d-j, j) for d in range(1, k+1) for j in range(d+1)]
    A = [[(x**p*y**q, 0) for p, q in cols] for u, v in base_pairs
         for x, y in [(u, v), (-u, -v)]]
    for x, row in zip(X, amps, strict=True):
        h = len(row)//2
        plus, minus = [], []
        for p, q in cols:
            a = b = c = d = 0
            for y, (u, v) in enumerate(row, -h):
                r = x**p * y**q * t**(h+y)
                s = (-x)**p * (-y)**q * t**(h-y)
                a += r*u
                b += r*v
                c += s*u
                d -= s*v
            plus.append((a, b))
            minus.append((c, d))
        if x:
            A.extend([plus, minus])
        else:
            # Twice the real part for the low-order singleton.
            A.append([(a+c, b+d) for (a, b), (c, d) in zip(plus, minus)])
    if len(A) != len(cols):
        raise ValueError("unexpected low-order dimensions")
    return det(A)


if __name__ == "__main__":
    print("Order 7, full 35 by 35 matrix")
    certify(15, torus)
    for r, C in curves.items():
        print("Curve dimension", r)
        if len(C) != r or not all(len(row) == len(C[0]) for row in C):
            raise ValueError("unexpected curve dimensions")
        certify(r*len(C[0]), lambda t: curve(C, t))
    from low import cases
    for k, case in cases.items():
        print("Order", k, "full determinant")
        shift = sum((2 if x else 1)*(len(row)//2)
                    for x, row in zip(case[1], case[2], strict=True))
        certify(shift, lambda t: low_order(k, case, t))
