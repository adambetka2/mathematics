"""Exact-model checks for gtg-circuits.md and gtg-recoupling.md. Requires mpmath, no Wilson data."""

import mpmath as mp


def close(actual, expected):
    assert mp.almosteq(actual, expected, rel_eps=mp.mpf("1e-50"),
                       abs_eps=mp.mpf("1e-50")), (actual, expected)


def chebyshev_coefficients(k, weight):
    # T_i(2 weight x - 1) in ascending powers of x
    previous, current = [mp.mpf(1)], [mp.mpf(-1), 2 * weight]
    for _ in range(1, k):
        next_poly = [mp.mpf(0)] * (len(current) + 1)
        for i, c in enumerate(current):
            next_poly[i] -= 2 * c
            next_poly[i + 1] += 4 * weight * c
        for i, c in enumerate(previous):
            next_poly[i] -= c
        previous, current = current, next_poly
    return current if k else previous


def check_walk(k):
    t = 1 / mp.sqrt(k)
    a, h = mp.mpf("0.75"), t / k
    energies, weights = [mp.mpf(x) for x in ("0.1", "0.68", "1.1", "2.5")], [2, 1, 2, 5]

    def moment(s):
        return mp.fsum(w * mp.exp(-s * e) for w, e in zip(weights, energies))

    weight = mp.exp(a * h)
    coeff = chebyshev_coefficients(k, weight)
    close(mp.fsum(map(abs, coeff)), mp.chebyt(k, 2 * weight + 1))
    signed = mp.fsum(c * moment(t + i * h) for i, c in enumerate(coeff)) / moment(t)
    check = mp.fsum(
        w * mp.exp(-t * e) * mp.chebyt(k, 2 * mp.exp((a - e) * h) - 1)
        for w, e in zip(weights, energies)
    ) / moment(t)
    close(signed, check)
    growth = 2 * k * mp.acosh(mp.exp(a * h / 2))
    delay = k * h / mp.sqrt(1 - mp.exp(-a * h))
    assert mp.exp(growth) * moment(t + growth / a) / (2 * moment(t)) - mp.mpf("1.5") <= signed
    assert signed <= 1 + mp.exp(growth) * moment(t + delay) / moment(t)
    for e in energies:
        p = mp.exp(-e * h)
        v = mp.matrix([mp.sqrt(p), mp.sqrt(1 - p)])
        u = (2 * v * v.T - mp.eye(2)) * mp.diag([1, -1])
        close((u**k)[0, 0], mp.chebyt(k, 2 * p - 1))
        r = mp.mpf("0.15")
        denominator = (1 - r) ** 2 + 4 * r * (1 - p)
        loop = 4 * r * (weight - 1) * p / denominator
        assert loop < 1
        x = 2 * weight * p - 1
        close((1 - r * x) / (1 - 2 * r * x + r * r),
              (1 + (1 - r * r) / denominator / (1 - loop)) / 2)


def comparison(k, h, s, m):
    # Continuous e^{-sE} dE on [m,infinity), orthogonal-polynomial evaluation
    z = mp.exp(m * h)
    alpha = s / h
    kernel = mp.mpf(0)
    for j in range(k + 1):
        term = value = mp.mpf(1)
        for i in range(j):
            term *= (j - i) * (j + alpha + i) * (z - 1) / (i + 1) ** 2
            value += term
        kernel += (2 * j * h + s) * value**2
    return mp.exp(-s * m) / kernel


def check_minimum(k, h, s, m):
    def moment(i, j):
        b = s + (i + j) * h
        return mp.exp(-m * b) / b

    gram = mp.matrix([[moment(i, j) for j in range(k + 1)] for i in range(k + 1)])
    ones = mp.ones(k + 1, 1)
    direct = 1 / mp.fsum(mp.lu_solve(gram, ones))
    close(direct, comparison(k, h, s, m))


def show_sensitivity():
    # A two-atom control, no claim of a relativistic density.
    print("degree   log10 coefficient norm    no low atom      +1e-12 at E=0.1")
    a, eps = mp.mpf("0.75"), mp.mpf("1e-12")
    for k in (16, 256, 4096, 65536, 1048576):
        t = 1 / mp.sqrt(k)
        h = t / k
        lognorm = mp.log10(mp.cosh(k * mp.acosh(2 * mp.exp(a * h) + 1)))
        high = mp.cos(k * mp.acos(2 * mp.exp((a - 1) * h) - 1))
        low = mp.cosh(k * mp.acosh(2 * mp.exp((a - mp.mpf("0.1")) * h) - 1))
        ratio = eps * mp.exp(mp.mpf("0.9") * t)
        mixed = (high + ratio * low) / (1 + ratio)
        print(f"{k:7} {float(lognorm):23.3f} {float(high):17.6f} {float(mixed):21.5g}")


def trace(matrix):
    return mp.fsum(matrix[i, i] for i in range(matrix.rows))


def check_parity():
    # Parseval in a noncommuting three-bit model with two states per block.
    size = 8
    dim = 2 * size
    matrix = mp.matrix([[mp.cos((i + 1) * (j + 3)) for j in range(dim)] for i in range(dim)])
    state = matrix.T * matrix
    state /= trace(state)
    scalar = operator = projected_scalar = projected_operator = mp.mpf(0)
    for z in range(size):
        action = mp.diag([(-1) ** ((z & (i // 2)).bit_count()) for i in range(dim)])
        signed = state * action
        scalar += trace(signed) ** 2
        operator += trace(signed * signed)
        block = state[2 * z:2 * z + 2, 2 * z:2 * z + 2]
        projected_scalar += trace(block) ** 2
        projected_operator += trace(block**2)
    close(size * projected_scalar, scalar)
    close(size * projected_operator, operator)
    # The dual three-dimensional grid has degree 6 and 5 onward steps.
    x = mp.mpf("0.013")
    counted = mp.fsum(6 * 5**(length - 1) * x**length for length in range(4, 100))
    close(counted, 6 * 5**3 * x**4 / (1 - 5 * x))
    exponent = 8 * mp.mpf(41) / 40 * 11 / (3 * mp.pi**2)
    assert 8 * 11 / (3 * mp.pi**2) < 3 < exponent
    print(f"Parity checks passed. SU(2) suppression exponent {float(exponent):.9f} exceeds 3.")


def main():
    mp.mp.dps = 180
    for degree in (1, 2, 7, 24, 64):
        check_walk(degree)
    for degree in (1, 3, 10, 20):
        for step in (mp.mpf(1) / degree, mp.mpf(1) / degree**2):
            for threshold in (0, mp.mpf("0.5")):
                check_minimum(degree, step, mp.mpf(2), threshold)
    print("Walk, coefficient, feedback, comparison bounds and residual checks passed.")
    check_parity()
    show_sensitivity()


if __name__ == "__main__":
    main()
