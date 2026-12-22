from itertools import combinations, product
from math import ceil, exp, log, pi, sqrt, tanh

import numpy as np


def packing():
    def selected(x, axis):
        a, b, c = (i % 2 for i in x)
        return (b == c == 0, a == 0 and c == 1, a == b == 1)[axis]

    count = 0
    for n in (4, 6, 8, 10):
        number = 0
        for x in product(range(n), repeat=3):
            number += sum(selected(x, i) for i in range(3))
            for i, j in combinations(range(3), 2):
                y = tuple((v + (a == i)) % n for a, v in enumerate(x))
                z = tuple((v + (a == j)) % n for a, v in enumerate(x))
                assert sum((selected(x, i), selected(z, i),
                            selected(x, j), selected(y, j))) == 1
                count += 1
        assert 4 * number == 3 * n**3
    print(f"One chosen edge in each of {count} faces.")


def geometric_swap():
    rng = np.random.default_rng(20261216)
    for _ in range(3000):
        raw = rng.normal(size=(2, 4, 4))
        pair = raw / np.linalg.norm(raw, axis=2, keepdims=True)
        p = (pair[0] + pair[1]) / 2
        q = (pair[0] - pair[1]) / 2
        perpendicular = np.stack((p[1], q[1], p[2]))
        w1 = np.linalg.svd(perpendicular, full_matrices=True)[2][-1]
        w2 = w1 - q[2] * (q[2] @ w1) / (q[2] @ q[2])
        w2 /= np.linalg.norm(w2)
        r = np.linalg.norm(q, axis=1)
        assert r[1] * r[2] * (w1 @ w2) >= abs(q[1] @ q[2]) - 1e-12
        plus = sum(q[i] @ q[i+1] for i in range(3))
        minus = 0.0
        for sign in (-1, 1):
            x = q[1] / 2 + sign * sqrt(3)/2 * r[1] * w1
            y = -q[2] / 2 + sign * sqrt(3)/2 * r[2] * w2
            assert abs(p[1] @ x) + abs(p[2] @ y) < 1e-12
            assert abs(x @ x - r[1]**2) + abs(y @ y - r[2]**2) < 1e-12
            minus += (q[0] @ x + x @ y - y @ q[3]) / 2
        assert minus >= plus / 2 - 1e-12
    print("Three-step geometric swap passed 3000 pairs.")


def speed(kernel, derivative):
    direction = kernel / np.linalg.norm(kernel)
    orthogonal = derivative - np.sum(derivative * direction) * direction
    return np.linalg.norm(orthogonal) / np.linalg.norm(kernel)


def collar():
    for beta in (0.5, 2, 4, 8, 12):
        a = 1 / (4 * beta)
        ratio = (exp(3*beta) / (4*beta**2)) / (a*a*exp(-8*beta*a))
        assert abs(log(ratio) - (3*beta+2+log(4))) < 1e-12
    for scale in (20, 32, 48):
        t = 2 * (2**(scale-1) + 1)
        beta = 11 * log(t) / (3*pi*pi)
        m = 81*t**3
        ell = 2*ceil(beta*log(t))
        d = 8*ell/3
        upper = 0.5 + exp(1 + 1.5*beta)
        h = 3*ceil(upper*log(1 + beta*m*(4*d+1)*t**2))
        log_error_bound = log(beta*m*(4*d+1)) - (h//3)/upper
        fits = 5*ell + 2*h <= t//2 - 1
        assert log_error_bound <= -2*log(t) + 1e-12
        print(f"t=2^{scale}+2, beta={beta:.3f}, h/t={h/t:.5g}, "
              f"collars fit: {fits}.")
    assert fits


def conditional_test():
    beta = 0.8
    spins = np.vstack((np.eye(4), -np.eye(4)))
    dot = spins @ spins.T
    h = 9
    weights = np.array([1, -3, 2, 2, -3, 1], dtype=float) / 3
    d = np.pad(weights, h)
    half = len(d) // 2
    rng = np.random.default_rng(212121)
    arms = rng.normal(size=(4, half, 4))
    arms *= 2.0 / np.linalg.norm(arms, axis=2, keepdims=True)
    arms = arms @ spins.T
    exterior = np.exp(beta * dot[:len(arms)])
    walk = np.exp(beta * dot) / len(spins)

    def messages(r, pinned):
        a = exterior.copy() if pinned else np.ones_like(exterior)
        da = np.zeros_like(a)
        for j in range(half):
            if j:
                a, da = a @ walk, da @ walk
            field = arms[:, j, :]
            factor = np.exp((beta - r*d[j])*field)
            a, da = a * factor, (da - a*d[j]*field)*factor
        return a, da

    def kernel(r, pinned, alpha):
        a, da = messages(r, pinned)
        step = np.exp((beta-alpha*r) * dot)
        value = a @ step @ a.T
        derivative = da @ step @ a.T + a @ step @ da.T - alpha*a @ (dot*step) @ a.T
        return value, derivative

    for alpha in (0, 1):
        bound = 4*(4*abs(d).sum() + alpha) * tanh(beta)**h
        max_score_error = max_speed = 0.0
        initial = kernel(0, False, alpha)[0]
        for r in np.linspace(0, beta, 41):
            full, dfull = kernel(r, True, alpha)
            free, dfree = kernel(r, False, alpha)
            discrepancy = dfull / full - dfree / free
            max_score_error = max(max_score_error, np.max(abs(discrepancy)))
            actual = speed(full, dfull)
            effective = speed(full, full * dfree / free)
            assert abs(actual-effective) <= bound + 1e-12
            corrected = full * initial / free
            max_speed = max(max_speed, speed(corrected, corrected * discrepancy))
        assert max_score_error <= bound and max_speed <= bound
        print(f"alpha={alpha}: max pointwise score error {max_score_error:.4g}, "
              f"max corrected speed {max_speed:.4g}, bound {bound:.4g}")

    normalized = initial / np.sqrt(np.outer(np.diag(initial), np.diag(initial)))
    assert np.linalg.eigvalsh(normalized).min() >= -1e-12
    assert np.all(normalized >= exp(-2*beta)-1e-12)
    assert np.all(normalized <= 1+1e-12)
    separated = corrected / normalized
    assert np.linalg.matrix_rank(separated, tol=1e-12*np.linalg.norm(separated)) == 1
    length = 0.0
    for u in (np.arange(1000) + 0.5) / 1000:
        value = separated * normalized**u
        length += speed(value, value * np.log(normalized)) / 1000
    z = np.mean(np.exp(beta*(dot[0]-1)))
    cap = sqrt(beta / (1+beta)) + sqrt(log(1/z)*log(1+beta)/2)
    assert 0 < length < cap
    print(f"One residual factor: numerical length {length:.5f}, bound {cap:.5f}.")
    assert 11/(2*pi**2) < 1


if __name__ == "__main__":
    packing()
    geometric_swap()
    collar()
    conditional_test()
