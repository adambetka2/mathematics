"""Deterministic checks for stress-link-rotations.md.

A stationary SU(2) product chain tests the constants. A finite interacting
positive transfer checks the ordered finite-torus identities independently.
Neither model is the four-dimensional gauge ensemble.
"""
from itertools import combinations, product
from math import e, exp, log, sqrt

import numpy as np
from scipy.special import ive


def qdesign():
    """Equal weights integrate quaternions through degree four on S^3."""
    q = []
    for i, j in combinations(range(4), 2):
        for u, v in product((-1, 1), repeat=2):
            x = np.zeros(4)
            x[i], x[j] = u, v
            q.append(x / sqrt(2))
    return np.array(q)


def left_i(q, c):
    """Multiply by c + sqrt(1-c^2) i."""
    a, b, d, f = q.T
    return c * q + sqrt(1 - c*c) * np.array([-b, a, -f, d]).T


def mixed(p, q):
    v = np.cross(p[:, None, 1:], q[None, :, 1:])
    return (2 * np.sum(v*v, axis=2) + p[:, 0, None]**2
            + q[None, :, 0]**2 - 1.25)


def rotors():
    q = qdesign()
    signal = mixed(q, q)
    n2 = np.mean(signal**2)
    assert abs(n2 - 7/48) < 1e-14
    assert np.max(abs(signal.mean(axis=0))) < 1e-14
    assert np.max(abs(signal.mean(axis=1))) < 1e-14
    print("SU(2) rotors, unfiltered. Haar norm squared =", n2)
    print("    b       lambda    -b log(lambda)        R2     certified/drop")
    for b in (1, 4, 8, 16, 32, 64, 128, 512, 2048, 8192, 32768):
        c = 1 - 0.5/(b+1)
        inc = np.mean((mixed(q, left_i(q, c))-signal)**2)
        assert abs(inc - 8/3*(1-c*c)*n2) < 2e-15
        a = 1 - 4*ive(2, b)/(b*ive(1, b))
        lam = a*a
        # Z(b) = 2 I_1(b)/b. Use scaled Bessel functions at large b.
        b2 = b * sqrt(5-4*c)
        r2 = exp(b2-b) * (b/b2) * ive(1, b2)/ive(1, b)
        ratio = (inc/n2)*lam**2/((1+r2)*(1-lam**2))
        assert 1 <= r2 <= e and 0 < ratio < 1
        if b >= 32:
            assert ratio >= 1/(17*(1+e))
        print(f"{b:5} {lam:12.8f} {-b*log(lam):16.8f} {r2:9.6f} {ratio:17.9f}")
    print("Limiting fraction", 1/(6*(1+e)))


def finite_test(d, time, s, lag, beta, order, mark):
    """Three cyclic coordinates, ordered updates to two of them.

    The two active coordinates have a common inactive neighbor on the
    pin. No factor sees both active coordinates there. Sum over the
    triple (past, pin, future) after integrating out the rest.
    """
    assert sorted(order) == [1, 2]
    assert 2 <= s and 1 <= lag <= time-2*(s-1)-1
    x = np.indices((d,)*3).reshape(3, -1).T
    angle = 2*np.pi/d
    v = beta * (0.50*np.cos(angle*(x[:, 0]-x[:, 1]))
                - 0.37*np.sin(angle*(x[:, 2]-x[:, 0])))
    k = np.exp(beta*np.cos(angle*(x[:, None, :]-x[None, :, :])).sum(axis=2)
               + (v[:, None]+v[None, :])/2)
    ev = np.linalg.eigvalsh(k)
    assert ev[0] > -1e-12
    k /= ev[-1]
    power = [np.eye(len(x))]
    for _ in range(2*time):
        power.append(power[-1] @ k)
    z = np.trace(power[-1])
    other = power[2*time-2]
    law = k[:, :, None]*k[None, :, :]*other.T[:, None, :]/z
    marginal = law.sum(axis=(0, 2))
    assert abs(law.sum()-1) < 1e-13

    def insert(j):
        return ((power[j-1]*mark) @ power[2*time-1-j]).T

    m = ((insert(s)-insert(s+lag))/other.T)[:, None, :]

    def read(j):
        a = (power[j]*mark) @ power[time-j]
        return np.linalg.norm(a)**2/z

    def expect(a):
        return np.sum(a*law)

    def norm(a):
        return expect(abs(a)**2)

    prefix = [0]
    cost = 0.
    even, odd = [], []
    errors = []
    for i in order:
        move = np.zeros(3, dtype=int)
        # Invertible translations depending on the inactive coordinate.
        move[i] = 1
        shift = move[None, :]*np.where(x[:, :1] % 2, -1, 1)
        forward = np.ravel_multi_index(((x+shift) % d).T, (d,)*3)
        back = np.argsort(forward)

        def ratios(index):
            rp = (k[index, :]/k)[None, :, :]
            rm = (k[:, index]/k)[:, :, None]
            return rp-rm, rp+rm, rp*rm

        diff, total, both = ratios(forward)
        inverse, reverse, _ = ratios(back)
        prefix.append(i)
        keys = np.ravel_multi_index(x[:, prefix].T, (d,)*len(prefix))
        groups = np.eye(d**len(prefix))[keys]

        def condition(a):
            p = (a*law).sum(axis=(0, 2))
            return groups @ ((p @ groups)/(marginal @ groups))

        b = condition(diff*m)
        den = condition(total**2*(1+1/both))
        assert np.min(den) >= 4
        coeff = b/den
        cost += marginal @ (abs(b)**2/den)
        even.append(coeff[None, :, None]*total-coeff[back][None, :, None]*reverse)
        odd.append(coeff[None, :, None]*diff-coeff[back][None, :, None]*inverse)
        errors.append(abs(expect(even[-1].conj()*m)))
        # Check the zero mean against all coordinates except this one.
        outside = np.delete(x, i, axis=1)
        bins = np.eye(d*d)[np.ravel_multi_index(outside.T, (d, d))]
        errors.append(np.max(abs(np.einsum("uxv,xg->ugv", law*even[-1], bins))))
        # Single-pin prediction formula for an arbitrary rotation.
        amp = (power[s]*mark) @ power[time-s]
        amp -= (power[s+lag]*mark) @ power[time-s-lag]
        skew = amp @ power[time].T - power[time] @ amp.T
        errors.append(np.max(abs((law*diff*m).sum(axis=(0, 2)) -
                                 skew[forward, np.arange(len(x))]/z)))

    w, zsum = sum(odd), sum(even)
    errors += [abs(expect(even[0].conj()*even[1])),
               np.max(abs(w+w.transpose(2, 1, 0))),
               abs(expect(w.conj()*m)-2*cost),
               abs(norm(zsum)-sum(map(norm, even)))]
    assert max(errors) < 3e-12, errors
    assert 0 < norm(w) <= norm(zsum)+1e-12 <= 2*cost+2e-12
    gain = 2*abs(expect(w.conj()*m))**2/norm(w)
    drop = read(s-1)-read(s)
    assert 0 < 4*cost <= gain+1e-12 <= drop+2e-12
    return max(errors), 4*cost/drop, gain/drop


def finite():
    rng = np.random.default_rng(4332)
    tests = []
    for d, beta in product((3, 4), (.5, 1.3, 2.2)):
        x = np.indices((d,)*3).reshape(3, -1).T
        for obs in (np.cos(2*np.pi*(x[:, 1]-x[:, 2])/d),
                    rng.normal(size=len(x))+1j*rng.normal(size=len(x))):
            for args in ((8, 2, 1), (9, 3, 4), (13, 4, 3)):
                for order in ((1, 2), (2, 1)):
                    tests.append(finite_test(d, *args, beta, order, obs))
    err, cert, trial = np.array(tests).T
    print(f"\n{len(tests)} finite cyclic model checks")
    print(f"Maximum identity residual {max(err):.3g}")
    print(f"Lower bound / drop from {min(cert):.6g} to {max(cert):.6g}")
    print(f"Trial value / drop from {min(trial):.6g} to {max(trial):.6g}")


if __name__ == "__main__":
    rotors()
    finite()
