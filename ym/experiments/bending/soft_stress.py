from math import comb
from mpmath import mp


def shell_jet(x, limit):
    x = mp.mpf(x)
    a = mp.exp(-mp.sqrt(x)) / mp.sqrt(x)
    jet = [a, a * (1 + mp.sqrt(x)) / (2 * x)]
    for j in range(1, limit):
        jet.append(((j + mp.mpf("0.5")) * jet[j] + jet[j - 1] / 4) / x)
    return jet


def finite_bound(samples):
    n = len(samples) - 1
    h = mp.mpf(1) / n

    def diff(order, start):
        return mp.fsum((-1)**i * comb(order, i) * samples[start+i]
                       for i in range(order+1))

    d = diff(n, 0)
    assert d > 0
    return (n*h*diff(n-1, 1) + h*h*diff(n-2, 0)/4) / d - 1


def checks(digits):
    with mp.workdps(digits):
        orders = (2, 4, 8, 16, 32, 64, 96, 128, 192, 256)
        eps = mp.mpf("1e-18")
        limit = max(orders) + 1
        atom = shell_jet(2, limit)
        continuum = [mp.exp(-1)] + [a/2 for a in shell_jet(1, limit-1)]
        mixture = [a+eps*b for a, b in zip(atom, continuum)]
        jets = (atom, continuum, mixture)
        rows = []
        prev = [mp.inf] * 6
        for n in orders:
            readings = [[], [], []]
            for i in range(n+1):
                x = 1 + mp.mpf(i) / n
                a = mp.exp(-mp.sqrt(x+1)) / mp.sqrt(x+1)
                b = mp.exp(-mp.sqrt(x))
                for dst, value in zip(readings, (a, b, a+eps*b)):
                    dst.append(value)
            vals = []
            for m, samples in zip(jets, readings):
                upper = ((n+mp.mpf(".5"))*m[n]+m[n-1]/4) / m[n+1] - 1
                vals.extend([upper, finite_bound(samples)])
            assert abs(vals[0]-1) < mp.mpf("1e-40")
            assert 0 < vals[1]-1 and all(v > 0 for v in vals)
            assert all(y <= x+mp.mpf("1e-38") for x, y in zip(prev, vals))
            prev = vals
            rows.append((n, vals))
        return rows


if __name__ == "__main__":
    rows = checks(440)
    high = checks(520)
    assert max(abs(a-b) for (_, ar), (_, br) in zip(rows, high)
               for a, b in zip(ar, br)) < mp.mpf("1e-35")
    print("Analytic model measures only. Squared mass bounds. tau=z=window=1.")
    print(" n    U(atom)   R(atom)    U(flat)    R(flat)    U(mixture)   R(mixture)")
    for n, values in high:
        print(f"{n:3d}", " ".join(f"{float(x):11.8f}" for x in values))
    print("Monotone on the tested orders. 440 and 520 digit runs agree to 35 places.")
