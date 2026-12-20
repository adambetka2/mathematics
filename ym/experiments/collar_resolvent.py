"""Exact Fourier sums for the plane resolvent test on Gaussian tori.

Each nonzero spatial Fourier mode is an independent massive 1D chain.
D is the mesh denominator, R the physical period. For the zero-mass
case the constant mode is omitted. No Yang-Mills sampling is involved.
"""

from math import acos, asinh, atan, cosh, exp, expm1, fsum, pi, sin, sqrt


def green(z, length):
    """Site variance on a periodic chain, computed without Fourier sums."""
    u = 2 * asinh(sqrt(z) / 2)
    return (1 + exp(-length * u)) / (-expm1(-length * u)) / sqrt(z * (z + 4))


def plane(D, R, mass, mode=1):
    length = R * D
    a = (mass / D) ** 2 + 4 * sin(pi * mode / length) ** 2
    m = 1 / D**2
    eig = [a + 4 * sin(pi * j / length) ** 2 for j in range(length)]
    score = fsum(1 / (x + m) for x in eig) / fsum(1 / x for x in eig)
    # Independent Green function formula for a periodic chain.
    assert abs(score - green(a + m, length) / green(a, length)) < 2e-12
    # Conditional mean of the origin given the two time slices at +/- D.
    u = 2 * asinh(sqrt(a) / 2)
    corr = (exp(-D * u) + exp(-(length - D) * u)) / (1 + exp(-length * u))
    loss = 1 - corr / cosh(D * u)
    # The cutoff loss for the chain has coefficient one.
    assert loss + 1e-12 >= score / 2
    return score, loss


def wall_test(D, R, b):
    """Gaussian sign prediction on parallel walls at every offset."""
    length = R * D
    assert length % b == 0
    a = 4 * sin(pi / length) ** 2

    excess = fsum(
        green(a + 4 * sin(pi * j / b) ** 2, length) for j in range(1, b)
    ) / green(a, length)
    _, loss = plane(D, R, 0)
    return acos(sqrt(1 - loss)) / pi, atan(sqrt(excess)) / pi


if __name__ == "__main__":
    print("D R physical_mass score actual_loss")
    for D in (8, 32, 128):
        for R in (8, 32, 128, 512):
            for mass in (0, 1):
                s, loss = plane(D, R, mass)
                print(D, R, mass, f"{s:.9f}", f"{loss:.9f}")
    print("D R wall_spacing outer_sign_error wall_sign_error")
    for R in (8, 32, 128, 512):
        outer, wall = wall_test(128, R, 32)
        print(128, R, 32, f"{outer:.9f}", f"{wall:.9f}")
    print("R window_steps upper_bound_any_sign_change")
    # Use the first spatial mode at the advancing right pin of each pair.
    # A union bound over consecutive sign changes controls the whole window.
    for R in (512, 2048, 8192, 32768, 131072):
        D = 128
        u = 2 * asinh(sin(pi / (R * D)))
        corr = (exp(-D * u) + exp(-(R - 1) * D * u)) / (1 + exp(-R * D * u))
        upper = min(1.0, 8 * acos(corr) / pi)
        print(R, 8, f"{upper:.9f}")
