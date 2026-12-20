"""Controls for the two bit experiments. Neither control is a Wilson theory."""
from fractions import Fraction
from math import comb, exp, fsum, pi, sin, sqrt


def seam(period):
    """Integer path counts for a lazy walk on a ring with period + 2 sites."""
    width = period + 2
    row = [1] + [0] * (width - 1)
    for _ in range(period // 2):
        row = [row[i-1] + 2 * x + row[(i+1) % width] for i, x in enumerate(row)]
    z = sum(x*x for x in row)
    twist = sum(x*row[i-1] for i, x in enumerate(row))
    assert z == comb(2 * period, period)
    assert twist == comb(2 * period, period-1)
    defect = 2 * (1 - Fraction(twist, z))
    assert defect == Fraction(2, period+1)
    return defect


def check_generator(width):
    """Check the closed equation for a single spin in every finite configuration."""
    for x in range(1 << width):
        bits = [2*((x >> j) & 1)-1 for j in range(width)]
        drift = [0] * width
        for j in range(width):
            trial = bits.copy()
            trial[j-1], trial[j] = bits[j], bits[j-1]
            for i in range(width):
                drift[i] += trial[i] - bits[i]
        assert drift == [bits[i-1] + bits[(i+1) % width] - 2*bits[i] for i in range(width)]


def correlation(n, width):
    """Fair signs sampled independently with conditional mean (s0-s1)/2."""
    modes = (sin(pi*j/width)**2 for j in range(width))
    return fsum(x * exp(-4*n*x) for x in modes) / width


if __name__ == "__main__":
    check_generator(8)
    print("lazy walk                     exchange process")
    print("R=n   seam cost    (R+1)cost  n^1.5 rho(n)   rho(n+1)/rho(n)")
    for n in (4, 16, 64, 256, 1024, 4096):
        cost = seam(n)
        width = 128 * int(sqrt(n))
        rho = correlation(n, width)
        assert abs(rho / correlation(n, 2*width) - 1) < 1e-10
        print(f"{n:4}  {float(cost):.8f}  {float((n+1)*cost):.6f}    "
              f"{n**1.5*rho:.8f}     {correlation(n+1,width)/rho:.8f}")
    print("predicted limiting scaled correlation", 1/(16*sqrt(pi)))
