"""Check the signed two-slice formula from entropy.md on one SU(2) face.

Use the Haar character quadrature of quantum/experiments/zero_response.py.
Differentiate the scalar kernel at its output to evaluate the joint score.
No product of estimated wavefunction derivatives is used for that term.
"""

import numpy as np


def check(t, s, n, degree, double=False):
    theta = np.pi * np.arange(1, n + 1) / (n + 1)
    sine, x = np.sin(theta), np.cos(theta)
    haar = 2 * sine**2 / (n + 1)
    dim = np.arange(1, degree + 2, dtype=float)
    angles = theta[:, None] * dim
    chars = np.sin(angles) / sine[:, None]
    dchars = (dim * np.cos(angles) - x[:, None] * chars) / sine[:, None]
    harmonics = dchars[:, 1:] / np.sqrt(dim[1:]**2 - 1)
    w = haar * np.exp(t * (x - 1))
    # Four independent temporal increments before the spatial tilt.
    eig = ((w @ chars) / (w.sum() * dim))**4
    kernel = (chars * eig) @ chars.T
    deriv = (dchars * eig) @ chars.T
    color = (harmonics * eig[1:]) @ harmonics.T
    # The second potential favors both center elements. It tests a
    # neutral slow mode without changing the temporal kernel.
    potential = s * (1 - x**2 if double else 1 - x)
    force = s * sine * (2 * x if double else 1)
    root = np.exp(-potential / 2)
    d = np.sqrt(haar) * root
    vals, vecs = np.linalg.eigh(d[:, None] * kernel * d)
    psi = abs(vecs[:, -1]) / np.sqrt(haar)
    a = root * psi
    z = kernel @ (haar * a)
    assert np.min(z) > 0 and np.min(psi) > 0
    prob = haar * psi**2
    transition = (haar * a)[None, :] / z[:, None]
    charged = color * transition
    dz = (deriv @ (haar * a)) / z
    u = dz - force
    # In the bare temporal kernel D_x B = -D_y B for simultaneous left
    # rotation of the chosen link. Radial integration gives -deriv.T.
    score = (u[:, None] * color - deriv.T) * u[None, :] * transition
    # Conditional score would subtract D log(psi^2) at the initial slice.
    wrong = score - (u + dz)[:, None] * charged * u[None, :]
    # The f(Y)^2 term must cancel even before selecting an eigenfunction.
    assert np.max(np.abs(prob @ score)) < 1e-10
    # First nonconstant eigenfunction, continued off nodes by its equation.
    lam = vals[-2] / vals[-1]
    f = vecs[:, -2] / np.sqrt(haar) / psi
    g = (kernel * transition) @ f
    dg = (deriv * transition) @ f - g * dz
    df = dg / lam
    assert np.sqrt(prob @ (g - lam * f)**2) < 1e-10
    energy = prob @ dg**2
    transported = prob @ (dg * (charged @ df))
    residual_sq = (f[None, :] - g[:, None])**2
    response = 0.5 * (prob @ (score * residual_sq).sum(axis=1))
    omitted = 0.5 * (prob @ (wrong * residual_sq).sum(axis=1))
    err = abs(energy - transported - response) / energy
    assert err < 1e-8
    return (lam, transported / energy, response / energy,
            abs(energy - transported - omitted) / energy, err)


if __name__ == "__main__":
    print("  t     s    lambda    transport   response  wrong_error   rel_error")
    for double, t, s in [(False, 2, 0), (False, 3, .5), (False, 6, 2),
                         (False, 10, 4), (False, 12, 12), (True, 6, 2),
                         (True, 10, 4), (True, 12, 12)]:
        less = check(t, s, 80, 32, double)
        row = check(t, s, 128, 52, double)
        assert np.allclose(less, row, rtol=1e-7, atol=1e-9)
        if s > 0:
            assert (row[2] > 0) == double
            assert row[3] > 0.1
        print(f"{t:3g} {s:5g} {row[0]:9.6f} {row[1]:12.6f} {row[2]:10.6f} "
              f"{row[3]:12.3e} {row[4]:11.3e}", "two wells" if double else "one well")
