"""Check the rotational and translational Ward fluxes of two free controls.

Use the Maxwell field-strength kernels and direct Wick contractions.  All
lengths here are in units of the shell radius.  No Wilson data are used.
"""
from __future__ import annotations

import numpy as np
from numpy.polynomial.legendre import leggauss

E1, E2, E3, TIME = np.eye(4)
GEN = np.outer(E1, E2) - np.outer(E2, E1)
V = E1 + 1j * E2


def wedge(a, b):
    return np.outer(a, b) - np.outer(b, a)


LEGS = (wedge(V, E3), wedge(V, TIME), wedge(E3, TIME))


def sphere(k=48, h=10):
    """Average over S^3. Scalar outputs are invariant under 1-2 rotations."""
    theta = np.pi * np.arange(1, k + 1) / (k + 1)
    u, wu = np.cos(theta), 2 * np.sin(theta) ** 2 / (k + 1)
    z, wz = leggauss(h)
    weights = np.outer(wu, wz / 2).ravel()
    u, z = [a.ravel() for a in np.meshgrid(u, z, indexing="ij")]
    r = np.sqrt(1 - u**2)
    return np.stack((r * np.sqrt(1 - z**2), 0 * r, r * z, u), axis=-1), weights


def propagator(x, form):
    r2 = np.sum(x**2, axis=-1)[..., None, None]
    reflection = np.eye(4) - 2 * x[..., :, None] * x[..., None, :] / r2
    return (reflection @ form @ reflection) / (np.pi * r2) ** 2


def tensor(x, y):
    """Cross term in -(F_al F_bl - delta_ab F_kl F_kl/4)."""
    prod = x @ y.swapaxes(-1, -2)
    trace = np.trace(prod, axis1=-2, axis2=-1)[..., None, None]
    return -prod - prod.swapaxes(-1, -2) + 0.5 * trace * np.eye(4)


def response(t, y, degree):
    # The legs are orthogonal on the time axis. Each term replaces
    # one source-to-spectator contraction by the path through the stress.
    # L has two copies of leg 1 or leg 2 with equal weight. G has all three.
    result = np.zeros((len(y), 4, 4), dtype=complex)
    for form in LEGS[:degree]:
        axis = np.sum(propagator(t * TIME, form) * form.conj()) / 2
        result += tensor(propagator(y, form), propagator(t * TIME - y, form.conj())) / axis
    return result


def check(t, degree):
    n, w = sphere()
    angular = n @ GEN.T
    flux = 2 * np.pi**2 * np.einsum("ni,nij->nj", n, response(t, n, degree))
    u = flux - n * (w @ np.sum(n * flux, axis=1))
    force = w @ u[:, 3].real
    torque = w @ np.sum(angular * u.imag, axis=1)
    rms = np.sqrt(w @ np.sum(abs(u) ** 2, axis=1))
    leading = 2 * (degree * n + 2j * angular)
    error = np.max(np.linalg.norm(flux - leading, axis=1))
    axis = response(t, np.array([TIME, -TIME]), degree)[:, 3, 3]
    target = degree / np.pi**2 * (t / (t - np.array([1, -1]))) ** 4
    np.testing.assert_allclose(axis, target, rtol=2e-12)
    np.testing.assert_allclose([force, torque], [4 * degree / t, 2], atol=2e-12)
    assert rms**2 >= force**2 + 8 - 1e-12
    if t >= 10000:
        np.testing.assert_allclose(rms, 2 * np.sqrt(2), rtol=1e-6)
        assert error < 50 / t
    print(f"{degree:6d} {t:7d} {force:12.7f} {torque:12.7f} {rms:12.7f} "
          f"{force/rms:12.7f} {error:12.7f}")


if __name__ == "__main__":
    print("degree     t/R      R force       torque        R rms       cosine   asymp err")
    for d in (2, 3):
        for separation in (3, 10, 100, 1000, 10000):
            check(separation, d)
