"""Small independent checks for gromov.quantum.gtg.evolution. Run with NumPy."""
from fractions import Fraction
from itertools import product
import numpy as np


def pde():
    # Evaluate a PDE time derivative at one profile, without time discretization.
    k = 2*np.pi
    x = k*np.arange(128)/128
    u = np.sin(x) + np.sin(2*x)/4
    w = k*(np.cos(x) + np.cos(2*x)/2)
    z = -k**2*(np.sin(x) + np.sin(2*x))
    nu, rho, cubic = .1, .2, .8
    E = np.mean(u*u)
    obs = np.mean(np.sqrt(2)*np.cos(x)*w)**2
    assert 0 < obs < np.mean(w*w)
    for beta in (0, 3, 30):
        ut = nu*z - beta*u*w + rho*u - cubic*u**3
        speed = 2*np.mean(u*ut)
        loss = 2*nu*np.mean(w*w) + 2*cubic*np.mean(u**4)
        np.testing.assert_allclose(speed + loss, 2*rho*E, atol=1e-12)
        assert speed <= 2*rho*E - 2*nu*obs
        print(f"transport {beta:2}  dE/dt {speed:.8f}  one-probe upper {2*rho*E-2*nu*obs:.8f}")


def chaos():
    def tent(z):
        return 1-abs(2*z-1)
    x, y = Fraction(1, 7), Fraction(2, 9)
    initial = (x-y)**2
    for n in range(25):
        assert (x-y)**2 <= initial / 4**n
        if n in (0, 8, 24):
            print(f"step {n:2}  squared error ratio {float((x-y)**2/initial):.6g}  upper {4.**-n:.6g}")
        x, y = tent(x), (tent(y)+3*tent(x))/4
    assert tent(Fraction(1, 8)) == tent(Fraction(7, 8))
    def angle(t):
        return (1-np.cos(np.pi*t))/2
    t = np.linspace(0, 1, 4097)
    np.testing.assert_allclose(angle(tent(t)), 4*angle(t)*(1-angle(t)), atol=1e-14)
    print("logistic factor identity checked on 4097 points")


def vacuum():
    rng = np.random.default_rng(42)
    k = rng.normal(size=(6, 3))
    k[0] = 0
    x = rng.normal(size=(10, 3))
    t = np.linspace(0, 2, len(x))
    omega = np.sqrt(.4**2 + (k*k).sum(axis=1))
    profiles = np.cos(x@k.T)
    reflected = sum(np.outer(p, p)*np.exp(-w*(t[:, None]+t[None, :]))/(2*w)
                    for w, p in zip(omega, profiles.T))
    assert np.linalg.eigvalsh(reflected).min() > -1e-12
    print("reflection matrix PSD within 1e-12")
    for length in (8, 32, 128):
        p = 2*np.pi/length
        print(f"period {length:3}  lowest nonzero mode time-one ratio"
              f"  m=0 {np.exp(-p):.6f}  m=.4 {np.exp(-np.hypot(.4,p)):.6f}")


def lattice():
    # Three periodic spatial axes, two field values, one Euclidean transfer.
    phi = np.array(list(product((0., 1.), repeat=8))).reshape(-1, 2, 2, 2)
    v = (.5*.4**2*phi**2 + .1*phi**4).sum(axis=(1, 2, 3))
    for axis in (1, 2, 3):
        v += .5*((phi-np.roll(phi, 1, axis=axis))**2).sum(axis=(1, 2, 3))
    field = phi.reshape(len(v), -1)
    temporal = ((field[:, None, :]-field[None, :, :])**2).sum(axis=2)
    K = np.exp(-.5*(v[:, None]+v[None, :]+temporal))
    np.testing.assert_allclose(K, K.T)
    d = np.exp(-v/2)
    B = np.exp(-temporal/2)
    np.testing.assert_allclose(K, d[:, None]*B*d[None, :])
    q = 1-B.min()
    raw = 1-K.min()
    assert q < raw
    h = 1+field.mean(axis=1)
    weighted = field[:, 0]*h
    print(f"quartic transfer  states {len(v)}  raw q {raw:.12f}  factored q {q:.12f}")
    for n in range(9):
        oscillation = np.ptp(weighted/h)
        assert oscillation <= q**n + 1e-12
        if n in (0, 1, 4, 8):
            print(f"layer {n}  oscillation {oscillation:.8f}  raw {raw**n:.8f}  factored {q**n:.8f}")
        h, weighted = K@h, K@weighted


if __name__ == "__main__":
    pde()
    chaos()
    vacuum()
    lattice()
