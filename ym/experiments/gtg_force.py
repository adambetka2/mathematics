"""Checks of the signed SU(2) force, its weak limit and the transfer multiplier."""
import numpy as np
from scipy.special import ive, roots_legendre
from gtg_star import covariance


def wave_moments(n, times):
    # k_i = pi * u_i^2 folds onto the octant and resolves the soft modes.
    x, w = roots_legendre(n)
    u = (1+x)/2
    k = np.pi*u*u
    wt = w*u
    lam = 4*np.sin(k/2)**2
    values = np.zeros(len(times))
    for j in range(len(x)):
        l = lam[j]+lam[:, None]+lam[None, :]
        omega = 2*np.arcsinh(np.sqrt(l)/2)
        weight = wt[j]*wt[:, None]*wt[None, :]*(2/3)*np.sqrt(l/(4+l))
        for i, t in enumerate(times):
            values[i] += np.sum(weight*np.exp(-t*omega))
    return dict(zip(times, values))


def force_moments():
    times = (0, 1, 2, 4, 8, 16, 32, 64, 128, 256)
    args = sorted({n+s for n in times for s in (-1, 0, 1)})
    a = wave_moments(104, args)
    t = covariance()[0].sum()
    assert abs(a[0]-.5) < 1e-11
    assert abs(a[1]-(2*t-1.5)) < 1e-11
    assert abs(a[-1]-a[1]-4) < 1e-11
    c = {n: 1.5*(a[n-1]**2+a[n+1]**2-2*a[n]**2) for n in times}
    assert abs(c[0]-(12+12*t*(.5+t))) < 1e-9
    print(f"row sum {t:.10f}   full norm squared {36+c[0]:.10f}")
    print(f"centered cost {c[0]:.10f}   first step ratio {c[1]/c[0]:.10f}")
    print("r    curl covariance     centered force      scaled / asymptotic")
    for n in times:
        ratio = n**10*c[n]/(108/np.pi**4)
        print(f"{n:3}   {a[n]: .8e}    {c[n]: .8e}   {ratio:.7g}")
    assert abs(ratio-1) < .002


def spin_multiplier():
    rng = np.random.default_rng(51176)
    for beta in [16, 64, 256, 1024, 4096]:
        n = (rng.uniform(.5, 4, (50000, 4))*np.sqrt(beta)).astype(int)
        m = n+rng.choice([-1, 1], n.shape)
        ec = ((m+1)**2-(n+1)**2).sum(axis=1)/2.
        a = np.log(ive(np.arange(1, m.max()+4), beta))
        d = (a[m]-a[n]).sum(axis=1)/2
        et = -2*beta*np.sinh(d)
        err = np.max(abs(ec-et))
        print(f"beta={beta:4}   max multiplier error {err:.5e}   "
              f"sqrt(beta) x error {np.sqrt(beta)*err:.5f}")


def transfer_check():
    rng = np.random.default_rng(881)
    def positive():
        x = rng.normal(size=(27, 27))
        return x.T@x/27 + np.eye(27)
    # Work in C eigenbasis and choose D as a function of W.
    c = np.exp(rng.uniform(-2, 0, 27))
    s = np.sqrt(c)
    W = positive()
    w, V = np.linalg.eigh(W)
    D = (V*np.exp(-w/2))@V.T
    K = (D*c)@D
    B = s[:, None]*(D@D)*s
    lam, a = np.linalg.eigh(K)
    f = (s[:, None]*D)@a/np.sqrt(lam)
    assert np.max(abs(B@f-f*lam)) < 1e-13
    G = W*(s[:, None]/s-s/s[:, None])
    factor = (lam[:, None]-lam)/np.sqrt(lam[:, None]*lam)
    assert np.max(abs(f.T@G@f-factor*(a.T@W@a))) < 1e-11
    h = G@f[:, -1]
    T = B/lam[-1]
    def corr(r):
        return (W@a[:, -1])@np.linalg.matrix_power(K/lam[-1], r)@(W@a[:, -1])
    err = max(abs(h@np.linalg.matrix_power(T, r)@h
                  - (corr(r-1)+corr(r+1)-2*corr(r))) for r in range(1, 24))
    assert err < 1e-12
    print(f"noncommuting transfer, 23 second differences, max error {err:.2e}")


if __name__ == "__main__":
    transfer_check()
    force_moments()
    spin_multiplier()
