"""Independent numerical checks for quantum/notes/gtg-fields.md. Standard output is the record."""
import itertools
import math
import numpy as np

rng = np.random.default_rng(20261220)


def check(name, ok):
    print(f"  {'pass' if ok else 'FAIL'}  {name}")
    if not ok:
        raise SystemExit(f"failed: {name}")


def torus():
    print("Lipschitz field on the three-torus, spectral exponential Euler")
    n, dt, steps = 8, 2e-4, 2000
    k = np.fft.fftfreq(n, 1 / n)
    k2 = (2 * math.pi) ** 2 * sum(np.meshgrid(k**2, k**2, k**2, indexing="ij"))
    norm = lambda u: math.sqrt(np.mean(np.abs(u) ** 2))
    for m2, g in ((3.0, 1.0), (1.0, 2.5)):
        w = m2 + k2
        e, p = np.exp(-w * dt), -np.expm1(-w * dt) / w
        u, v = rng.normal(size=(2, n, n, n)) * 2 + 0.3
        a, d = norm(u), norm(u - v)
        worst, gap = 0.0, 0.0
        for s in range(1, steps + 1):
            u, v = (np.fft.ifftn(e * np.fft.fftn(x) + p * np.fft.fftn(g * np.sin(x))).real for x in (u, v))
            bound = math.exp((g - m2) * s * dt)
            worst, gap = max(worst, norm(u) / (bound * a)), max(gap, norm(u - v) / (bound * d))
        print(f"  mass^2={m2} gain={g} t={steps*dt} size/bound={worst:.6f} separation/bound={gap:.6f}")
        check("decay and separation bounds", worst <= 1 + 1e-9 and gap <= 1 + 1e-9)


EPS = np.zeros((3, 3, 3))
for i, j, l in itertools.permutations(range(3)):
    EPS[i, j, l] = round(np.linalg.det(np.eye(3)[[i, j, l]]))
bracket = lambda x, y: np.einsum("abc,a,b->c", EPS, x, y)


def energy_law():
    """Off shell: d_t e - div S = sum_i <F_0i, D_0 F_0i - sum_j D_j F_ji>."""
    print("Yang-Mills energy identity at random potentials (no equation imposed)")
    waves = rng.integers(-2, 3, size=(4, 4, 3, 4)).astype(float)
    amp, phase = rng.normal(size=(2, 4, 4, 3))
    A = lambda x: np.einsum("wma,wma->ma", amp, np.sin(np.einsum("wmad,d->wma", waves, x) + phase))
    h = 1e-3
    step = h * np.eye(4)
    D = lambda f, x, mu: (8 * (f(x + step[mu]) - f(x - step[mu])) - f(x + 2 * step[mu]) + f(x - 2 * step[mu])) / (12 * h)

    def F(x):
        a, d = A(x), np.array([D(A, x, mu) for mu in range(4)])
        return np.array([[d[i, j] - d[j, i] + bracket(a[i], a[j]) for j in range(4)] for i in range(4)])

    def density(x):
        f = F(x)
        return 0.5 * np.sum(f[0, 1:] ** 2) + 0.25 * np.sum(f[1:, 1:] ** 2)

    def flux(x):
        f = F(x)
        return np.array([0] + [np.sum(f[0, 1:] * f[j, 1:]) for j in range(1, 4)])

    err = bian = size = 0.0
    for _ in range(4):
        x = rng.normal(size=4)
        a, f = A(x), F(x)
        dF = np.array([D(F, x, mu) for mu in range(4)])
        cov = np.array([[[dF[k, i, j] + bracket(a[k], f[i, j]) for j in range(4)] for i in range(4)] for k in range(4)])
        lhs = D(density, x, 0) - sum(D(flux, x, j)[j] for j in range(1, 4))
        rhs = sum(f[0, i] @ (cov[0, 0, i] - sum(cov[j, j, i] for j in range(1, 4))) for i in range(1, 4))
        err, size = max(err, abs(lhs - rhs)), max(size, abs(rhs))
        bian = max(bian, max(np.abs(cov[k, i, j] + cov[i, j, k] + cov[j, k, i]).max() for k, i, j in itertools.product(range(4), repeat=3)))
    print(f"  largest source term={size:.3f} identity error={err:.2e} Bianchi error={bian:.2e}")
    check("energy identity and Bianchi", err < 1e-4 and bian < 1e-4 and size > 1)


def locked():
    print("Color-locked SU(2) solution a''=-2a^3")

    def run(a0, dt, limit):
        y, t = np.array([a0, 0.0]), 0.0
        f = lambda z: np.array([z[1], -2 * z[0] ** 3])
        e0, drift, crossings = 1.5 * a0**4, 0.0, []
        while len(crossings) < 2 and t < limit:
            k1 = f(y); k2 = f(y + dt / 2 * k1); k3 = f(y + dt / 2 * k2); k4 = f(y + dt * k3)
            new = y + dt / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
            if y[0] * new[0] < 0:
                crossings.append(t + dt * y[0] / (y[0] - new[0]))
            y, t = new, t + dt
            drift = max(drift, abs(1.5 * (y[1] ** 2 + y[0] ** 4) / e0 - 1))
        return 2 * (crossings[1] - crossings[0]), drift

    products = []
    for a0 in (2.0, 1.0, 0.25):
        period, drift = run(a0, 1e-3 / a0, 50 / a0)
        products.append(period * a0)
        print(f"  amplitude={a0} period={period:.6f} period*amplitude={period*a0:.6f} energy drift={drift:.1e}")
    check("energy conservation and classical scaling", np.ptp(products) < 1e-5)


def running():
    print("Running coupling with an irrelevant remainder")
    b, theta, C = 0.1, 0.25, 0.05
    M = C / (1 - theta)
    v = b / (2 * C * (1 + M))
    for n in (100, 1000, 10000):
        # The fine coupling is tuned so that the trajectory stays in the domain for n steps.
        u0 = 1 / (b * n + 10)
        u, r, us = u0, M * u0**2, [u0]
        ok = True
        for _ in range(n):
            nu = 1 / (1 / u - b - 0.9 * C * (u + r / u))
            r = theta * r + C * u**2
            u = nu
            us.append(u)
            ok &= r <= M * u**2 * (1 + 1e-12)
        lhs = abs(1 / u0 - 1 / u - b * n)
        rhs = 2 * C * (1 + M) / b * math.log(u / u0)
        amp = math.prod(1 + 0.2 * x for x in us[:-1])
        cap = (u / u0) ** (2 * 0.2 / b)
        print(f"  scales={n:5d} g2 {u0:.2e}->{u:.4f} error={lhs:.4f} bound={rhs:.4f} marginal gain={amp:.3e} cap={cap:.3e}")
        check("remainder, logarithmic error and marginal gain", ok and max(us) <= v and lhs <= rhs and amp <= cap)


def volume():
    print("Independent two-state sites, flip probability 0.3 per layer")
    p, q = 0.7, 0.3
    rho = 2 * math.sqrt(p * q)
    for n in (1, 10, 50, 200):
        best = 1 - sum(math.comb(n, j) * min(p**j * q ** (n - j), q**j * p ** (n - j)) for j in range(n + 1))
        print(f"  sites={n:4d} best global constant={best:.6f} lower bound={1-rho**n:.6f} one-site constant={p-q:.6f}")
        check("global constant exceeds the lower bound", best >= 1 - rho**n - 1e-12)


def surface():
    print("Planar transport on the non-Abelian group S3, jump rate 0.8")
    els = list(itertools.permutations(range(3)))
    idx = {g: i for i, g in enumerate(els)}
    mul = lambda g, h: tuple(g[h[i]] for i in range(3))
    inv = lambda g: tuple(np.argsort(g))
    kappa = 0.8
    law = lambda t: math.exp(-kappa * t) * np.eye(6)[idx[(0, 1, 2)]] + (1 - math.exp(-kappa * t)) / 6

    def move(t):
        w, m = law(t), np.zeros((6, 6))
        for g in els:
            for h in els:
                m[idx[g], idx[mul(g, h)]] += w[idx[h]]
        return m

    cuts = rng.dirichlet(np.ones(40)) * 3.0
    whole, cut = move(3.0), np.linalg.multi_dot([move(t) for t in cuts])
    central = max(abs(law(1.0)[idx[mul(mul(g, h), inv(g))]] - law(1.0)[idx[h]]) for g in els for h in els)
    f = rng.normal(size=6)
    ratio = (whole @ f - f.mean()) / (f - f.mean())
    print(f"  one strip against 40 pieces={np.abs(whole-cut).max():.1e} decay={ratio[0]:.9f} exact={math.exp(-2.4):.9f}")
    check("subdivision, centrality and rate", np.abs(whole - cut).max() < 1e-12 and central < 1e-15 and np.allclose(ratio, math.exp(-2.4)))


for part in (torus, energy_law, locked, running, volume, surface):
    part()
print("All checks passed")
