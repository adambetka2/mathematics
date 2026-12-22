import math
import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.optimize import minimize

L13_CL = 1.0 / (15.0 * math.pi**2)

def radial_lt_ratio(V_fn, r_max=20.0, N=600, l_max=25):
    h = r_max / (N + 1)
    r = np.linspace(h, r_max - h, N)
    V = np.maximum(V_fn(r), 0.0)
    denom = L13_CL * 4.0 * math.pi * float(np.sum((V ** 2.5) * (r ** 2)) * h)
    if denom <= 1e-18:
        return 0.0, 0.0, 0.0, 0

    off = -np.ones(N - 1) / (h * h)
    total_tr = 0.0
    l0_tr = 0.0
    n_neg = 0
    for l in range(l_max + 1):
        diag = 2.0 / (h * h) + l * (l + 1) / (r * r) - V
        evals = eigh_tridiagonal(diag, off, eigvals_only=True, select="v", select_range=(-1e12, 0.0))
        if len(evals) == 0:
            if l > 2:
                break
            continue
        tr_l = float(np.sum(-evals))
        if l == 0:
            l0_tr = tr_l
        total_tr += (2 * l + 1) * tr_l
        n_neg += (2 * l + 1) * len(evals)
    return total_tr / denom, l0_tr / denom, (total_tr - l0_tr) / denom, n_neg

def test_darboux_3d_peeling():
    print("\n=== TEST 3B: 3D RADIAL SUPERSYMMETRIC DARBOUX PEELING (H_{l=0} -> H_{l=1}) ===")
    N = 1200
    r_max = 25.0
    h = r_max / (N + 1)
    r = np.linspace(h, r_max - h, N)
    off = -np.ones(N - 1) / (h * h)

    potentials = [
        ("Lane-Emden-like (1+r^2)^-2 * 6", lambda r: 6.0 / (1.0 + r**2)**2),
        ("Lane-Emden-like (1+r^2)^-2 * 25", lambda r: 25.0 / (1.0 + r**2)**2),
        ("Gaussian 5 e^{-r^2}", lambda r: 5.0 * np.exp(-r**2)),
        ("Gaussian 20 e^{-r^2}", lambda r: 20.0 * np.exp(-r**2)),
        ("Square well 3 * 1_{r<1.5}", lambda r: np.where(r < 1.5, 3.0, 0.0)),
        ("Square well 12 * 1_{r<1.5}", lambda r: np.where(r < 1.5, 12.0, 0.0)),
        ("Yukawa 4 e^{-r}/r", lambda r: 4.0 * np.exp(-r) / r),
        ("Shell 4 e^{-(r-2)^2}", lambda r: 4.0 * np.exp(-(r - 2.0)**2)),
        ("Shell 15 e^{-4(r-2)^2}", lambda r: 15.0 * np.exp(-4.0 * (r - 2.0)**2)),
        ("Sech^2 3/cosh^2(r)", lambda r: 3.0 / np.cosh(r)**2),
    ]
    for name, Vfn in potentials:
        V = Vfn(r)
        diag = 2.0 / (h * h) - V
        evals, evecs = eigh_tridiagonal(diag, off, select="i", select_range=(0, 3))
        if evals[0] >= 0:
            continue
        lam0 = -float(evals[0])
        u0 = evecs[:, 0]
        if u0[0] < 0:
            u0 = -u0
        u0_p = np.zeros_like(u0)
        u0_p[1:-1] = (u0[2:] - u0[:-2]) / (2.0 * h)
        u0_p[0] = (u0[1] - 0.0) / (2.0 * h)
        u0_p[-1] = (0.0 - u0[-2]) / (2.0 * h)
        mask = u0 > 1e-11 * np.max(u0)
        f = np.zeros_like(u0)
        f[mask] = u0_p[mask] / u0[mask]
        f[~mask] = -math.sqrt(lam0)
        gp = lam0 - V - f**2 + 1.0 / (r**2)
        V_tilde = V + 2.0 * gp
        V_tilde_pos = np.maximum(V_tilde, 0.0)

        I_V = 4.0 * math.pi * float(np.sum((V ** 2.5) * (r ** 2)) * h)
        I_Vt = 4.0 * math.pi * float(np.sum((V_tilde_pos ** 2.5) * (r ** 2)) * h)
        diag1 = 2.0 / (h * h) + 2.0 / (r * r) - V_tilde
        ev1 = eigh_tridiagonal(diag1, off, eigvals_only=True, select="i", select_range=(0, 2))
        iso_err = abs(ev1[0] - evals[1]) if evals[1] < 0 else 0.0

        dI = I_V - I_Vt
        ratio_darboux = lam0 / (L13_CL * dI) if dI > 1e-12 else float("inf")
        R_full, R_0, R_ge1, n_neg = radial_lt_ratio(Vfn, r_max=r_max, N=600)
        print(
            f"  {name:30s} | lam0={lam0:6.3f} | iso={iso_err:.1e} | I_Vt/I_V={I_Vt/I_V:6.3f} "
            f"| Darboux_ratio={ratio_darboux:6.4f} | R_full={R_full:.5f} (l0={R_0:.4f}, l>=1={R_ge1:.4f}, N={n_neg})"
        )

def test_radial_counterexample_hunt():
    print("\n=== TEST 3A: OPTIMIZED RADIAL 3D LIEB-THIRRING RATIO SEARCH ===")
    N = 300
    r_max = 12.0
    h = r_max / (N + 1)
    r = np.linspace(h, r_max - h, N)
    off = -np.ones(N - 1) / (h * h)
    centers = np.linspace(0.0, 6.0, 16)
    widths = np.full(16, 0.55)
    B = np.exp(-((r[:, None] - centers[None, :]) / widths[None, :]) ** 2)

    def neg_ratio(params):
        V = B @ (params ** 2) + 1e-12
        denom = L13_CL * 4.0 * math.pi * float(np.sum((V ** 2.5) * (r ** 2)) * h)
        total = 0.0
        for l in range(25):
            diag = 2.0 / (h * h) + l * (l + 1) / (r * r) - V
            ev = eigh_tridiagonal(diag, off, eigvals_only=True, select="v", select_range=(-1e12, 0.0))
            if len(ev) == 0:
                if l > 1:
                    break
                continue
            total += (2 * l + 1) * float(np.sum(-ev))
        return -total / denom

    rng = np.random.default_rng(7)
    best_R = 0.0
    best_p = None
    for trial in range(12):
        if trial == 0:
            p0 = np.exp(-centers * 0.5) * 3.0
        elif trial == 1:
            p0 = np.exp(-((centers - 2.5) / 0.8)**2) * 4.0
        elif trial == 2:
            p0 = (np.exp(-((centers - 1.0) / 0.5)**2) + np.exp(-((centers - 3.5) / 0.5)**2)) * 4.0
        else:
            p0 = rng.uniform(0.0, 5.0, size=16) * np.exp(-0.2 * centers)
        res = minimize(neg_ratio, p0, method="Nelder-Mead", options={"maxiter": 600})
        R = -res.fun
        if R > best_R:
            best_R = R
            best_p = res.x
        print(f"  trial {trial:2d}: best R_full = {R:.6f}")
    V_best = lambda rr: (np.exp(-((rr[:, None] - centers[None, :]) / widths[None, :]) ** 2) @ (best_p ** 2))
    R_hi, R0_hi, Rge1_hi, n_neg = radial_lt_ratio(V_best, r_max=16.0, N=1000, l_max=40)
    print(f"  HIGH-RES VERIFICATION of best radial V: R_full={R_hi:.6f} (l0={R0_hi:.5f}, l>=1={Rge1_hi:.5f}, N={n_neg})")

if __name__ == "__main__":
    test_darboux_3d_peeling()
    test_radial_counterexample_hunt()
