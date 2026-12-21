"""
Experiment 3 (ProofAtlas #263 — Sharp 3D Lieb-Thirring Conjecture L_{1,3} = 1/(15 pi^2)):
1. Exact 1D/3D numerical audit of radial potentials V(r) >= 0 (including multi-shell,
   optimized spline potentials via L-BFGS, narrow shells with L=1,2,3 angular momenta,
   and 2-well / ring / saddle non-radial 3D potentials!).
2. Test our BOLD PROOF IDEA for FULL 3D RADIAL LIEB-THIRRING (combining l=0 with l>=1):
   (a) Keeping the strictly positive Liouville shield Q_tilde(t) = (1 + 6 y) / (4 (1 + y)^3) > 0!
   (b) Supersymmetric Darboux peeling of l=0 bound states into l=1:
       Check numerically whether peeling the l=0 ground state (or all l=0 states) via
       V_tilde = V + 2 (phi_0'/phi_0)' satisfies a SHARP KdV-type inequality in 3D:
       lambda_0 + L_{1,3}^{cl} int V_tilde_+^{5/2} dx <= L_{1,3}^{cl} int V^{5/2} dx !!
"""
import math
import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.optimize import minimize

L13_CL = 1.0 / (15.0 * math.pi**2)

def radial_lt_ratio(V_fn, r_max=20.0, N=600, l_max=25):
    """Compute exact 3D radial LT sum / (L_{1,3}^{cl} * int_{R^3} V^{5/2} dx) via FD on (0, r_max)."""
    h = r_max / (N + 1)
    r = np.linspace(h, r_max - h, N)
    V = np.maximum(V_fn(r), 0.0)
    # Denominator: L_{1,3}^{cl} * 4 pi int_0^inf V(r)^{5/2} r^2 dr
    denom = L13_CL * 4.0 * math.pi * float(np.sum((V ** 2.5) * (r ** 2)) * h)
    if denom <= 1e-18:
        return 0.0, 0.0, 0.0, 0

    off = -np.ones(N - 1) / (h * h)
    total_tr = 0.0
    l0_tr = 0.0
    n_neg = 0
    for l in range(l_max + 1):
        diag = 2.0 / (h * h) + l * (l + 1) / (r * r) - V
        # Compute negative eigenvalues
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
    """
    TEST THE SUPERSYMMETRIC DARBOUX / CRUM PEELING INEQUALITY FOR 3D RADIAL l=0!
    Suppose H_0 = -d^2/dr^2 - V(r) on L^2(0, inf) (Dirichlet BC at 0) has ground state
    u_0(r) > 0 with eigenvalue -lam_0 < 0.
    Let g(r) = (u_0(r)/r)' / (u_0(r)/r) = u_0'(r)/u_0(r) - 1/r.
    Then H_1_tilde = -d^2/dr^2 + 2/r^2 - V_tilde(r), where V_tilde(r) = V(r) + 2 g'(r),
    is EXACTLY ISOSPECTRAL to H_0 minus {-lam_0}!!
    Wait: ALSO what if we check:
      (I) Single-step 3D Darboux conservation:
          Does lam_0 + L_{1,3}^{cl} * 4 pi int V_tilde_+^{5/2} r^2 dr <= L_{1,3}^{cl} * 4 pi int V^{5/2} r^2 dr ?
          Wait: no, H_1_tilde only replaces l=0 (multiplicity 1), NOT all l>=1!
          Check BOTH:
          (I-a) What is delta_I := 4 pi int (V^{5/2} - V_tilde_+^{5/2}) r^2 dr compared to lam_0 / L_{1,3}^{cl}?!
          (I-b) Even more fundamental: compare Tr((H_0)_-) + sum_{l>=1} (2l+1) Tr((H_l)_-)
                if we replace the l=0 ground state -lam_0 by the residual H_1_tilde!
    """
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
        # phi0 = u0 / r; g = phi0'/phi0 = u0'/u0 - 1/r
        # Use exact second-order ODE: u0'' = (lam0 - V) u0!
        # Let f = u0'/u0, then f' = u0''/u0 - f^2 = lam0 - V - f^2!
        # And g = f - 1/r, so g' = f' + 1/r^2 = lam0 - V - f^2 + 1/r^2!
        # Wait: NO numerical differentiation error for g' if we use central diff for u0' ONLY!
        u0_p = np.zeros_like(u0)
        u0_p[1:-1] = (u0[2:] - u0[:-2]) / (2.0 * h)
        u0_p[0] = (u0[1] - 0.0) / (2.0 * h)  # u0(0) = 0
        u0_p[-1] = (0.0 - u0[-2]) / (2.0 * h)
        # Avoid tiny u0 tail noise: cut off where u0 < 1e-12 * max(u0)
        mask = u0 > 1e-11 * np.max(u0)
        f = np.zeros_like(u0)
        f[mask] = u0_p[mask] / u0[mask]
        f[~mask] = -math.sqrt(lam0)  # exact asymptotic!
        gp = lam0 - V - f**2 + 1.0 / (r**2)
        V_tilde = V + 2.0 * gp
        V_tilde_pos = np.maximum(V_tilde, 0.0)

        I_V = 4.0 * math.pi * float(np.sum((V ** 2.5) * (r ** 2)) * h)
        I_Vt = 4.0 * math.pi * float(np.sum((V_tilde_pos ** 2.5) * (r ** 2)) * h)
        # Check isospectrality of H_1_tilde = -d^2 + 2/r^2 - V_tilde
        diag1 = 2.0 / (h * h) + 2.0 / (r * r) - V_tilde
        ev1 = eigh_tridiagonal(diag1, off, eigvals_only=True, select="i", select_range=(0, 2))
        iso_err = abs(ev1[0] - evals[1]) if evals[1] < 0 else 0.0

        # Check Darboux constant: lam0 / (L13_CL * (I_V - I_Vt))!
        dI = I_V - I_Vt
        ratio_darboux = lam0 / (L13_CL * dI) if dI > 1e-12 else float("inf")
        # Also compute full radial LT ratio for V
        R_full, R_0, R_ge1, n_neg = radial_lt_ratio(Vfn, r_max=r_max, N=600)
        print(
            f"  {name:30s} | lam0={lam0:6.3f} | iso={iso_err:.1e} | I_Vt/I_V={I_Vt/I_V:6.3f} "
            f"| Darboux_ratio={ratio_darboux:6.4f} | R_full={R_full:.5f} (l0={R_0:.4f}, l>=1={R_ge1:.4f}, N={n_neg})"
        )

def test_radial_counterexample_hunt():
    print("\n=== TEST 3A: OPTIMIZED RADIAL 3D LIEB-THIRRING RATIO SEARCH ===")
    # Optimize a smooth radial potential V(r) = sum_k c_k^2 exp(-((r - r_k)/w_k)^2) to MAXIMIZE R_full!
    N = 300
    r_max = 12.0
    h = r_max / (N + 1)
    r = np.linspace(h, r_max - h, N)
    off = -np.ones(N - 1) / (h * h)
    # Basis of 16 radial Gaussians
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
            # Shell
            p0 = np.exp(-((centers - 2.5) / 0.8)**2) * 4.0
        elif trial == 2:
            # Two shells
            p0 = (np.exp(-((centers - 1.0) / 0.5)**2) + np.exp(-((centers - 3.5) / 0.5)**2)) * 4.0
        else:
            p0 = rng.uniform(0.0, 5.0, size=16) * np.exp(-0.2 * centers)
        res = minimize(neg_ratio, p0, method="Nelder-Mead", options={"maxiter": 600})
        R = -res.fun
        if R > best_R:
            best_R = R
            best_p = res.x
        print(f"  trial {trial:2d}: best R_full = {R:.6f}")
    # Re-evaluate best_p at high resolution N=1000
    V_best = lambda rr: (np.exp(-((rr[:, None] - centers[None, :]) / widths[None, :]) ** 2) @ (best_p ** 2))
    R_hi, R0_hi, Rge1_hi, n_neg = radial_lt_ratio(V_best, r_max=16.0, N=1000, l_max=40)
    print(f"  HIGH-RES VERIFICATION of best radial V: R_full={R_hi:.6f} (l0={R0_hi:.5f}, l>=1={Rge1_hi:.5f}, N={n_neg})")

if __name__ == "__main__":
    test_darboux_3d_peeling()
    test_radial_counterexample_hunt()
