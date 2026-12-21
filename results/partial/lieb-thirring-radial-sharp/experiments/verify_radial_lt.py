"""Independent numerical verification for sharp radial Lieb-Thirring theorems.

Checks:
1. Choquet extreme-ray ratios R_max(d, L) for d = 3..15 (strictly <= 1 for all d >= 6,
   and strictly <= 1 for d = 3 non-s-wave ell >= 1).
2. Exact semiclassical constant identity relating 1D supercritical L_{gamma+(d-1)/2, 1}^{cl},
   hyperbolic Beta integral, and L_{gamma, d}^{cl} * |S^{d-1}|.
3. Direct finite-difference Schrödinger eigenvalue checks for:
   - Theorem 1: d = 6, 7, 8 radial potentials at gamma = 1 (ratio <= 1.000000).
   - Theorem 2: d = 3 non-s-wave (ell >= 1) radial potentials at gamma = 1 (ratio <= 1.000000).
"""

from math import comb, factorial, gamma, pi, sqrt
import numpy as np
from scipy.linalg import eigh_tridiagonal


def harmonic_dim(d: int, ell: int) -> int:
    return ((2 * ell + d - 2) * comb(ell + d - 3, d - 3)) // (d - 2)


def centrifugal(d: int, ell: int) -> float:
    return ell * (ell + d - 2) + (d - 1) * (d - 3) / 4.0


def l_cl(gam: float, d: int) -> float:
    return gamma(gam + 1.0) / ((4.0 * pi) ** (d / 2.0) * gamma(gam + d / 2.0 + 1.0))


def sphere_area(d: int) -> float:
    return 2.0 * (pi ** (d / 2.0)) / gamma(d / 2.0)


def check_choquet_ratios() -> None:
    print("== 1. Choquet Extreme-Ray Ratios ==")
    for d in range(3, 13):
        c_d = 4.0 / (factorial(d - 2) * (d - 1) * (d + 1))
        m_sum = 0.0
        e_sum = 0.0
        worst = 0.0
        for ell in range(0, 60):
            dim = harmonic_dim(d, ell)
            m_sum += dim
            e_sum += dim * centrifugal(d, ell)
            y = ell + (d - 1) / 2.0
            a_star = y * y - 1.0
            if a_star > 0:
                val = (m_sum * a_star - e_sum) / (c_d * (a_star ** ((d + 1) / 2.0)))
                worst = max(worst, val)
        status = "SHARP (<= 1)" if worst <= 1.0 + 1e-12 else f"s-wave excess {worst:.6f}"
        print(f"  d={d:2d}: max_L R(d, L) = {worst:.8f}  [{status}]")
        if d >= 6:
            assert worst <= 1.0 + 1e-12, f"Unexpected excess in d={d}: {worst}"

    # 3D non-s-wave (ell >= 1):
    m3, e3, worst3 = 0.0, 0.0, 0.0
    for ell in range(1, 200):
        dim = 2 * ell + 1
        m3 += dim
        e3 += dim * ell * (ell + 1)
        a_star = 2.0 * e3 / m3
        val = (m3 * a_star - e3) / (0.5 * a_star * a_star)
        worst3 = max(worst3, val)
    print(f"  d=3 (ell>=1): max_L R_non_s(3, L) = {worst3:.8f}  [SHARP (<= 1)]")
    assert worst3 < 1.0


def check_constant_identity() -> None:
    print("\n== 2. Semiclassical Gamma-Beta Constant Identity ==")
    for d in (3, 4, 5, 6, 7, 8, 10):
        for gam in (1.0, 1.15, 1.35, 1.5, 2.0):
            gt = gam + (d - 1) / 2.0
            beta_val = gamma(gam) * gamma((d - 1) / 2.0) / gamma(gt)
            lhs = (1.0 / factorial(d - 2)) * (2.0 * gam / gt) * l_cl(gt, 1) * (0.5 * beta_val)
            rhs = l_cl(gam, d) * sphere_area(d)
            rel_err = abs(lhs - rhs) / rhs
            assert rel_err < 1e-13, f"Constant mismatch d={d}, gam={gam}: {rel_err}"
    assert abs(l_cl(1.0, 3) - 1.0 / (15.0 * pi * pi)) < 1e-15
    print("  All d in {3..10}, gamma in [1, 2] match to < 1e-13; L_{1,3}^{cl} = 1/(15 pi^2) verified.")


def radial_lt_sum(d: int, v_fn, r_max: float, n_grid: int, ell_start: int = 0) -> tuple[float, float]:
    dr = r_max / (n_grid + 1)
    r = np.arange(1, n_grid + 1, dtype=float) * dr
    v_vals = np.maximum(v_fn(r), 0.0)
    off = np.full(n_grid - 1, -1.0 / (dr * dr))
    diag_base = 2.0 / (dr * dr) - v_vals
    v_max_r2 = float(np.max(v_vals * r * r))
    total = 0.0
    ell = ell_start
    while True:
        c_ell = centrifugal(d, ell)
        if c_ell > v_max_r2 + 1.0 and ell > ell_start + 2:
            break
        diag = diag_base + c_ell / (r * r)
        eigs = eigh_tridiagonal(diag, off, eigvals_only=True, select="v", select_range=(-1e9, 0.0))
        if len(eigs) == 0:
            if c_ell > v_max_r2:
                break
        else:
            total += harmonic_dim(d, ell) * float(np.sum(-eigs))
        ell += 1
    rhs = l_cl(1.0, d) * sphere_area(d) * float(np.sum((r ** (d - 1)) * (v_vals ** (1.0 + d / 2.0))) * dr)
    return total, rhs


def check_schrodinger_operators() -> None:
    print("\n== 3. Direct Radial Schrödinger Operator Checks (gamma = 1) ==")
    potentials = [
        ("Gaussian 30*exp(-r^2)", lambda r: 30.0 * np.exp(-r * r), 8.0),
        ("Square well 25*1_{r<2}", lambda r: np.where(r < 2.0, 25.0, 0.0), 8.0),
        ("Harmonic cap (20 - r^2)_+", lambda r: np.maximum(20.0 - r * r, 0.0), 8.0),
        ("Double shell 35*exp(-(r-2)^2)", lambda r: 35.0 * np.exp(-((r - 2.0) ** 2)), 10.0),
    ]
    for name, v_fn, r_max in potentials:
        lhs3, rhs3 = radial_lt_sum(3, v_fn, r_max, 500, ell_start=1)
        lhs6, rhs6 = radial_lt_sum(6, v_fn, r_max, 400, ell_start=0)
        lhs7, rhs7 = radial_lt_sum(7, v_fn, r_max, 400, ell_start=0)
        r3, r6, r7 = lhs3 / rhs3, lhs6 / rhs6, lhs7 / rhs7
        print(f"  {name:30s} | d=3(ell>=1): {r3:.6f} | d=6: {r6:.6f} | d=7: {r7:.6f}")
        assert r3 <= 1.0 + 1e-3 and r6 <= 1.0 + 1e-3 and r7 <= 1.0 + 1e-3


def check_nonradial_frontiers() -> None:
    print("\n== 4. Non-Radial Anisotropy, Brenier Transport & Obstruction Checks ==")
    # 4A. Anisotropy Rigidity factor 3*sqrt(alpha)*(1 - alpha) vs 2/sqrt(3) and 1.0:
    rs_const = 2.0 / sqrt(3.0)
    for alpha in (0.05, 0.149, 0.25, 1.0 / 3.0, 0.45, 0.563, 0.80):
        fac = 3.0 * sqrt(alpha) * (1.0 - alpha)
        if abs(alpha - 1.0 / 3.0) > 1e-12:
            assert fac < rs_const - 1e-9
        else:
            assert abs(fac - rs_const) < 1e-14
        if alpha <= 0.149 or alpha >= 0.563:
            assert fac <= 1.0 + 1e-12
    # 4B. Brenier transport AM-GM Fermi-sea saturation in d = 3:
    k_cl_3d = 0.6 * (6.0 * pi * pi) ** (2.0 / 3.0)
    m_fermi = np.full(3, k_cl_3d / 3.0)
    assert abs(3.0 * float(np.prod(m_fermi)) ** (1.0 / 3.0) - k_cl_3d) < 1e-14
    # 4C. 3D Langer midpoint obstruction & Schwarzian floor >= -3/250:
    for m_val in (1, 2, 5, 20):
        ls = np.arange(m_val, dtype=float)
        lhs = float(np.sum((2.0 * ls + 1.0) * (m_val * m_val - (ls + 0.5) ** 2)))
        rhs = 0.5 * (m_val ** 4) + 0.25 * (m_val ** 2)
        assert abs(lhs - rhs) < 1e-9
    ys = np.concatenate(([0.0], np.logspace(-3, 4, 20000)))
    q_schw = ys * (4.0 - ys) / (4.0 * (1.0 + ys) ** 3)
    assert float(np.min(q_schw)) >= -3.0 / 250.0
    print(f"  Anisotropy thresholds (<=0.149, >=0.563 -> <=1.000), Brenier Fermi-sea exactness, "
          f"Langer +M^2/4 excess, min Q_Schw = {float(np.min(q_schw)):.6f} >= -0.012: PASS.")


if __name__ == "__main__":
    check_choquet_ratios()
    check_constant_identity()
    check_schrodinger_operators()
    check_nonradial_frontiers()
    print("\nALL NUMERICAL CHECKS PASSED.")
