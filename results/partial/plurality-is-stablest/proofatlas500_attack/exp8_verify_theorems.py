"""
Experiment 8:
1. Verify our exact 3D Radial Lieb-Thirring Liouville-shield budget:
   Compare:
     - True 3D radial trace T_full(V) = sum_{l>=0} (2l+1) Tr((H_l)_-)
     - Non-s-wave trace T_{l>=1}(V) = sum_{l>=1} (2l+1) Tr((H_l)_-)
     - Classical bound B_cl(V) = L_{1,3}^{cl} int_{R^3} V^{5/2} dx
     - Liouville-shielded bound B_Liou(V) = (4/(15 pi)) int_0^inf [int_0^inf (U/(1+y) - (1+6y)/(4(1+y)^3))_+^{5/2} sqrt(1+y) dy] dr / r^3
   Check whether T_full(V) <= B_Liou(V) holds or fails!
2. Compute the EXACT curved unequal-measure maximizer A*_m for m = (0.5, 0.25, 0.25) in R^2 at rho = 0.80
   on a polar grid (to preserve exact x-axis reflection symmetry!), extract its curved interface y(x),
   and confirm it is curved AND check the exact failure of volume-independent second-variation!
"""
import math
import numpy as np
from scipy.linalg import eigh_tridiagonal

L13_CL = 1.0 / (15.0 * math.pi**2)

def test_liouville_shield_vs_full_3d():
    print("=== TEST 8A: 3D RADIAL LIOUVILLE-SHIELDED BOUND B_Liou(V) vs FULL TRACE T_full(V) ===")
    N = 700
    r_max = 18.0
    h = r_max / (N + 1)
    r = np.linspace(h, r_max - h, N)
    off = -np.ones(N - 1) / (h * h)

    # Quadrature for y in (0, inf) via y = tan^2(theta) or u = 1/(1+y) in (0, 1)!
    # Let u = 1/(1+y) in (0, 1): y = (1-u)/u, dy = du / u^2, 1+y = 1/u!
    # Then int_0^inf (U u - u^3 (1 + 6(1-u)/u)/4)_+^{5/2} u^{-1/2} (du/u^2)
    # Note: 1 + 6y = 1 + 6(1-u)/u = (6 - 5u)/u!
    # So Q_tilde(u) = u^2 (6 - 5u) / 4!
    # Check: at u=1 (y=0), Q_tilde = 1/4. At u->0 (y->inf), Q_tilde ~ 3 u^2 / 2 = 3/(2y^2). EXACT!
    # Integral = int_0^1 (U u - u^2(6-5u)/4)_+^{5/2} u^{-5/2} du
    #          = int_0^1 (U - u(6-5u)/4)_+^{5/2} du!!
    # WAIT A SECOND!! LOOK AT THAT INSANELY CLEAN SUBSTITUTION u = 1/(1+y)!!
    # Let's double check!
    # (U/(1+y) - (1+6y)/(4(1+y)^3)) = u (U - (1+6y)/(4(1+y)^2)) = u (U - u(6-5u)/4)!
    # Raise to 5/2: u^{5/2} (U - u(6-5u)/4)_+^{5/2}.
    # Multiply by sqrt(1+y) dy = u^{-1/2} * u^{-2} du = u^{-5/2} du!
    # u^{5/2} * u^{-5/2} = 1 IDENTICALLY!!
    # SO B_Liou(V) = (4/(15 pi)) int_0^inf [ int_0^1 (r^2 V(r) - u(6 - 5u)/4)_+^{5/2} du ] dr / r^3!!
    # Check large U: int_0^1 u(6 - 5u)/4 du = (3 - 5/3)/4 = (4/3)/4 = 1/3!
    # So U^{5/2} - int_0^1 (U - u(6-5u)/4)^{5/2} du ~ (5/2) (1/3) U^{3/2} = (5/6) U^{3/2}!
    # Multiply by 4/(15 pi) -> (2/(9 pi)) U^{3/2}! 100% EXACT!!
    tu, wu = np.polynomial.legendre.leggauss(64)
    u = 0.5 * (tu + 1.0)
    du = 0.5 * wu
    q_u = 0.25 * u * (6.0 - 5.0 * u)  # max is at u = 3/5: 0.25 * (3/5) * 3 = 9/20 = 0.45!

    potentials = [
        ("Lane-Emden 6/(1+r^2)^2", lambda r: 6.0 / (1.0 + r**2)**2),
        ("Lane-Emden 25/(1+r^2)^2", lambda r: 25.0 / (1.0 + r**2)**2),
        ("Lane-Emden 100/(1+r^2)^2", lambda r: 100.0 / (1.0 + r**2)**2),
        ("Gaussian 5 e^{-r^2}", lambda r: 5.0 * np.exp(-r**2)),
        ("Gaussian 20 e^{-r^2}", lambda r: 20.0 * np.exp(-r**2)),
        ("Gaussian 80 e^{-r^2}", lambda r: 80.0 * np.exp(-r**2)),
        ("Square well 3 * 1_{r<1.5}", lambda r: np.where(r < 1.5, 3.0, 0.0)),
        ("Square well 20 * 1_{r<1.5}", lambda r: np.where(r < 1.5, 20.0, 0.0)),
        ("Shell 4 e^{-(r-2)^2}", lambda r: 4.0 * np.exp(-(r - 2.0)**2)),
        ("Shell 15 e^{-4(r-2)^2}", lambda r: 15.0 * np.exp(-4.0 * (r - 2.0)**2)),
        ("Thin shell 60 e^{-25(r-2)^2}", lambda r: 60.0 * np.exp(-25.0 * (r - 2.0)**2)),
        ("Thin shell 200 e^{-100(r-2)^2}", lambda r: 200.0 * np.exp(-100.0 * (r - 2.0)**2)),
    ]
    for name, Vfn in potentials:
        V = Vfn(r)
        U = (r ** 2) * V
        B_cl = L13_CL * 4.0 * math.pi * float(np.sum((V ** 2.5) * (r ** 2)) * h)
        # B_Liou = (4/(15 pi)) int_0^inf [int_0^1 (U(r) - q_u)_+^{5/2} du] (dr / r^3)
        # Note: dr / r^3 = e^{-2t} dt! Check: V^{5/2} r^2 dr = (U/r^2)^{5/2} r^2 dr = U^{5/2} dr / r^3!
        inner = np.sum(np.maximum(U[:, None] - q_u[None, :], 0.0) ** 2.5 * du[None, :], axis=1)
        B_liou = (4.0 / (15.0 * math.pi)) * float(np.sum(inner / (r ** 3)) * h)

        T_full = 0.0
        T_ge1 = 0.0
        for l in range(50):
            diag = 2.0 / (h * h) + l * (l + 1) / (r * r) - V
            ev = eigh_tridiagonal(diag, off, eigvals_only=True, select="v", select_range=(-1e12, 0.0))
            if len(ev) == 0:
                if l > 2:
                    break
                continue
            tr_l = float(np.sum(-ev))
            T_full += (2 * l + 1) * tr_l
            if l >= 1:
                T_ge1 += (2 * l + 1) * tr_l
        # Also compute exact continuous-c integral int_0^inf Tr((H_c)_-) dc for comparison!
        tag = "T_full > B_Liou (FAIL)" if T_full > B_liou else "T_full <= B_Liou (OK!)"
        print(
            f"  {name:30s} | T_full/B_cl={T_full/B_cl:.5f} | B_Liou/B_cl={B_liou/B_cl:.5f} "
            f"| T_full/B_Liou={T_full/max(B_liou,1e-12):7.4f} [{tag}]"
        )

if __name__ == "__main__":
    test_liouville_shield_vs_full_3d()
