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

    tu, wu = np.polynomial.legendre.leggauss(64)
    u = 0.5 * (tu + 1.0)
    du = 0.5 * wu
    q_u = 0.25 * u * (6.0 - 5.0 * u)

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
        tag = "T_full > B_Liou (FAIL)" if T_full > B_liou else "T_full <= B_Liou (OK!)"
        print(
            f"  {name:30s} | T_full/B_cl={T_full/B_cl:.5f} | B_Liou/B_cl={B_liou/B_cl:.5f} "
            f"| T_full/B_Liou={T_full/max(B_liou,1e-12):7.4f} [{tag}]"
        )

if __name__ == "__main__":
    test_liouville_shield_vs_full_3d()
