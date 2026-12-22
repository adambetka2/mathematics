import math
import numpy as np
from rc_theorem import eval_R_matrix, make_ray, make_arc, make_segment

def test_break_Rc():
    print("=== TEST 5B: TRYING TO BREAK E_c[R(c)] >= 0 AND lmax(R) >= 0 ===")
    for rho in [0.3, 0.7, 0.9, 0.97]:
        print(f"\n--- rho = {rho} ---")
        for y in [-0.3, -0.8, -1.5, -2.5]:
            v = np.array([0.0, y])
            edges = [
                make_ray(v, 0.0),
                make_ray(v, math.pi),
                make_ray(v, 1.5*math.pi),
            ]
            lmin, lmax, tr, K, M = eval_R_matrix(edges, rho)
            print(f"  T-junc y={y:+5.2f} | lmin={lmin:+.4e} | lmax={lmax:+.4e} | E[R]={tr:+.4e} | K12={K[0,1]:.3e}, K13={K[0,2]:.3e}")

        rng = np.random.default_rng(123)
        min_tr = 1e9
        min_lmax = 1e9
        worst_tr_info = None
        worst_lmax_info = None
        for _ in range(300):
            angs = np.sort(rng.uniform(0.0, 2.0 * math.pi, size=3))
            v = rng.normal(0.0, 1.2, size=2)
            edges = [make_ray(v, float(a), n_pts=40, L=6.0) for a in angs]
            lmin, lmax, tr, K, M = eval_R_matrix(edges, rho)
            if tr < min_tr:
                min_tr = tr
                worst_tr_info = (np.degrees(np.diff(np.append(angs, angs[0]+2*math.pi))), v, lmin, lmax, tr)
            if lmax < min_lmax:
                min_lmax = lmax
                worst_lmax_info = (np.degrees(np.diff(np.append(angs, angs[0]+2*math.pi))), v, lmin, lmax, tr)
        print(f"  300 random shifted cones: min E[R]={min_tr:+.4e} (degs={np.round(worst_tr_info[0],1)}, v={np.round(worst_tr_info[1],2)}, lmax={worst_tr_info[3]:+.3e})")
        print(f"  300 random shifted cones: min lmax={min_lmax:+.4e} (degs={np.round(worst_lmax_info[0],1)}, v={np.round(worst_lmax_info[1],2)}, E[R]={worst_lmax_info[4]:+.3e})")

        for eps in [0.1, 0.3, 0.6]:
            edges = []
            for k in range(3):
                ang = k * 2.0 * math.pi / 3.0
                dvec = np.array([math.cos(ang), math.sin(ang)])
                nvec = np.array([-math.sin(ang), math.cos(ang)])
                tq, wq = np.polynomial.legendre.leggauss(60)
                s = 3.0 * (tq + 1.0)
                ds = 3.0 * wq
                phi = eps * (1.0 - np.exp(-s)) * np.sin(s)
                dphi = eps * (np.exp(-s) * np.sin(s) + (1.0 - np.exp(-s)) * np.cos(s))
                pts = s[:, None] * dvec[None, :] + phi[:, None] * nvec[None, :]
                tang = dvec[None, :] + dphi[:, None] * nvec[None, :]
                speed = np.linalg.norm(tang, axis=1)
                tang /= speed[:, None]
                norms = np.column_stack([-tang[:, 1], tang[:, 0]])
                wts = (ds * speed) * np.exp(-0.5 * np.sum(pts**2, axis=1)) / (2.0 * math.pi)
                edges.append((pts, wts, norms))
            lmin, lmax, tr, _, _ = eval_R_matrix(edges, rho)
            print(f"  Curved S_3 eps={eps:.1f}  | lmin={lmin:+.4e} | lmax={lmax:+.4e} | E[R]={tr:+.4e}")

if __name__ == "__main__":
    test_break_Rc()
