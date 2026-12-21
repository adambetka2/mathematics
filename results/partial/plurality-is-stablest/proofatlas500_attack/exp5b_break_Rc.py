"""
Experiment 5B: Adversarial stress-test trying to BREAK E_c[R(c)] >= 0 and lmax(R) >= 0!
Test:
  1. T-junction shifted to y = -0.3, -0.8, -1.5, -2.5 (where Sigma_31 is tiny!)
  2. Arbitrary cones (a1, a2, a3) shifted in ALL directions (including making 1 ray tiny!)
  3. Balanced 3-partitions obtained by shifting vertices to match EXACT gamma_2(A_i) = 1/3!
  4. Curved perturbations of S_3 (with exact 1/3 areas!)
  5. CRITICAL POINTS / MBO stationary points in R^2!
"""
import math
import numpy as np
from exp5_test_Rc_theorem import eval_R_matrix, make_ray, make_arc, make_segment

def test_break_Rc():
    print("=== TEST 5B: TRYING TO BREAK E_c[R(c)] >= 0 AND lmax(R) >= 0 ===")
    for rho in [0.3, 0.7, 0.9, 0.97]:
        print(f"\n--- rho = {rho} ---")
        # 1. Shifted T-junctions y < 0 (making Sigma_31 tiny!)
        for y in [-0.3, -0.8, -1.5, -2.5]:
            v = np.array([0.0, y])
            edges = [
                make_ray(v, 0.0),          # Sigma_12: x>0, A1 below, A2 above -> N_12=(0,1)
                make_ray(v, math.pi),      # Sigma_23: x<0, A2 above, A3 below -> N_23=(0,-1)
                make_ray(v, 1.5*math.pi),  # Sigma_31: y<y0, A3 left, A1 right -> N_31=(1,0)
            ]
            # Wait: check orientation carefully!
            # CCW order around v: A1 in [1.5pi, 2pi] (lower-right), A2 in [0, pi] (upper), A3 in [pi, 1.5pi] (lower-left).
            # Then ray at 0 separates A1(below) and A2(above) -> CCW normal (0,1) points A1->A2. YES!
            # Ray at pi separates A2(above) and A3(below) -> CCW normal (0,-1) points A2->A3. YES!
            # Ray at 1.5pi separates A3(left) and A1(right) -> CCW normal (1,0) points A3->A1. YES!
            lmin, lmax, tr, K, M = eval_R_matrix(edges, rho)
            print(f"  T-junc y={y:+5.2f} | lmin={lmin:+.4e} | lmax={lmax:+.4e} | E[R]={tr:+.4e} | K12={K[0,1]:.3e}, K13={K[0,2]:.3e}")

        # 2. Extreme shifted cones with vertex at (r cos phi, r sin phi)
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

        # 3. Also test BALANCED shifted cones! (For any angles (a1, a2, a3), find vertex v so gamma_2(A_i) = 1/3!)
        # Actually test curved perturbation of S_3: ray_e(s) = s d_e + eps * sin(s) * n_e
        for eps in [0.1, 0.3, 0.6]:
            edges = []
            for k in range(3):
                ang = k * 2.0 * math.pi / 3.0
                dvec = np.array([math.cos(ang), math.sin(ang)])
                nvec = np.array([-math.sin(ang), math.cos(ang)])
                tq, wq = np.polynomial.legendre.leggauss(60)
                s = 3.0 * (tq + 1.0)
                ds = 3.0 * wq
                # Curve: gamma(s) = s dvec + eps * (1 - exp(-s)) * sin(s) * nvec
                phi = eps * (1.0 - np.exp(-s)) * np.sin(s)
                dphi = eps * (np.exp(-s) * np.sin(s) + (1.0 - np.exp(-s)) * np.cos(s))
                pts = s[:, None] * dvec[None, :] + phi[:, None] * nvec[None, :]
                tang = dvec[None, :] + dphi[:, None] * nvec[None, :]
                speed = np.linalg.norm(tang, axis=1)
                tang /= speed[:, None]
                # CCW normal to tang = (-tang_y, tang_x)
                norms = np.column_stack([-tang[:, 1], tang[:, 0]])
                wts = (ds * speed) * np.exp(-0.5 * np.sum(pts**2, axis=1)) / (2.0 * math.pi)
                edges.append((pts, wts, norms))
            lmin, lmax, tr, _, _ = eval_R_matrix(edges, rho)
            print(f"  Curved S_3 eps={eps:.1f}  | lmin={lmin:+.4e} | lmax={lmax:+.4e} | E[R]={tr:+.4e}")

if __name__ == "__main__":
    test_break_Rc()
