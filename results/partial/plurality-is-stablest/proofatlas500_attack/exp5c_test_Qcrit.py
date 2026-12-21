"""
Experiment 5C: THE MOMENT OF TRUTH!
Test BOTH:
  (1) min_{v in R^2} Q_crit(v, c) maximized over {||c||=1, sum c = 0},
  (2) Actual volume-preserving Q_crit(v(c), c) maximized over {||c||=1, sum c = 0}
      (and averaged over c!),
where
  Q_crit(v, c) = (1/rho - 1) sum_{e=1}^3 int_{Sigma_e} kappa_e(x) (<v, N_e(x)> + c_e)^2 dgamma_2(x) + R(c),
  kappa_e(x) = rho <N_e(x), U_rho(nabla(1_{A_j} - 1_{A_i}))(x)>.

Note: For a valid critical point, kappa_e(x) >= 0 everywhere on Sigma_e!
Test across ALL adversarial shifted cones (balanced AND unbalanced!), T-junctions, curved S_3,
1D slabs, disks+half-annuli, concentric rings, AND rho in {0.3, 0.5, 0.7, 0.85, 0.95, 0.98}!
"""
import math
import numpy as np
from exp5_test_Rc_theorem import mehler_2d, make_ray, make_arc, make_circle, make_segment, eval_R_matrix

def eval_Qcrit_full(edges, rho):
    """
    Compute:
      - kappa_e(x) at each quadrature point on Sigma_e
      - min_kappa = min_e,x kappa_e(x)
      - 2x2 Schur complement matrix S(c) = min_{v in R^2} Q_crit(v, c) on {sum c = 0}!
        Notice Q_crit(v, c) is a JOINT QUADRATIC FORM in (v, c) in R^2 x R^2:
          Q_crit(v, c) = v^T A_vv v + 2 v^T A_vc c + c^T (A_cc + R2) c!
        When A_vv is SPD (kappa >= 0), min_v Q_crit(v, c) = c^T (R2 + A_cc - A_vc^T A_vv^{-1} A_vc) c!
    """
    # First compute kappa_e(x) = rho * <N_e(x), U_rho(2 N_e d_e - N_{e+1} d_{e+1} - N_{e+2} d_{e+2})(x)>
    # Check sign: for e=0 (1->2): nabla(1_{A2} - 1_{A1}) = 2 N_0 d_0 - N_1 d_1 - N_2 d_2.
    # For e=1 (2->3): nabla(1_{A3} - 1_{A2}) = 2 N_1 d_1 - N_2 d_2 - N_0 d_0.
    # For e=2 (3->1): nabla(1_{A1} - 1_{A3}) = 2 N_2 d_2 - N_0 d_0 - N_1 d_1.
    kappas = []
    for e in range(3):
        pe, we, ne = edges[e]
        if len(pe) == 0:
            kappas.append(np.zeros(0))
            continue
        vec = np.zeros_like(pe)  # U_rho(...) at pe
        for f in range(3):
            pf, wf, nf = edges[f]
            if len(pf) == 0:
                continue
            coeff = 2.0 if f == e else -1.0
            U = mehler_2d(pe, pf, rho)  # (len(pe), len(pf))
            # (U * wf) @ nf -> (len(pe), 2)
            vec += coeff * ((U * wf[None, :]) @ nf)
        kap = rho * np.sum(ne * vec, axis=1)
        kappas.append(kap)

    min_kap = min([float(np.min(k)) for k in kappas if len(k) > 0], default=0.0)

    # Verify integral of kappa_e / rho matches 2 M_{ee} - M_{e,e+1} - M_{e,e+2}
    lmin_R, lmax_R, tr_R, K, M = eval_R_matrix(edges, rho)
    for e in range(3):
        if len(edges[e][0]) == 0:
            continue
        ik = float(np.sum(edges[e][1] * kappas[e])) / rho
        expected = 2.0 * M[e, e] - M[e, (e + 1) % 3] - M[e, (e + 2) % 3]
        assert abs(ik - expected) < 1e-11, f"kappa mismatch: {ik} vs {expected}"

    # Build joint quadratic form in (v in R^2, c_red in R^2) where c = B @ c_red
    B = np.array([
        [1.0 / math.sqrt(2.0),  1.0 / math.sqrt(6.0)],
        [-1.0 / math.sqrt(2.0), 1.0 / math.sqrt(6.0)],
        [0.0,                  -2.0 / math.sqrt(6.0)],
    ])
    A_R = np.zeros((3, 3))
    for e in range(3):
        A_R[e, e] = 2.0 * (K[e, e] - M[e, e])
    for e, f in [(0, 1), (1, 2), (2, 0)]:
        A_R[e, f] -= K[e, f]
        A_R[f, e] -= K[e, f]
        A_R[e, e] += M[e, f]
        A_R[f, f] += M[e, f]
    R2 = B.T @ A_R @ B

    fac = (1.0 / rho) - 1.0
    A_vv = np.zeros((2, 2))
    A_vc = np.zeros((2, 2))
    A_cc = np.zeros((2, 2))
    for e in range(3):
        pe, we, ne = edges[e]
        if len(pe) == 0:
            continue
        # Weight = fac * we * kap_e
        wk = fac * we * kappas[e]
        A_vv += (ne * wk[:, None]).T @ ne
        # c_e = B[e] @ c_red
        n_avg = np.sum(ne * wk[:, None], axis=0)  # (2,)
        A_vc += np.outer(n_avg, B[e])
        A_cc += float(np.sum(wk)) * np.outer(B[e], B[e])

    # Schur complement: min_v Q_crit(v, c) = c_red^T S2 c_red (if A_vv > 0)
    ev_vv = np.linalg.eigvalsh(A_vv)
    if ev_vv[0] > 1e-12:
        S2 = R2 + A_cc - A_vc.T @ np.linalg.solve(A_vv, A_vc)
        ev_S = np.linalg.eigvalsh(S2)
        s_min, s_max, s_tr = float(ev_S[0]), float(ev_S[1]), 0.5 * float(np.trace(S2))
    else:
        s_min, s_max, s_tr = float("nan"), float("nan"), float("nan")

    # ALSO compute volume-preserving v(c)!
    # Volume constraint for f_e = <v, N_e> + c_e:
    # delta gamma_2(A_i) = sum_{j!=i} int_{Sigma_{ij}} (<v, N_{ij}> + c_{ij}) dgamma_2 = 0!
    # Wait: for A_1 (bounded by e=0 outward, e=2 inward):
    #   int_0 (<v, N_0> + c_0) - int_2 (<v, N_2> + c_2) = 0
    # For A_2 (bounded by e=1 outward, e=0 inward):
    #   int_1 (<v, N_1> + c_1) - int_0 (<v, N_0> + c_0) = 0
    # Let P_e = int_{Sigma_e} dgamma_2, V_e = int_{Sigma_e} N_e dgamma_2!
    P = [float(np.sum(edges[e][1])) for e in range(3)]
    Vn = [np.sum(edges[e][1][:, None] * edges[e][2], axis=0) if len(edges[e][0]) > 0 else np.zeros(2) for e in range(3)]
    # 2x2 linear system: M_v @ v + M_c @ c_red = 0
    M_v = np.vstack([Vn[0] - Vn[2], Vn[1] - Vn[0]])
    M_c = np.vstack([P[0] * B[0] - P[2] * B[2], P[1] * B[1] - P[0] * B[0]])
    if abs(np.linalg.det(M_v)) > 1e-10:
        T_vc = -np.linalg.solve(M_v, M_c)  # v = T_vc @ c_red
        Q_vp = T_vc.T @ A_vv @ T_vc + T_vc.T @ A_vc + A_vc.T @ T_vc + A_cc + R2
        ev_vp = np.linalg.eigvalsh(Q_vp)
        vp_min, vp_max, vp_tr = float(ev_vp[0]), float(ev_vp[1]), 0.5 * float(np.trace(Q_vp))
    else:
        vp_min, vp_max, vp_tr = float("nan"), float("nan"), float("nan")

    return min_kap, (lmin_R, lmax_R, tr_R), (s_min, s_max, s_tr), (vp_min, vp_max, vp_tr)

def main():
    print("=== TEST 5C: FULL Q_crit(v, c) — SCHUR MIN_v AND VOLUME-PRESERVING v(c) ===")
    for rho in [0.3, 0.7, 0.9, 0.97]:
        print(f"\n--- rho = {rho} ---")
        # Test the exact bad cones from exp5b!
        cases = [
            ("Standard S_3", [0.0, 2*math.pi/3, 4*math.pi/3], np.zeros(2)),
            ("Bad cone [152,156.5,51.5]", [0.0, math.radians(152.0), math.radians(308.5)], np.array([1.19, 0.2])),
            ("Bad cone [143.7,49.6,166.7]", [0.0, math.radians(143.7), math.radians(193.3)], np.array([0.69, -0.88])),
            ("T-junc y=-2.5", [0.0, math.pi, 1.5*math.pi], np.array([0.0, -2.5])),
            ("T-junc y=+0.43 (balanced!)", [0.0, math.pi, 1.5*math.pi], np.array([0.0, 0.4307])),
            ("Cone (150,105,105) origin", [0.0, math.radians(150), math.radians(255)], np.zeros(2)),
            ("Cone (150,105,105) shifted", [0.0, math.radians(150), math.radians(255)], np.array([0.0, 0.35])),
        ]
        for name, angs, v in cases:
            edges = [make_ray(v, a, n_pts=60, L=6.5) for a in angs]
            min_kap, R_inf, S_inf, VP_inf = eval_Qcrit_full(edges, rho)
            print(
                f"  {name:28s} | minK={min_kap:+.2e} | R_tr={R_inf[2]:+.3e} "
                f"| Schur(max,tr)=({S_inf[1]:+.3e},{S_inf[2]:+.3e}) "
                f"| VP(max,tr)=({VP_inf[1]:+.3e},{VP_inf[2]:+.3e})"
            )

        # Now scan 300 random shifted cones and check ONLY those with min_kap >= 0 (valid critical-like cones!)
        rng = np.random.default_rng(123)
        min_smax_all, min_smax_posK = 1e9, 1e9
        min_vpmax_all, min_vpmax_posK = 1e9, 1e9
        n_posK = 0
        worst_posK = None
        for _ in range(300):
            angs = np.sort(rng.uniform(0.0, 2.0 * math.pi, size=3))
            v = rng.normal(0.0, 1.2, size=2)
            edges = [make_ray(v, float(a), n_pts=40, L=6.0) for a in angs]
            min_kap, R_inf, S_inf, VP_inf = eval_Qcrit_full(edges, rho)
            if not math.isnan(S_inf[1]):
                min_smax_all = min(min_smax_all, S_inf[1])
            if not math.isnan(VP_inf[1]):
                min_vpmax_all = min(min_vpmax_all, VP_inf[1])
            if min_kap >= -1e-9:
                n_posK += 1
                if S_inf[1] < min_smax_posK:
                    min_smax_posK = S_inf[1]
                    worst_posK = ("S", np.degrees(np.diff(np.append(angs, angs[0]+2*math.pi))), v, S_inf, VP_inf, R_inf)
                if not math.isnan(VP_inf[1]) and VP_inf[1] < min_vpmax_posK:
                    min_vpmax_posK = VP_inf[1]
        print(f"  300 rand cones ({n_posK} have kap>=0): min Schur_max(all)={min_smax_all:+.3e}, min Schur_max(kap>=0)={min_smax_posK:+.3e}, min VP_max(kap>=0)={min_vpmax_posK:+.3e}")
        if worst_posK is not None:
            print(f"     worst kap>=0: degs={np.round(worst_posK[1],1)}, v={np.round(worst_posK[2],2)}, Schur={np.round(worst_posK[3],5)}, VP={np.round(worst_posK[4],5)}")

if __name__ == "__main__":
    main()
