#!/usr/bin/env python3

import json
import math
import pathlib
import sys
import tempfile
import unittest

import numpy as np
from scipy.sparse import csr_matrix

_ROOT = pathlib.Path(__file__).resolve().parents[1]
_REPO = _ROOT.parent
sys.path.insert(0, str(_ROOT / "python"))

import ymcore
from ymcore.beta_cert import check_controls, read_tables, write_lean, write_tables

REFERENCE = {
    "beta": 1.022,
    "credits": [1.122, 1.073, 0.391],
    "M_used": [1.0072, 1.0072, 1.044, 1.0155],
    "M_req": [1.0068495048924988, 1.0068495048924988, 1.0429146612199176, 1.0149604728624249],
    "a_kp": 0.0002,
    "dmax": 11,
    "E": {"E4": 1.0186120075541036, "E3": 1.0370227643681145, "E2": 1.0768506362847867},
    "cl": {"cl4": 0.01711718373961125, "cl3": 0.032205892484098296, "cl2": 0.18363210538545366},
    "rho_tail": 0.9426372207749024,
    "max_rat": 0.9991974806517583,
    "std4_ub_exact_6j2": 8.415088847653802,
    "core_max": 0.9949357077216501,
    "audit_37_max": 0.9921762567051721,
    "audit_37_worst": ["k4_d3t_d3", 0.9921762567051721],
    "controls": {
        "u1": {"0.85": {"diverged": True}, "1.02": {"diverged": True}},
        "exact_su2_bare": [0.30916109033431155, 0.7316666335298532, 0.809980120306479],
        "abelian_k4_k3": [0.8321557213931443, 1.5635146322255458, 1.625164282647915],
        "global_inf_ab43": 1.0459063925824599,
    },
}


class TestYmcoreRigor(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        ymcore.init(0)
        cls.reference = REFERENCE

    def test_01_hardware_directed_rounding(self):
        st = ymcore.self_test()
        self.assertTrue(st["cpu_ok"])
        self.assertTrue(st["neon_ok"])
        self.assertGreaterEqual(st["pcore_threads"], 1)
        if st["metal_available"]:
            self.assertTrue(st["metal_ok"], "Metal GPU FTZ-safe directed rounding self-test failed")

    def test_02_mpfr_interval_bessel_vs_mpmath(self):
        import mpmath as mp
        mp.iv.dps = 30
        for d in (1, 2, 3, 4, 11):
            for x0, x1 in ((0.0, 0.01), (1.022, 1.022), (4.088, 4.090), (5.11, 5.11)):
                lo, hi = ymcore.mpfr_besseli_iv(d, x0, x1, prec_bits=128, m_terms=48)
                ref_lo = float(mp.besseli(d, mp.mpf(str(x0))))
                ref_hi = float(mp.besseli(d, mp.mpf(str(x1))))
                self.assertLessEqual(lo, ref_lo * (1.0 + 1e-14) + 1e-300)
                self.assertGreaterEqual(hi, ref_hi * (1.0 - 1e-14))
                self.assertLessEqual(lo, hi)

        u_lo, u_hi = ymcore.mpfr_bessel_ratios_iv(1.022, d_max=15)
        self.assertEqual(len(u_lo), 16)
        self.assertTrue(np.all(u_lo <= u_hi))
        self.assertAlmostEqual(u_lo[1], 1.0, places=15)
        self.assertAlmostEqual(u_hi[1], 1.0, places=15)

    def test_03_section3_gmp_6j2_exact_parity(self):
        ref = self.reference
        s3 = ymcore.section3_solve(
            beta=ref["beta"],
            M_tup=tuple(ref["M_used"]),
            c_tup=tuple(ref["credits"]),
            E_tup=(ref["E"]["E4"], ref["E"]["E3"], ref["E"]["E2"]),
            cl_tup=(ref["cl"]["cl4"], ref["cl"]["cl3"], ref["cl"]["cl2"]),
            max_eta={0: 0, 1: 0, 2: 0, 3: 1, 4: 1, 5: 2, 6: 3, 7: 3, 8: 4, 9: 5},
            a_kp=ref["a_kp"],
            dmax=ref["dmax"],
            dmax_v=13,
            use_exact_k4_std=True,
            full_audit=True,
            exact_gmp_6j=True,
        )
        self.assertTrue(s3["converged"])
        self.assertTrue(s3["kt_verified"])
        self.assertTrue(s3["ok_M"])
        self.assertAlmostEqual(s3["std4_ub"], ref["std4_ub_exact_6j2"], places=5)
        self.assertAlmostEqual(s3["core_max"], ref["core_max"], places=6)
        self.assertAlmostEqual(s3["audit_37_max"], ref["audit_37_max"], places=6)
        self.assertEqual(s3["audit_37_worst"][0], ref["audit_37_worst"][0])
        for a, b in zip(s3["M_req"], ref["M_req"]):
            self.assertAlmostEqual(a, b, places=6)

    def test_04_section4_controls_exact_parity(self):
        ref = self.reference
        ctrl = ymcore.section4_controls(ref["beta"], tuple(ref["credits"]))
        for k, v in ctrl["u1"].items():
            self.assertTrue(v["diverged"], f"U(1) failed to diverge at beta={k}")
        self.assertAlmostEqual(ctrl["global_inf_ab43"], ref["controls"]["global_inf_ab43"], places=12)
        for a, b in zip(ctrl["exact_su2_bare"], ref["controls"]["exact_su2_bare"]):
            self.assertAlmostEqual(a, b, places=12)
        for a, b in zip(ctrl["abelian_k4_k3"], ref["controls"]["abelian_k4_k3"]):
            self.assertAlmostEqual(a, b, places=12)

    def test_05_symgraph_cache_and_bfs_spectral_invariance(self):
        cache_dir = str(_REPO / ".scratch" / "ymcore_cache")
        g_bfs = ymcore.SymGraph.hypercube_no8(4, 7, cache_dir=cache_dir, reorder_bfs=True)
        g_raw = ymcore.SymGraph.hypercube_no8(4, 7, cache_dir=None, reorder_bfs=False)
        try:
            self.assertEqual(g_bfs.nE, 2304)
            self.assertEqual(g_bfs.n_orb5, 25642)
            self.assertEqual(g_bfs.n_orb7, 1557292)
            self.assertEqual(g_bfs.nnz7, 12017969)
            self.assertEqual(g_bfs.coset_block_size, 8)
            self.assertEqual(g_raw.n_orb7, g_bfs.n_orb7)
            self.assertEqual(g_raw.nnz7, g_bfs.nnz7)
            self.assertEqual(g_raw.n_scc7, g_bfs.n_scc7)

            def scc_rho(g):
                w = np.full(g.nnz_scc7, 0.1, dtype=np.float64)
                M = csr_matrix((w, (g.c_scc7, g.r_scc7)), shape=(g.n_scc7, g.n_scc7)).tocsr()
                rho, _ = ymcore.collatz_wielandt(M.indptr, M.indices, M.data, warmup_iters=30, max_iters=15)
                return rho

            rho_bfs = scc_rho(g_bfs)
            rho_raw = scc_rho(g_raw)
            self.assertAlmostEqual(rho_bfs, rho_raw, places=5)
        finally:
            g_bfs.close()
            g_raw.close()

    def test_06_spmm_soundness_enclosure_cpu_and_metal(self):
        cache_dir = str(_REPO / ".scratch" / "ymcore_cache")
        g = ymcore.SymGraph.hypercube_no8(4, 7, cache_dir=cache_dir, reorder_bfs=True)
        try:
            q_dat = np.full(g.nnz7, 0.12, dtype=np.float64)
            lw = g.lift_srat * (0.12 ** 2)
            w_e = np.full(g.nE, 0.12, dtype=np.float64)
            sw_b = np.full(g.nE, 0.25, dtype=np.float64)

            tx_cpu = ymcore.TransferEngine(g, backend="cpu")
            ex_cpu_lo, X0_cl, X1_cl, _, _ = tx_cpu.propagate_192(10, -1, "cert-cpu", q_dat, lw, w_e, sw_b)
            ex_cpu_hi, X0_ch, X1_ch, _, _ = tx_cpu.propagate_192(10, +1, "cert-cpu", q_dat, lw, w_e, sw_b)
            tx_cpu.close()

            self.assertGreaterEqual(float(np.min(ex_cpu_hi[10] - ex_cpu_lo[10])), 0.0)
            self.assertGreater(float(np.max(ex_cpu_hi[10])), 0.0)
            self.assertGreaterEqual(float(np.min(X0_ch - X0_cl)), 0.0)
            self.assertGreaterEqual(float(np.min(X1_ch - X1_cl)), 0.0)

            st = ymcore.self_test()
            if st["metal_available"] and st["metal_ok"]:
                tx_gpu = ymcore.TransferEngine(g, backend="metal")
                ex_gpu_lo, X0_gl, X1_gl, _, _ = tx_gpu.propagate_192(10, -1, "cert-gpu", q_dat, lw, w_e, sw_b)
                ex_gpu_ex, _, _, _, _         = tx_gpu.propagate_192(10, +1, "explore",  q_dat, lw, w_e, sw_b)
                ex_gpu_hi, X0_gh, X1_gh, _, _ = tx_gpu.propagate_192(10, +1, "cert-gpu", q_dat, lw, w_e, sw_b)
                tx_gpu.close()

                self.assertGreaterEqual(float(np.min(ex_gpu_ex[10] - ex_gpu_lo[10])), 0.0)
                self.assertGreaterEqual(float(np.min(ex_gpu_hi[10] - ex_gpu_ex[10])), 0.0)
                self.assertGreaterEqual(float(np.min(ex_gpu_hi[10] - ex_cpu_lo[10])), 0.0)
                self.assertGreaterEqual(float(np.min(ex_cpu_hi[10] - ex_gpu_lo[10])), 0.0)
                rel_gap = float(np.max(ex_gpu_hi[10] - ex_gpu_lo[10])) / float(np.max(ex_gpu_hi[10]))
                self.assertLess(rel_gap, 1e-4)
        finally:
            g.close()

    def test_07_lean_export_and_controls(self):
        with tempfile.TemporaryDirectory() as td:
            out_lean = pathlib.Path(td) / "Bounds.lean"
            txt = write_lean(self.reference, "Bounds", out_lean)
            self.assertEqual(txt, out_lean.read_text())
            self.assertIn("def beta : ℚ := (511 / 500 : ℚ)", txt)
            self.assertIn("theorem checked", txt)

            bad = json.loads(json.dumps(self.reference))
            bad["controls"]["global_inf_ab43"] = 0.99
            with self.assertRaises(AssertionError):
                check_controls(bad)

        tables = {"MU2": {"1,1,2": 0.5, "2,2,3": 0.25}, "MU2_2ND": {"1,2": 0.125}, "MU1": {"2,1": 0.75}}
        self.assertEqual(write_tables(read_tables(tables)), tables)

    def test_08_lattice_ad_grad_su2_and_u1_vs_fd(self):
        lat = ymcore.Lattice4D(4)
        try:
            U = lat.su2_hot(seed=42)
            lat.su2_heatbath(U, beta=2.4, n_hb=6, n_or=2, seed=43)
            Vc = lat.su2_block_2x(U, n_ape=2, alpha=0.30)
            _, grad = lat.su2_soft_pin_grad(U, beta=2.4, Vc=Vc, lam=12.0, n_ape=2, alpha=0.30)

            eps = 1e-4
            max_err = 0.0
            for e in (0, 5, 17, 63, 128, 311):
                for a in range(3):
                    def eval_shift(h):
                        Us = U.copy()
                        ca, sa = math.cos(h), math.sin(h)
                        qa, qb, qc, qd = U[e]
                        p = [ca, 0.0, 0.0, 0.0]; p[a + 1] = sa
                        Us[e] = np.array([
                            qa*p[0] - qb*p[1] - qc*p[2] - qd*p[3],
                            qa*p[1] + qb*p[0] + qc*p[3] - qd*p[2],
                            qa*p[2] - qb*p[3] + qc*p[0] + qd*p[1],
                            qa*p[3] + qb*p[2] - qc*p[1] + qd*p[0],
                        ])
                        val, _ = lat.su2_soft_pin_grad(Us, beta=2.4, Vc=Vc, lam=12.0, n_ape=2, alpha=0.30)
                        return val
                    fd = (-eval_shift(2*eps) + 8*eval_shift(eps) - 8*eval_shift(-eps) + eval_shift(-2*eps)) / (12.0 * eps)
                    max_err = max(max_err, abs(fd - grad[e, a]))
            self.assertLess(max_err, 1e-8, f"SU(2) APE2 AD grad mismatch: {max_err}")

            th = lat.u1_hot(seed=77)
            lat.u1_metropolis(th, beta=1.2, n_sweeps=6, n_or=2, seed=78)
            thc = lat.u1_block_2x(th, n_ape=2, alpha=0.30)
            _, g_u1 = lat.u1_soft_pin_grad(th, beta=1.2, thc=thc, lam=12.0, n_ape=2, alpha=0.30)
            max_err_u1 = 0.0
            for e in (0, 7, 33, 99, 255):
                def eval_u1(h):
                    ts = th.copy(); ts[e] += h
                    val, _ = lat.u1_soft_pin_grad(ts, beta=1.2, thc=thc, lam=12.0, n_ape=2, alpha=0.30)
                    return val
                fd = (-eval_u1(2*eps) + 8*eval_u1(eps) - 8*eval_u1(-eps) + eval_u1(-2*eps)) / (12.0 * eps)
                max_err_u1 = max(max_err_u1, abs(fd - g_u1[e]))
            self.assertLess(max_err_u1, 1e-8, f"U(1) APE2 AD grad mismatch: {max_err_u1}")
        finally:
            lat.close()

    def test_09_lattice_mc_deturck_observables_and_metal(self):
        lat = ymcore.Lattice4D(4)
        try:
            U = lat.su2_cold()
            ap = lat.su2_heatbath(U, beta=2.3, n_hb=20, n_or=2, seed=101, use_metal=False)
            self.assertGreater(ap, 0.55)
            self.assertLess(ap, 0.70)
            obs = lat.su2_observables(U)
            self.assertAlmostEqual(obs["avg_plaq"], ap, places=12)
            wl = lat.su2_wilson_loops(U, [(1, 1), (1, 2), (2, 2)])
            self.assertAlmostEqual(wl[(1, 1)], ap, places=12)
            self.assertGreater(wl[(1, 1)], wl[(1, 2)])
            self.assertGreater(wl[(1, 2)], wl[(2, 2)])

            U1 = lat.su2_hot(seed=11); W1 = lat.su2_hot(seed=22)
            dist = lat.su2_deturck_lc_run(U1, W1, beta=1.1, dt=0.02, n_steps=120, kappa_dt=1.0, seed=33)
            self.assertLess(dist[-1], 0.25 * dist[0], f"DeTrkLC failed to contract at beta=1.1: {dist[0]} -> {dist[-1]}")

            if ymcore.self_test()["metal_available"]:
                lat8 = ymcore.Lattice4D(8)
                try:
                    Um = lat8.su2_cold()
                    ap_m = lat8.su2_heatbath(Um, beta=2.3, n_hb=15, n_or=2, seed=202, use_metal=True)
                    self.assertGreater(ap_m, 0.55)
                    self.assertLess(ap_m, 0.68)
                finally:
                    lat8.close()
        finally:
            lat.close()

    def test_10_spectral_accelerate_cert_hessian_and_bloch(self):
        rng = np.random.default_rng(7)
        M = rng.standard_normal((24, 24))
        A = M.T @ M + 2.0 * np.eye(24)
        evals, evecs, radii = ymcore.sym_eig(A, certify=True)
        ref_evals = np.linalg.eigvalsh(A)
        self.assertLess(float(np.max(np.abs(evals - ref_evals))), 1e-11)
        self.assertLess(float(np.max(radii)), 1e-11)

        cert = ymcore.cert_spd(A, shift_mu=1.5)
        self.assertTrue(cert["is_spd"])
        self.assertLessEqual(cert["cert_lam_min_lb"], float(evals[0]) + 1e-12)
        self.assertGreater(cert["cert_lam_min_lb"], 1.499)

        B = rng.standard_normal((16, 16))
        B = B.T @ B + 3.0 * np.eye(16)
        A16 = A[:16, :16]
        gevals, gevecs = ymcore.gevp(A16, B)
        for j in range(16):
            res = np.linalg.norm(A16 @ gevecs[:, j] - gevals[j] * (B @ gevecs[:, j]))
            self.assertLess(res, 1e-10)

        C = np.array([[0.1, 0.3, 0.2], [0.2, 0.1, 0.3], [0.25, 0.15, 0.1]], dtype=np.float64)
        dc = ymcore.dobrushin_cert(C)
        self.assertTrue(dc["contracts"])
        self.assertLess(dc["rho_cw_ub"], 0.65)

        A_csr = csr_matrix(A)
        lz = ymcore.lanczos_csr(A_csr.indptr, A_csr.indices, A_csr.data, max_iters=24)
        self.assertAlmostEqual(lz["lam_min"], float(evals[0]), places=9)
        self.assertAlmostEqual(lz["lam_max"], float(evals[-1]), places=9)
        rhs = rng.standard_normal(24)
        x_cg, _, rel = ymcore.cg_csr(A_csr.indptr, A_csr.indices, A_csr.data, rhs)
        self.assertLess(rel, 1e-11)
        self.assertLess(float(np.linalg.norm(A @ x_cg - rhs)), 1e-10)

        lat = ymcore.Lattice4D(4)
        try:
            U = lat.su2_cold()
            lat.su2_heatbath(U, beta=10.0, n_hb=12, n_or=2, seed=505)
            Vc = lat.su2_block_2x(U, n_ape=2, alpha=0.30)
            h_su2 = lat.su2_cond_hessian(U, Vc, beta=10.0, lam=250.0, n_ape=2, alpha=0.30,
                                         lanczos_iters=45, compute_theta=True, seed=506)
            self.assertLess(h_su2["sym_err"], 1e-8, f"Levi-Civita Hessian asymmetry: {h_su2['sym_err']}")
            self.assertTrue(h_su2["strictly_convex"])
            self.assertGreater(h_su2["lam_min_hor"], 0.6)
            self.assertGreater(h_su2["theta_be"], 3.5)
            self.assertLess(h_su2["theta_be"], 8.5)

            th = lat.u1_cold()
            lat.u1_metropolis(th, beta=10.0, n_sweeps=12, n_or=2, seed=507)
            thc = lat.u1_block_2x(th, n_ape=2, alpha=0.30)
            h_u1 = lat.u1_cond_hessian(th, thc, beta=10.0, lam=250.0, n_ape=2, alpha=0.30,
                                       lanczos_iters=45, compute_theta=False, seed=508)
            self.assertLess(h_u1["sym_err"], 1e-8)
            self.assertTrue(h_u1["strictly_convex"])
        finally:
            lat.close()

        bl = ymcore.bloch_uv_dispersion(Nk=5, n_ape=2, alpha=0.30, lam=25.0)
        self.assertAlmostEqual(bl["theta_soft_max"], 4.0, places=5)
        self.assertAlmostEqual(bl["theta_hard_max"], 625.0 / 162.0, places=5)
        self.assertAlmostEqual(bl["c0_hor"], 0.4304411435, places=6)

    def test_11_submersion_and_w2_bloch(self):
        lat = ymcore.Lattice4D(2)
        try:
            M0_inv, d_su2 = lat.submersion_d_sym(C_A=8.0)
            _, d_u1 = lat.submersion_d_sym(C_A=0.0)
            self.assertEqual(M0_inv.shape, (15, 15))
            self.assertGreaterEqual(float(np.min(M0_inv)), 0.0)
            self.assertLessEqual(float(np.max(d_su2)), -4.0 / 3.0 + 1e-12)
            self.assertAlmostEqual(float(np.max(np.abs(d_u1))), 0.0, places=15)

            import sys as _sys
            exp_dir = str(pathlib.Path(__file__).resolve().parents[2] / "experiments")
            if exp_dir not in _sys.path:
                _sys.path.insert(0, exp_dir)
            import dual_thomson as w2p
            w2, lmin, be, cm, lp, cr, cf2, ct, u1e, _ = w2p.run_bloch_c1(2, 2, 0.30, 12.0, compute_cf2=True)
            self.assertAlmostEqual(w2, 4.0, places=6)
            self.assertLess(u1e, 1e-4)
            self.assertLess(ct, w2p.AF_TARGET)

            D0_sc = np.zeros((lat.E, 15))
            idx4 = lambda x0, x1, x2, x3: ((x0 % 2) * 2 + (x1 % 2)) * 4 + (x2 % 2) * 2 + (x3 % 2)
            for s in range(1, lat.V):
                x0, rem = divmod(s, 8); x1, rem = divmod(rem, 4); x2, x3 = divmod(rem, 2)
                for mu, d in enumerate([(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]):
                    dn = idx4(x0 - d[0], x1 - d[1], x2 - d[2], x3 - d[3])
                    D0_sc[s * 4 + mu, s - 1] += 1.0
                    D0_sc[dn * 4 + mu, s - 1] -= 1.0
            B49 = np.linalg.svd(D0_sc, full_matrices=True)[0][:, 15:]
            eps = 1e-5
            gS_p, h_p = lat.w2_bloch_eval_c0(eps * B49.T, 2, 0.30, 25.0)
            H49 = 0.5 * ((-gS_p / eps) @ B49 + ((-gS_p / eps) @ B49).T)
            ev49, Q49 = np.linalg.eigh(H49)
            w49 = Q49 @ ((Q49.T @ (25.0 * (h_p / eps))) / ev49)
            v49 = Q49 @ ((Q49.T @ w49) / ev49)
            cf2_val, cm12_val = lat.w2_bloch_cf2_m12_block(
                M0_inv, ev49, (B49 @ Q49).T.copy(), B49 @ w49, B49 @ v49, 2, 0.30, 25.0
            )
            self.assertGreater(cf2_val, 0.0)
            self.assertLess(cf2_val, 0.02)
            self.assertLess(abs(cm12_val), 1e-6)
        finally:
            lat.close()

    def test_12_section3_bfs_and_sharp_peeling(self):
        from ymcore.beta_cert import compute_P_4state, compute_P_4state_sharp, verify_sharp_com_rational

        for t in (1, 2, 3, 4):
            p_old = compute_P_4state(t, 4)
            p_new = compute_P_4state_sharp(t, 4)
            self.assertAlmostEqual(p_new[0], 1.0, places=15)
            for q in range(1, 5):
                self.assertLess(p_new[q], p_old[q])
                self.assertLess(p_new[q], (85.0 / 4.0) ** q)
        n_chk, _ = verify_sharp_com_rational()
        self.assertGreater(n_chk, 100)

        ref = self.reference
        kw = dict(
            beta=ref["beta"],
            M_tup=tuple(ref["M_used"]),
            c_tup=tuple(ref["credits"]),
            E_tup=(ref["E"]["E4"], ref["E"]["E3"], ref["E"]["E2"]),
            cl_tup=(ref["cl"]["cl4"], ref["cl"]["cl3"], ref["cl"]["cl2"]),
            max_eta={0: 0, 1: 0, 2: 0, 3: 1, 4: 1, 5: 2, 6: 3, 7: 3, 8: 4, 9: 5},
            a_kp=ref["a_kp"],
            dmax=ref["dmax"],
            dmax_v=13,
            use_exact_k4_std=2,
            full_audit=True,
            exact_gmp_6j=True,
        )
        r0 = ymcore.section3_solve(**kw, bfs_mode=0)
        r1 = ymcore.section3_solve(**kw, bfs_mode=1)
        r2 = ymcore.section3_solve(**kw, bfs_mode=2)
        for r in (r0, r1, r2):
            self.assertTrue(r["converged"])
            self.assertTrue(r["kt_verified"])
            self.assertTrue(r["ok_M"])
        for k in r0["core_5"]:
            self.assertLess(r1["core_5"][k], r0["core_5"][k], f"bfs_mode=1 did not tighten {k}")
            self.assertLess(r2["core_5"][k], r1["core_5"][k], f"bfs_mode=2 did not tighten {k}")
        for i in range(4):
            self.assertLess(r1["M_req"][i], r0["M_req"][i])
            self.assertAlmostEqual(r1["M_req"][i], r2["M_req"][i], places=12)
        self.assertLess(r1["audit_37_max"], r0["audit_37_max"])
        self.assertLess(r2["audit_37_max"], r1["audit_37_max"])

    def test_13_exact_cycles_dfs_directed_rounding(self):
        g = ymcore.SymGraph.hypercube_no8(L=4, mem_depth=7, cache_dir="/tmp/ymcore_test_cache", reorder_bfs=True)
        try:
            nE = g.nE
            w_e = np.full(nE, 0.14, dtype=np.float64)
            sw_b = np.array([0.0, 0.0, 0.15, 0.15, 0.15], dtype=np.float64)
            g_no = np.full((5, 5, 5), 1.02, dtype=np.float64)
            g_sw = np.full((5, 5, 5), 1.03, dtype=np.float64)
            Fch_m = np.full((5, 5), 1.05, dtype=np.float64)
            Fch_s = np.full((5, 5), 1.01, dtype=np.float64)
            sw_m = np.full(5, 1.04, dtype=np.float64)
            sw_s = np.full(5, 1.01, dtype=np.float64)
            lam12 = np.array([0.0, 0.0, 0.0, 0.35, 0.42, 0.48], dtype=np.float64)
            lam_r = np.sqrt(lam12)
            _, _, sq4, u3 = ymcore.su2_sq4_u3_tables(1.022, n_th=181, n_al=19)

            old_468 = g.short_loops_468(w_e, sw_b, g_no, g_sw, Fch_m, Fch_s, sw_m, sw_s, lam12, lam_r, sq4, u3)
            res_4, hits_4 = g.exact_cycles_dfs(4, 4, w_e, w_e, sw_b, g_no, g_sw, Fch_m, Fch_s, sw_m, sw_s, lam12, lam_r, sq4, u3)
            res_8, hits_8 = g.exact_cycles_dfs(8, 8, w_e, w_e, sw_b, g_no, g_sw, Fch_m, Fch_s, sw_m, sw_s, lam12, lam_r, sq4, u3)
            res_10, hits_10 = g.exact_cycles_dfs(10, 10, w_e, w_e, sw_b, g_no, g_sw, Fch_m, Fch_s, sw_m, sw_s, lam12, lam_r, sq4, u3)

            self.assertGreater(hits_4, 0)
            self.assertGreater(hits_8, hits_4)
            self.assertGreater(hits_10, hits_8)
            self.assertTrue(np.all(res_8[1]["Sf"] <= old_468[1]["Sf"] * (1.0 + 1e-10) + 1e-15))
            for kv in (4, 3, 2, 1):
                self.assertGreater(float(np.sum(res_8[kv]["Sf"])), 0.99 * float(np.sum(old_468[kv]["Sf"])))
                self.assertLessEqual(float(np.sum(res_8[kv]["Sf"])), float(np.sum(old_468[kv]["Sf"])) * (1.0 + 1e-10))
                self.assertGreater(float(np.sum(res_10[kv]["Sf"])), float(np.sum(res_8[kv]["Sf"])))
                if kv >= 2:
                    self.assertGreater(float(np.sum(res_10[kv]["cle"])), float(np.sum(res_8[kv]["cle"])))
        finally:
            g.close()

    def test_14_slab2x2_all_k2_rigor(self):
        g = ymcore.Slab2x2Graph(T=12, D=9, cache_dir="/tmp/ymcore_test_cache")
        try:
            self.assertEqual(g.T, 12)
            self.assertEqual(g.D, 9)
            self.assertEqual(g.n_cols, 576)
            self.assertGreater(g.nO, 30000)

            mult = np.array([1.14, 1.13, 0.0005, 0.0005, 0.0005], dtype=np.float64)
            rho, r_sw, u_cw, upl, utr = g.collatz_wielandt(0.22, 0.23, mult, max_iters=120, tol=1e-7)
            self.assertGreater(rho, 0.80)
            self.assertLess(rho, 1.00)
            self.assertGreater(r_sw, 0.0)
            self.assertLessEqual(r_sw, rho + 1e-12)
            self.assertGreater(upl, 0.0)
            self.assertGreater(utr, 0.0)

            p_lo = g.propagate_f32(0, 16, -1, 0.22, 0.23, mult)
            p_hi = g.propagate_f32(0, 16, +1, 0.22, 0.23, mult, u_cw=u_cw)
            for m in (12, 14, 16):
                self.assertGreaterEqual(p_hi["sf_pl"][m], p_lo["sf_pl"][m])
                self.assertGreaterEqual(p_hi["cl_pl"][m], p_lo["cl_pl"][m])
                self.assertGreater(p_hi["sf_pl"][m], 0.0)
                self.assertGreater(p_hi["cl_pl"][m], 0.0)
            self.assertGreater(p_hi["alpha_0_cw"], 0.0)
            self.assertGreater(p_hi["alpha_oth_cw"], 0.0)

            _, _, sq4, u3 = ymcore.su2_sq4_u3_tables(1.20, n_th=181, n_al=19)
            dfs = g.exact_cycles_dfs(
                8, 8, 0.28, 0.28, 0.0005, 0.0005,
                [1.01, 1.01], [1.02, 1.02, 1.02],
                [1.01, 1.05, 1.09, 1.14], [1.005, 1.03, 1.06, 1.10],
                1.18, 1.12, [0.62, 0.68], [0.66, 0.72], sq4, u3,
            )
            self.assertGreater(dfs["total_hits"], 40000)
            self.assertGreater(float(np.sum(dfs["Sf"])), 0.0)
            self.assertGreater(float(np.sum(dfs["cle"])), 0.0)

            s3 = ymcore.slab2x2_section3_solve(beta=1.20, c2=0.002, M22=1.0001, E2=1.07, cl2=0.02, a_kp=0.0002)
            self.assertTrue(s3["converged"])
            self.assertTrue(s3["kt_verified"])
            self.assertTrue(s3["ok_M"])
            self.assertLess(s3["core_d2"], 0.98)
            self.assertLess(s3["audit_max"], 0.05)
            self.assertTrue(s3["u1_bare_div"])
            self.assertFalse(s3["u1_converged"])
        finally:
            g.close()


if __name__ == "__main__":
    unittest.main(verbosity=2)
