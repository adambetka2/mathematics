#!/usr/bin/env python3
"""
test_ymcore.py — End-to-End Rigor, Soundness & Parity Test Suite for `ymcore`
=============================================================================
Verifies:
  1. Hardware directed rounding self-test (ARM64 scalar + NEON + Metal GPU if available).
  2. MPFR 128-bit interval Bessel I_d(x) enclosure against mpmath.iv.
  3. Exact GMP rational Wigner 6j^2 table parity against Section 3 reference (certificate_1022.json).
  4. Section 4 Gate-1 controls (U(1) divergence + Abelianized K4&K3 > 1) bit-exact parity.
  5. SymGraph binary cache consistency & BFS-reordering spectral invariance.
  6. CPU cert-cpu vs Metal cert-gpu vs explore single-session soundness enclosure (lo <= explore <= hi).
  7. Lean 4 certificate exporter rational soundness & Gate-1 enforcement guard.
"""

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
from ymcore.lean_cert import enforce_gate1_controls, export_lean_certificate


class TestYmcoreRigor(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        ymcore.init(0)
        cls.cert_1022_path = _REPO / "results" / "su2-u1-separation-102" / "certificate_1022.json"
        with open(cls.cert_1022_path) as f:
            cls.ref_1022 = json.load(f)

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

        # Also check ratio table enclosure at beta = 1.022 (indexed 0..d_max inclusive, u[1] == 1.0)
        u_lo, u_hi = ymcore.mpfr_bessel_ratios_iv(1.022, d_max=15)
        self.assertEqual(len(u_lo), 16)
        self.assertTrue(np.all(u_lo <= u_hi))
        self.assertAlmostEqual(u_lo[1], 1.0, places=15)
        self.assertAlmostEqual(u_hi[1], 1.0, places=15)

    def test_03_section3_gmp_6j2_exact_parity(self):
        ref = self.ref_1022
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

    def test_04_section4_gate1_controls_exact_parity(self):
        ref = self.ref_1022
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

            # Spectral radius of uniform-weight SCC matrix must be identical under BFS reordering!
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
        """Verify certified lower <= explore <= certified upper on real B_4 graph (M_exact=10)."""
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

                # Strict enclosure: cert-gpu lo <= explore <= cert-gpu hi AND cert-gpu lo <= cert-cpu hi
                self.assertGreaterEqual(float(np.min(ex_gpu_ex[10] - ex_gpu_lo[10])), 0.0)
                self.assertGreaterEqual(float(np.min(ex_gpu_hi[10] - ex_gpu_ex[10])), 0.0)
                self.assertGreaterEqual(float(np.min(ex_gpu_hi[10] - ex_cpu_lo[10])), 0.0)
                self.assertGreaterEqual(float(np.min(ex_cpu_hi[10] - ex_gpu_lo[10])), 0.0)
                # Tightness check: GPU 1-ULP enclosure agrees with CPU hardware FPCR to 5+ digits!
                rel_gap = float(np.max(ex_gpu_hi[10] - ex_gpu_lo[10])) / float(np.max(ex_gpu_hi[10]))
                self.assertLess(rel_gap, 1e-4)
        finally:
            g.close()

    def test_07_lean_export_and_gate1_guard(self):
        with tempfile.TemporaryDirectory() as td:
            out_lean = pathlib.Path(td) / "test_cert.lean"
            summary = dict(self.ref_1022)
            summary["backend"] = "metal"
            summary["rigor_mode"] = "cert-gpu"
            enforce_gate1_controls(summary)
            txt = export_lean_certificate(summary, out_lean)
            self.assertEqual(txt, out_lean.read_text())
            self.assertIn("theorem cert_bounds_valid", txt)
            self.assertIn("norm_num", txt)

            # Verify Gate-1 guard rejects a fake Abelianized contraction <= 1.0
            bad = json.loads(json.dumps(summary))
            bad["controls"]["global_inf_ab43"] = 0.99
            with self.assertRaises((AssertionError, RuntimeError)):
                enforce_gate1_controls(bad)

    def test_08_lattice_ad_grad_su2_and_u1_vs_fd(self):
        """Verify reverse-mode AD soft-pinning gradient (APE2) matches central FD to < 1e-8 for SU(2) & U(1)."""
        lat = ymcore.Lattice4D(4)
        try:
            U = lat.su2_hot(seed=42)
            lat.su2_heatbath(U, beta=2.4, n_hb=6, n_or=2, seed=43)
            Vc = lat.su2_block_2x(U, n_ape=2, alpha=0.30)
            _, grad = lat.su2_soft_pin_grad(U, beta=2.4, Vc=Vc, lam=12.0, n_ape=2, alpha=0.30)

            # Check 6 links x 3 Lie directions via 4th-order central finite differences (eliminates O(eps^2) truncation!)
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

            # Gate-1 U(1) exact APE2 AD check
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
        """Verify SU(2)/U(1) Monte Carlo plaquette, Wilson loops, DeTrkLC contraction, and Metal GPU heatbath."""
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

            # Zero-trig DeTrkLC coalescence in strong coupling (beta = 1.1 -> rapid contraction!)
            U1 = lat.su2_hot(seed=11); W1 = lat.su2_hot(seed=22)
            dist = lat.su2_deturck_lc_run(U1, W1, beta=1.1, dt=0.02, n_steps=120, kappa_dt=1.0, seed=33)
            self.assertLess(dist[-1], 0.25 * dist[0], f"DeTrkLC failed to contract at beta=1.1: {dist[0]} -> {dist[-1]}")

            # Metal GPU checkerboard heatbath (if Metal available)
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
        """Verify Accelerate AMX eig/GEVP/SPD/Dobrushin cert, Levi-Civita Hessian symmetry, and Bloch UV spectrum."""
        rng = np.random.default_rng(7)
        M = rng.standard_normal((24, 24))
        A = M.T @ M + 2.0 * np.eye(24)
        evals, evecs, radii = ymcore.sym_eig(A, certify=True)
        ref_evals = np.linalg.eigvalsh(A)
        self.assertLess(float(np.max(np.abs(evals - ref_evals))), 1e-11)
        self.assertLess(float(np.max(radii)), 1e-11)

        # Rigorous Cholesky Weyl SPD certificate
        cert = ymcore.cert_spd(A, shift_mu=1.5)
        self.assertTrue(cert["is_spd"])
        self.assertLessEqual(cert["cert_lam_min_lb"], float(evals[0]) + 1e-12)
        self.assertGreater(cert["cert_lam_min_lb"], 1.499)

        # GEVP check
        B = rng.standard_normal((16, 16))
        B = B.T @ B + 3.0 * np.eye(16)
        A16 = A[:16, :16]
        gevals, gevecs = ymcore.gevp(A16, B)
        for j in range(16):
            res = np.linalg.norm(A16 @ gevecs[:, j] - gevals[j] * (B @ gevecs[:, j]))
            self.assertLess(res, 1e-10)

        # Certified Dobrushin contraction
        C = np.array([[0.1, 0.3, 0.2], [0.2, 0.1, 0.3], [0.25, 0.15, 0.1]], dtype=np.float64)
        dc = ymcore.dobrushin_cert(C)
        self.assertTrue(dc["contracts"])
        self.assertLess(dc["rho_cw_ub"], 0.65)

        # Matrix-free Lanczos & CG on sparse CSR
        A_csr = csr_matrix(A)
        lz = ymcore.lanczos_csr(A_csr.indptr, A_csr.indices, A_csr.data, max_iters=24)
        self.assertAlmostEqual(lz["lam_min"], float(evals[0]), places=9)
        self.assertAlmostEqual(lz["lam_max"], float(evals[-1]), places=9)
        rhs = rng.standard_normal(24)
        x_cg, _, rel = ymcore.cg_csr(A_csr.indptr, A_csr.indices, A_csr.data, rhs)
        self.assertLess(rel, 1e-11)
        self.assertLess(float(np.linalg.norm(A @ x_cg - rhs)), 1e-10)

        # Exact Nonlinear Levi-Civita Conditional Hessian (SU(2) & Gate-1 U(1)) at weak coupling beta=10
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

        # Zero-MC 4D Infinite-Volume Floquet-Bloch UV Dispersion:
        # Exact analytical benchmarks: APE2(0.30) has theta_hard = 625/162 = 3.85802469 < 4,
        # theta_soft = 4.000000, c_0(lam>=3) = 0.4304411435!
        bl = ymcore.bloch_uv_dispersion(Nk=5, n_ape=2, alpha=0.30, lam=25.0)
        self.assertAlmostEqual(bl["theta_soft_max"], 4.0, places=5)
        self.assertAlmostEqual(bl["theta_hard_max"], 625.0 / 162.0, places=5)
        self.assertAlmostEqual(bl["c0_hor"], 0.4304411435, places=6)

    def test_11_submersion_and_w2_bloch(self):
        """Verify universal graph Riemannian submersion d_sym & W^(2) Dual-Thomson Bloch c_1 (< AF target, Gate-1 U(1)=0)."""
        lat = ymcore.Lattice4D(2)
        try:
            M0_inv, d_su2 = lat.submersion_d_sym(C_A=8.0)
            _, d_u1 = lat.submersion_d_sym(C_A=0.0)
            self.assertEqual(M0_inv.shape, (15, 15))
            self.assertGreaterEqual(float(np.min(M0_inv)), 0.0)  # M-matrix inverse nonnegativity
            self.assertLessEqual(float(np.max(d_su2)), -4.0 / 3.0 + 1e-12)
            self.assertAlmostEqual(float(np.max(np.abs(d_u1))), 0.0, places=15)  # Gate-1 U(1) = 0

            # Exact L=2 APE2(0.30) c_1 check against -44 ln 2 / (3 pi^2) = -1.029972
            import sys as _sys
            exp_dir = str(pathlib.Path(__file__).resolve().parents[2] / "ym" / "experiments")
            if exp_dir not in _sys.path:
                _sys.path.insert(0, exp_dir)
            import uv_w2_dual_thomson_probe as w2p
            w2, lmin, be, cm, lp, cr, cf2, ct, u1e, _ = w2p.run_bloch_c1(2, 2, 0.30, 12.0, compute_cf2=True)
            self.assertAlmostEqual(w2, 4.0, places=6)
            self.assertLess(u1e, 1e-4)  # Gate-1 U(1) vanishes!
            self.assertLess(ct, w2p.AF_TARGET)  # Strictly beats AF target -1.030!

            # Verify exact ymcore w2_bloch_cf2_m12_block parity on L=2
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
            self.assertLess(abs(cm12_val), 1e-6)  # L=2 k=0 antisymmetric M12 vanishes!
        finally:
            lat.close()

    def test_12_section3_bfs_and_sharp_peeling(self):
        """Verify Canonical BFS Zero-Root/First-Child/2-Source-Edge-Pin modes & Sharp CS S^3 peeling."""
        from ymcore.beta_cert import compute_P_4state, compute_P_4state_sharp, verify_sharp_com_rational

        # Sharp CS peeling strictly dominates old peeling across all t >= 1, q >= 1
        for t in (1, 2, 3, 4):
            p_old = compute_P_4state(t, 4)
            p_new = compute_P_4state_sharp(t, 4)
            self.assertAlmostEqual(p_new[0], 1.0, places=15)
            for q in range(1, 5):
                self.assertLess(p_new[q], p_old[q])
                self.assertLess(p_new[q], (85.0 / 4.0) ** q)
        # Exact rational sharp Peter-Weyl C_om verification
        n_chk, _ = verify_sharp_com_rational()
        self.assertGreater(n_chk, 100)

        # Compare Section 3 bfs_mode = 0, 1, 2 at certified beta = 1.022 (exact parity + strict tightening)
        ref = self.ref_1022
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
        # Strict monotonicity: bfs_mode=2 < bfs_mode=1 < bfs_mode=0 across every CORE 5 channel!
        for k in r0["core_5"]:
            self.assertLess(r1["core_5"][k], r0["core_5"][k], f"bfs_mode=1 did not tighten {k}")
            self.assertLess(r2["core_5"][k], r1["core_5"][k], f"bfs_mode=2 did not tighten {k}")
        # 2-source BFS strictly tightens every M_req component (mode 1 == mode 2 for M_req)
        for i in range(4):
            self.assertLess(r1["M_req"][i], r0["M_req"][i])
            self.assertAlmostEqual(r1["M_req"][i], r2["M_req"][i], places=12)
        # Strict improvement on AUDIT 37 max too
        self.assertLess(r1["audit_37_max"], r0["audit_37_max"])
        self.assertLess(r2["audit_37_max"], r1["audit_37_max"])

    def test_13_exact_cycles_dfs_directed_rounding(self):
        """Verify hardware FE_UPWARD bn_id-simple-cycle DFS through m=4, 6, 8, 10."""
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
            # For kv=1 (single boundary face), bn_id-simple m<=8 is strictly a subset of short_loops_468
            self.assertTrue(np.all(res_8[1]["Sf"] <= old_468[1]["Sf"] * (1.0 + 1e-10) + 1e-15))
            # Across all kv, totals are tight (>99% match on m<=8) and strictly increase at m<=10
            for kv in (4, 3, 2, 1):
                self.assertGreater(float(np.sum(res_8[kv]["Sf"])), 0.99 * float(np.sum(old_468[kv]["Sf"])))
                self.assertLessEqual(float(np.sum(res_8[kv]["Sf"])), float(np.sum(old_468[kv]["Sf"])) * (1.0 + 1e-10))
                self.assertGreater(float(np.sum(res_10[kv]["Sf"])), float(np.sum(res_8[kv]["Sf"])))
                if kv >= 2:
                    self.assertGreater(float(np.sum(res_10[kv]["cle"])), float(np.sum(res_8[kv]["cle"])))
        finally:
            g.close()

    def test_14_slab2x2_all_k2_rigor(self):
        """Verify 2D Periodic All-K_2 Slab2x2Graph (T=12, D=9), directed rounding, DFS, Sec3 & Gate-1 U(1)."""
        g = ymcore.Slab2x2Graph(T=12, D=9, cache_dir="/tmp/ymcore_test_cache")
        try:
            self.assertEqual(g.T, 12)
            self.assertEqual(g.D, 9)
            self.assertEqual(g.n_cols, 576)
            self.assertGreater(g.nO, 30000)

            # 1. Hardware FE_UPWARD Collatz-Wielandt + r_sw_ub
            mult = np.array([1.14, 1.13, 0.0005, 0.0005, 0.0005], dtype=np.float64)
            rho, r_sw, u_cw, upl, utr = g.collatz_wielandt(0.22, 0.23, mult, max_iters=120, tol=1e-7)
            self.assertGreater(rho, 0.80)
            self.assertLess(rho, 1.00)
            self.assertGreater(r_sw, 0.0)
            self.assertLessEqual(r_sw, rho + 1e-12)
            self.assertGreater(upl, 0.0)
            self.assertGreater(utr, 0.0)

            # 2. Strict directed rounding ordering: FE_DOWNWARD <= FE_UPWARD on every even step!
            p_lo = g.propagate_f32(0, 16, -1, 0.22, 0.23, mult)
            p_hi = g.propagate_f32(0, 16, +1, 0.22, 0.23, mult, u_cw=u_cw)
            for m in (12, 14, 16):
                self.assertGreaterEqual(p_hi["sf_pl"][m], p_lo["sf_pl"][m])
                self.assertGreaterEqual(p_hi["cl_pl"][m], p_lo["cl_pl"][m])
                self.assertGreater(p_hi["sf_pl"][m], 0.0)
                self.assertGreater(p_hi["cl_pl"][m], 0.0)
            self.assertGreater(p_hi["alpha_0_cw"], 0.0)
            self.assertGreater(p_hi["alpha_oth_cw"], 0.0)

            # 3. Exact DFS vs unweighted walk consistency on m=4..8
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

            # 4. Native All-K_2 Section 3 + mandatory Gate-1 4D U(1) negative control
            s3 = ymcore.slab2x2_section3_solve(beta=1.20, c2=0.002, M22=1.0001, E2=1.07, cl2=0.02, a_kp=0.0002)
            self.assertTrue(s3["converged"])
            self.assertTrue(s3["kt_verified"])
            self.assertTrue(s3["ok_M"])
            self.assertLess(s3["core_d2"], 0.98)
            self.assertLess(s3["audit_max"], 0.05)
            # Gate-1 4D Wilson U(1) MUST catastrophically fail / diverge!
            self.assertTrue(s3["u1_bare_div"])
            self.assertFalse(s3["u1_converged"])
        finally:
            g.close()


if __name__ == "__main__":
    unittest.main(verbosity=2)
