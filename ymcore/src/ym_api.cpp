#include "ymcore/ym_api.h"
#include "ymcore/ym_pool.hpp"
#include "ymcore/ym_rigor.hpp"
#include "ymcore/ym_symgraph.hpp"
#include "ymcore/ym_transfer.hpp"
#include "ymcore/ym_reptheory.hpp"
#include "ymcore/ym_lattice.hpp"
#include "ymcore/ym_spectral.hpp"
#include "ymcore/ym_slab.hpp"

#include <atomic>
#include <cstring>

extern "C" {

/* ============================================================================
 * 0. Runtime, Thread Pool & Hardware Self-Test
 * ============================================================================ */

int ym_init(int num_threads) {
    ymcore::ThreadPool::instance().configure(num_threads);
    return ymcore::ThreadPool::instance().num_threads();
}

int ym_num_threads(void) {
    return ymcore::ThreadPool::instance().num_threads();
}

int ym_has_metal(void) {
    return ymcore::metal_is_available() ? 1 : 0;
}

int ym_metal_device_name(char *buf, int buf_len) {
    return ymcore::metal_device_name_impl(buf, buf_len);
}

int ym_self_test_directed_rounding(
    double *lo64_out, double *hi64_out,
    float *lo32_out, float *hi32_out,
    int *neon_ok_out, int *metal_ok_out) {

    auto &pool = ymcore::ThreadPool::instance();
    std::atomic<int> any_fail{0};
    std::atomic<int> all_neon{1};
    double lo64 = 0.0, hi64 = 0.0;
    float lo32 = 0.0f, hi32 = 0.0f;

    // Test directed rounding on EVERY thread in the persistent P-core pool!
    pool.run_on_all_threads([&](int tid) {
        double dlo = 0, dhi = 0;
        float flo = 0, fhi = 0;
        int nok = 0;
        int rc = ym_directed_cpu_self_test_worker(&dlo, &dhi, &flo, &fhi, &nok);
        if (tid == 0) { lo64 = dlo; hi64 = dhi; lo32 = flo; hi32 = fhi; }
        if (rc != 0) any_fail.store(rc, std::memory_order_relaxed);
        if (!nok) all_neon.store(0, std::memory_order_relaxed);
    });

    if (lo64_out) *lo64_out = lo64;
    if (hi64_out) *hi64_out = hi64;
    if (lo32_out) *lo32_out = lo32;
    if (hi32_out) *hi32_out = hi32;
    if (neon_ok_out) *neon_ok_out = all_neon.load();
    if (metal_ok_out) *metal_ok_out = ymcore::metal_self_test_rounding() ? 1 : 0;
    return any_fail.load();
}

/* ============================================================================
 * 1. ym_rigor Exports
 * ============================================================================ */

int ym_mpfr_besseli_iv(int d, double x_lo, double x_hi,
                       int prec_bits, int m_terms,
                       double *out_lo, double *out_hi) {
    if (!out_lo || !out_hi) return -1;
    return ymcore::mpfr_besseli_iv_impl(d, x_lo, x_hi, prec_bits, m_terms, *out_lo, *out_hi);
}

int ym_mpfr_bessel_ratios_iv(double beta, int d_max, int prec_bits, int m_terms,
                             double *u_lo_out, double *u_hi_out) {
    return ymcore::mpfr_bessel_ratios_iv_impl(beta, d_max, prec_bits, m_terms, u_lo_out, u_hi_out);
}

int ym_certify_bessel_ratio_poly_iv(
    double beta, int d_spin, int k_pow, double s_max,
    int deg, const double *coeffs,
    int n_sub, int prec_bits, int m_terms,
    double *max_deficit_out) {
    if (!max_deficit_out || !coeffs) return -1;
    return ymcore::certify_bessel_ratio_poly_iv_impl(
        beta, d_spin, k_pow, s_max, deg, coeffs, n_sub, prec_bits, m_terms, *max_deficit_out);
}

int ym_certify_bessel_ratio_poly_batch_iv(
    int n_tasks,
    const double *betas, const int *d_spins, const int *k_pows, const double *s_maxs,
    int deg, const double *coeffs_flat,
    int n_sub, int prec_bits, int m_terms,
    double *deficits_out) {
    if (n_tasks <= 0 || !betas || !d_spins || !k_pows || !s_maxs || !coeffs_flat || !deficits_out) return -1;
    for (int t = 0; t < n_tasks; ++t) {
        int rc = ymcore::certify_bessel_ratio_poly_iv_impl(
            betas[t], d_spins[t], k_pows[t], s_maxs[t],
            deg, coeffs_flat + static_cast<size_t>(t) * (deg + 1),
            n_sub, prec_bits, m_terms, deficits_out[t]);
        if (rc != 0) return rc;
    }
    return 0;
}

int ym_su2_block_max_norms(double beta, int btype, int r1, int r2, double *norms_out_30) {
    if (!norms_out_30) return -1;
    return ymcore::su2_block_max_norms_impl(beta, btype, r1, r2, norms_out_30);
}

int ym_su2_sq4_u3_tables(double beta, int n_th, int n_al, double *sq4_out_15, double *u3_out_10) {
    if (!sq4_out_15 || !u3_out_10) return -1;
    return ymcore::su2_sq4_u3_tables_impl(beta, n_th, n_al, sq4_out_15, u3_out_10);
}

/* ============================================================================
 * 2. ym_symgraph Exports
 * ============================================================================ */

ym_symgraph_t *ym_symgraph_build_hypercube_no8(
    int L, int mem_depth, const char *cache_dir, int reorder_bfs) {
    return ymcore::symgraph_build_hypercube_no8_impl(L, mem_depth, cache_dir, reorder_bfs);
}

int ym_symgraph_get_view(const ym_symgraph_t *g, ym_symgraph_view_t *v) {
    if (!g || !v) return -1;
    std::memset(v, 0, sizeof(*v));
    v->L = g->L;
    v->mem_depth = g->mem_depth;
    v->nE = g->nE;
    v->nG = g->nG;
    v->nG_half = g->nG_half;
    v->n_uniq_ec = g->n_uniq_ec;
    v->n_orb5 = g->n_orb5;
    v->n_orb7 = g->n_orb7;
    v->nnz7 = g->nnz7;
    v->n_scc7 = g->n_scc7;
    v->nnz_scc7 = g->nnz_scc7;
    v->coset_block_size = g->coset_blocks_valid ? 8 : 1;
    v->reordered_bfs = g->reordered_bfs;
    v->loaded_from_cache = g->loaded_from_cache;

    v->csr_indptr = g->csr_indptr.data();
    v->csr_indices = g->csr_indices.data();
    v->csr_ep_base = g->csr_ep_base.data();
    v->csr_hp = g->csr_hp.data();
    v->ord_dst = g->ord_dst.data();

    v->q_rows7 = g->q_rows7.data();
    v->q_cols7 = g->q_cols7.data();
    v->q_se7 = g->q_se7.data();
    v->q_sw7 = g->q_sw7.data();
    v->q_gc7 = g->q_gc7.data();

    v->lift_oi5 = g->lift_oi5.data();
    v->lift_gpre = g->lift_gpre.data();
    v->lift_srat = g->lift_srat.data();
    v->lift_e4 = g->lift_e4.data();
    v->lift_sw1 = g->lift_sw1.data();
    v->lift_e5 = g->lift_e5.data();
    v->lift_sw2 = g->lift_sw2.data();
    v->last_e_orb7 = g->last_e_orb7.data();
    v->last_e_orb7_ecidx = g->last_e_orb7_ecidx.data();
    v->ec_of_row_i32 = g->ec_of_row_i32.data();
    v->e_par7 = g->e_par7.data();

    v->in_scc7 = g->in_scc7.data();
    v->scc_idx7 = g->scc_idx7.data();
    v->edge_ok7 = g->edge_ok7.data();
    v->r_scc7 = g->r_scc7.data();
    v->c_scc7 = g->c_scc7.data();

    v->perms_flat = g->perms_flat.data();
    v->G_e = g->G_e.data();
    v->mul_tab = g->mul_tab.data();
    v->inv_tab = g->inv_tab.data();
    v->g_par = g->g_par.data();
    v->slot192 = g->slot192.data();
    v->G_p0 = g->G_p0.data();
    v->G_p1 = g->G_p1.data();
    v->e_par = g->e_par.data();
    v->uniq_last_e = g->uniq_last_e.data();
    v->e_orb_idx = g->e_orb_idx.data();
    v->e_req_par = g->e_req_par.data();
    v->e_stab_sz = g->e_stab_sz.data();
    v->e_ku = g->e_ku.data();
    v->e_kv = g->e_kv.data();
    v->e_lt = g->e_lt.data();
    v->e_spl = g->e_spl.data();
    v->e_u = g->e_u.data();
    v->e_v = g->e_v.data();
    v->e_bd = g->e_bd.data();
    v->e_b6 = g->e_b6.data();
    v->e_b7 = g->e_b7.data();
    v->e_undir_lid = g->e_undir_lid.data();
    return 0;
}

void ym_symgraph_free(ym_symgraph_t *g) {
    delete g;
}

int ym_symgraph_short_loops_468(
    const ym_symgraph_t *g,
    const double *w_edge50, const double *sw_base_v,
    const double *g_nosw, const double *g_sw,
    const double *Fch_m, const double *Fch_s,
    const double *sw_m_m, const double *sw_m_s,
    const double *lam12_s_k7, const double *lam_raw_6, const double *sq4_tab_15, const double *u3_tab_10,
    ym_short_loop_res_t out_4[4]) {
    if (!g || !out_4) return -1;
    return ymcore::symgraph_short_loops_468_impl(
        g, w_edge50, sw_base_v, g_nosw, g_sw, Fch_m, Fch_s, sw_m_m, sw_m_s,
        lam12_s_k7, lam_raw_6, sq4_tab_15, u3_tab_10, out_4);
}

int ym_symgraph_exact_cycles_dfs(
    const ym_symgraph_t *g,
    int32_t exact_m_max, int32_t exact_indep_max,
    const double *w_edge_hi, const double *w_edge_lo, const double *sw_base_v,
    const double *g_nosw, const double *g_sw,
    const double *Fch_m, const double *Fch_s,
    const double *sw_m_m, const double *sw_m_s,
    const double *lam12_s_k7, const double *lam_raw_6, const double *sq4_tab_15, const double *u3_tab_10,
    ym_short_loop_res_t out_4[4], int64_t *total_hits_out) {
    if (!g || !out_4) return -1;
    return ymcore::symgraph_exact_cycles_dfs_impl(
        g, exact_m_max, exact_indep_max, w_edge_hi, w_edge_lo, sw_base_v,
        g_nosw, g_sw, Fch_m, Fch_s, sw_m_m, sw_m_s,
        lam12_s_k7, lam_raw_6, sq4_tab_15, u3_tab_10, out_4, total_hits_out);
}

/* ============================================================================
 * 3. ym_transfer Exports
 * ============================================================================ */

void ym_cast_f64_to_f32_directed(size_t n, int rmode, const double *src, float *dst) {
    ym_cast_f64_to_f32_directed_range(0, n, rmode, src, dst);
}

void ym_spmm_perm_f32_cpu(
    int32_t n_rows, int32_t K, int32_t st_p, int32_t rmode,
    const int32_t *indptr, const int32_t *indices, const float *data,
    const int16_t *ep_base, const int16_t *perms_flat,
    const uint32_t *active_in, uint32_t *active_out,
    const float *V, float *Vn) {
    ymcore::ThreadPool::instance().parallel_for(n_rows, 4096, [&](int, int64_t r0, int64_t r1) {
        ym_spmm_perm_generic_range_f32(
            static_cast<int32_t>(r0), static_cast<int32_t>(r1),
            K, st_p, rmode, indptr, indices, data, ep_base, perms_flat,
            active_in, active_out, V, Vn);
    });
}

void ym_tail_step_f64_cpu(
    int32_t n_rows, int32_t n_cols, int32_t rmode,
    const int32_t *indptr, const int32_t *indices, const int8_t *hp,
    const double *d, const double *X0, const double *X1,
    double *nX0, double *nX1) {
    ymcore::ThreadPool::instance().parallel_for(n_rows, 8192, [&](int, int64_t r0, int64_t r1) {
        ym_tail_step_range_f64(
            static_cast<int32_t>(r0), static_cast<int32_t>(r1), n_cols, rmode,
            indptr, indices, hp, d, X0, X1, nX0, nX1);
    });
}

int ym_collatz_wielandt_f64(
    int32_t n_rows,
    const int32_t *indptr, const int32_t *indices, const double *data,
    int32_t warmup_iters, int32_t max_iters, double tol,
    int32_t certified_upward,
    double *u_out, double *rho_out) {
    return ymcore::collatz_wielandt_f64_impl(
        n_rows, indptr, indices, data, warmup_iters, max_iters, tol,
        certified_upward, u_out, rho_out);
}

int ym_propagate_tail_f64_session(
    const ym_symgraph_t *g,
    int32_t M_exact, int32_t M_q_end, int32_t rmode,
    const double *q_dat,
    double *X0_inout, double *X1_inout,
    double *by_m_r0_out, double *by_m_r1_out) {
    return ymcore::propagate_tail_f64_session_impl(
        g, M_exact, M_q_end, rmode, q_dat, X0_inout, X1_inout, by_m_r0_out, by_m_r1_out);
}

/* ============================================================================
 * 4. ym_reptheory Exports
 * ============================================================================ */

int64_t ym_wigner6j_count(int dmax) {
    return ymcore::wigner6j_count_impl(dmax);
}

int ym_wigner6j_build(int dmax, int exact_gmp, int32_t *idx_out_6, double *w_lo_out, double *w_hi_out) {
    return ymcore::wigner6j_build_impl(dmax, exact_gmp, idx_out_6, w_lo_out, w_hi_out);
}

int ym_section3_solve(
    double beta, const double M_tup[4], const double c_tup[3],
    const double E_tup[3], const double cl_tup[3], const int32_t max_eta[10],
    double a_kp, double th43, double th32,
    int32_t dmax, int32_t dmax_v,
    int32_t use_exact_k4_std, int32_t full_audit, int32_t exact_gmp_6j,
    ym_section3_res_t *res_out) {
    return ymcore::section3_solve_impl(
        beta, M_tup, c_tup, E_tup, cl_tup, max_eta, a_kp, th43, th32,
        dmax, dmax_v, use_exact_k4_std, full_audit, exact_gmp_6j, res_out, 0);
}

int ym_section3_solve_bfs(
    double beta, const double M_tup[4], const double c_tup[3],
    const double E_tup[3], const double cl_tup[3], const int32_t max_eta[10],
    double a_kp, double th43, double th32,
    int32_t dmax, int32_t dmax_v,
    int32_t use_exact_k4_std, int32_t full_audit, int32_t exact_gmp_6j,
    int32_t bfs_mode,
    ym_section3_res_t *res_out) {
    return ymcore::section3_solve_impl(
        beta, M_tup, c_tup, E_tup, cl_tup, max_eta, a_kp, th43, th32,
        dmax, dmax_v, use_exact_k4_std, full_audit, exact_gmp_6j, res_out, bfs_mode);
}

int ym_section4_controls(double beta_su2, const double c_tup[3], ym_section4_res_t *res_out) {
    return ymcore::section4_controls_impl(beta_su2, c_tup, res_out);
}

/* ============================================================================
 * 5. ym_lattice Exports
 * ============================================================================ */

ym_lat4_t *ym_lat4_create(int32_t L0, int32_t L1, int32_t L2, int32_t L3) {
    return ymcore::lat4_create_impl(L0, L1, L2, L3);
}

void ym_lat4_free(ym_lat4_t *lat) {
    delete lat;
}

int ym_lat4_info(const ym_lat4_t *lat, ym_lat4_info_t *info_out) {
    if (!lat || !info_out) return -1;
    for (int d = 0; d < 4; ++d) {
        info_out->L[d] = lat->L[d];
        info_out->Lc[d] = lat->Lc[d];
    }
    info_out->V = lat->V;
    info_out->E = lat->E;
    info_out->n_plaq = lat->n_plaq;
    info_out->can_block2 = lat->can_block2;
    info_out->Vc = lat->Vc;
    info_out->Ec = lat->Ec;
    return 0;
}

void ym_lat4_su2_init_cold(const ym_lat4_t *lat, double *U) {
    ymcore::lat4_su2_init_cold_impl(lat, U);
}
void ym_lat4_su2_init_hot(const ym_lat4_t *lat, uint64_t seed, double *U) {
    ymcore::lat4_su2_init_hot_impl(lat, seed, U);
}
void ym_lat4_u1_init_cold(const ym_lat4_t *lat, double *theta) {
    ymcore::lat4_u1_init_cold_impl(lat, theta);
}
void ym_lat4_u1_init_hot(const ym_lat4_t *lat, uint64_t seed, double *theta) {
    ymcore::lat4_u1_init_hot_impl(lat, seed, theta);
}

double ym_lat4_su2_heatbath(
    const ym_lat4_t *lat, double beta, int32_t n_hb, int32_t n_or,
    uint64_t seed, double *U) {
    return ymcore::lat4_su2_heatbath_impl(lat, beta, n_hb, n_or, seed, U);
}

int ym_lat4_su2_heatbath_metal(
    const ym_lat4_t *lat, double beta, int32_t n_hb, int32_t n_or,
    uint64_t seed, double *U, double *avg_plaq_out) {
    return ymcore::lat4_su2_heatbath_metal_impl(lat, beta, n_hb, n_or, seed, U, avg_plaq_out);
}

double ym_lat4_u1_metropolis(
    const ym_lat4_t *lat, double beta, int32_t n_sweeps, int32_t n_or,
    double step_size, uint64_t seed, double *theta) {
    return ymcore::lat4_u1_metropolis_impl(lat, beta, n_sweeps, n_or, step_size, seed, theta);
}

void ym_lat4_su2_ape_smear(
    const ym_lat4_t *lat, const double *U_in, double *U_out, int32_t n_steps, double alpha) {
    ymcore::lat4_su2_ape_smear_impl(lat, U_in, U_out, n_steps, alpha);
}
void ym_lat4_u1_ape_smear(
    const ym_lat4_t *lat, const double *th_in, double *th_out, int32_t n_steps, double alpha) {
    ymcore::lat4_u1_ape_smear_impl(lat, th_in, th_out, n_steps, alpha);
}

int ym_lat4_su2_block_2x(
    const ym_lat4_t *lat, const double *U_in, int32_t n_ape, double alpha, double *Vc_out) {
    return ymcore::lat4_su2_block_2x_impl(lat, U_in, n_ape, alpha, Vc_out);
}
int ym_lat4_u1_block_2x(
    const ym_lat4_t *lat, const double *th_in, int32_t n_ape, double alpha, double *thc_out) {
    return ymcore::lat4_u1_block_2x_impl(lat, th_in, n_ape, alpha, thc_out);
}

int ym_lat4_su2_soft_pin_grad(
    const ym_lat4_t *lat, const double *U, const double *Vc,
    double beta, double lam, int32_t n_ape, double alpha,
    double *action_out, double *grad_out) {
    return ymcore::lat4_su2_soft_pin_grad_impl(lat, U, Vc, beta, lam, n_ape, alpha, action_out, grad_out);
}
int ym_lat4_u1_soft_pin_grad(
    const ym_lat4_t *lat, const double *th, const double *thc,
    double beta, double lam, int32_t n_ape, double alpha,
    double *action_out, double *grad_out) {
    return ymcore::lat4_u1_soft_pin_grad_impl(lat, th, thc, beta, lam, n_ape, alpha, action_out, grad_out);
}

int ym_lat4_su2_deturck_lc_run(
    const ym_lat4_t *lat, double beta, double lam, int32_t n_ape, double alpha,
    const double *Vc, double dt, double kappa_dt, int32_t n_steps, uint64_t seed,
    double *U, double *W, double *dist_out) {
    return ymcore::lat4_su2_deturck_lc_run_impl(lat, beta, lam, n_ape, alpha, Vc, dt, kappa_dt, n_steps, seed, U, W, dist_out);
}
int ym_lat4_u1_deturck_lc_run(
    const ym_lat4_t *lat, double beta, double lam, int32_t n_ape, double alpha,
    const double *thc, double dt, double kappa_dt, int32_t n_steps, uint64_t seed,
    double *thU, double *thW, double *dist_out) {
    return ymcore::lat4_u1_deturck_lc_run_impl(lat, beta, lam, n_ape, alpha, thc, dt, kappa_dt, n_steps, seed, thU, thW, dist_out);
}

int ym_lat4_su2_observables(
    const ym_lat4_t *lat, const double *U, ym_lat_obs_t *obs_out,
    double *poly_corr_out, double *glue_0pp_out, double *shear_2pp_out) {
    return ymcore::lat4_su2_observables_impl(lat, U, obs_out, poly_corr_out, glue_0pp_out, shear_2pp_out);
}
int ym_lat4_u1_observables(
    const ym_lat4_t *lat, const double *th, ym_lat_obs_t *obs_out,
    double *poly_corr_out, double *glue_0pp_out, double *shear_2pp_out) {
    return ymcore::lat4_u1_observables_impl(lat, th, obs_out, poly_corr_out, glue_0pp_out, shear_2pp_out);
}

int ym_lat4_su2_wilson_loops(
    const ym_lat4_t *lat, const double *U,
    int32_t n_loops, const int32_t *R_arr, const int32_t *T_arr, double *vals_out) {
    return ymcore::lat4_su2_wilson_loops_impl(lat, U, n_loops, R_arr, T_arr, vals_out);
}
int ym_lat4_u1_wilson_loops(
    const ym_lat4_t *lat, const double *th,
    int32_t n_loops, const int32_t *R_arr, const int32_t *T_arr, double *vals_out) {
    return ymcore::lat4_u1_wilson_loops_impl(lat, th, n_loops, R_arr, T_arr, vals_out);
}

/* ============================================================================
 * 6. ym_spectral Exports
 * ============================================================================ */

int ym_spec_sym_eig_f64(
    int32_t n, const double *A_rowmajor,
    double *evals_out, double *evecs_rowmajor_out, double *cert_radii_out) {
    return ymcore::spec_sym_eig_f64_impl(n, A_rowmajor, evals_out, evecs_rowmajor_out, cert_radii_out);
}

int ym_spec_gevp_f64(
    int32_t n, const double *A_rowmajor, const double *B_rowmajor,
    double *evals_out, double *evecs_rowmajor_out) {
    return ymcore::spec_gevp_f64_impl(n, A_rowmajor, B_rowmajor, evals_out, evecs_rowmajor_out);
}

int ym_spec_cert_spd_f64(
    int32_t n, const double *A_rowmajor, double shift_mu,
    int32_t *is_spd_out, double *cert_lam_min_lb_out, double *frob_err_ub_out) {
    return ymcore::spec_cert_spd_f64_impl(n, A_rowmajor, shift_mu, is_spd_out, cert_lam_min_lb_out, frob_err_ub_out);
}

int ym_spec_dobrushin_cert_dense_f64(
    int32_t n, const double *C_rowmajor, ym_dobrushin_cert_t *out) {
    return ymcore::spec_dobrushin_cert_dense_f64_impl(n, C_rowmajor, out);
}

int ym_spec_lanczos_csr_f64(
    int32_t n, const int32_t *indptr, const int32_t *indices, const double *data,
    int32_t max_iters, double tol, uint64_t seed,
    double *lam_min_out, double *lam_max_out, double *res_min_out, double *res_max_out) {
    return ymcore::spec_lanczos_csr_f64_impl(n, indptr, indices, data, max_iters, tol, seed,
                                             lam_min_out, lam_max_out, res_min_out, res_max_out);
}

int ym_spec_cg_csr_f64(
    int32_t n, const int32_t *indptr, const int32_t *indices, const double *data,
    const double *rhs, double *x_inout, int32_t max_iters, double tol,
    int32_t *iters_out, double *rel_res_out) {
    return ymcore::spec_cg_csr_f64_impl(n, indptr, indices, data, rhs, x_inout, max_iters, tol,
                                        iters_out, rel_res_out);
}

int ym_spec_su2_cond_hessian(
    const ym_lat4_t *lat, const double *U, const double *Vc,
    double beta, double lam, int32_t n_ape, double alpha,
    int32_t lanczos_iters, int32_t compute_theta, uint64_t seed,
    ym_cond_hess_res_t *res_out) {
    return ymcore::spec_su2_cond_hessian_impl(lat, U, Vc, beta, lam, n_ape, alpha,
                                              lanczos_iters, compute_theta, seed, res_out);
}

int ym_spec_u1_cond_hessian(
    const ym_lat4_t *lat, const double *th, const double *thc,
    double beta, double lam, int32_t n_ape, double alpha,
    int32_t lanczos_iters, int32_t compute_theta, uint64_t seed,
    ym_cond_hess_res_t *res_out) {
    return ymcore::spec_u1_cond_hessian_impl(lat, th, thc, beta, lam, n_ape, alpha,
                                             lanczos_iters, compute_theta, seed, res_out);
}

int ym_spec_bloch_uv_dispersion(
    int32_t Nk, int32_t n_ape, double alpha, double lam, ym_bloch_uv_res_t *res_out) {
    return ymcore::spec_bloch_uv_dispersion_impl(Nk, n_ape, alpha, lam, res_out);
}

int ym_spec_submersion_d_sym_f64(
    const ym_lat4_t *lat, double C_A, double *M0_inv_out, double *d_sym_out) {
    return ymcore::spec_submersion_d_sym_f64_impl(lat, C_A, M0_inv_out, d_sym_out);
}

int ym_spec_w2_bloch_eval_c0(
    const ym_lat4_t *lat, int32_t n_ape, double alpha, double lam,
    int32_t NB, const double *u_c0_batch, double *gS_c0_out, double *h_xi_out) {
    return ymcore::spec_w2_bloch_eval_c0_impl(lat, n_ape, alpha, lam, NB, u_c0_batch, gS_c0_out, h_xi_out);
}

int ym_spec_w2_bloch_c1_terms(
    const ym_lat4_t *lat, int32_t n_ape, double alpha, double lam,
    const double *M0_inv, int32_t n_modes, const double *ev_sc, const double *Q_sc,
    const double *Wstar_sc, const double *vstar_sc,
    double tv, double sv,
    double *c_metric_out, double *c_R0_3_out,
    double *c_metric_c0_out, double *c_metric_ch_out,
    double *c_R0_c0_out, double *c_R0_ch_out) {
    return ymcore::spec_w2_bloch_c1_terms_impl(
        lat, n_ape, alpha, lam, M0_inv, n_modes, ev_sc, Q_sc, Wstar_sc, vstar_sc,
        tv, sv, c_metric_out, c_R0_3_out, c_metric_c0_out, c_metric_ch_out, c_R0_c0_out, c_R0_ch_out);
}

int ym_spec_w2_bloch_cf2_block(
    const ym_lat4_t *lat, int32_t n_ape, double alpha, double lam,
    const double *M0_inv, int32_t n_modes, const double *ev_k, const double *Q_k,
    const double *Wstar_sc, double *cf2_out) {
    return ymcore::spec_w2_bloch_cf2_block_impl(
        lat, n_ape, alpha, lam, M0_inv, n_modes, ev_k, Q_k, Wstar_sc, cf2_out);
}

int ym_spec_w2_bloch_cf2_m12_block(
    const ym_lat4_t *lat, int32_t n_ape, double alpha, double lam,
    const double *M0_inv, int32_t n_modes, const double *ev_k, const double *Q_k,
    const double *Wstar_sc, const double *vstar_sc, double tv, double sv,
    double *cf2_out, double *c_R1_m12_out) {
    return ymcore::spec_w2_bloch_cf2_m12_block_impl(
        lat, n_ape, alpha, lam, M0_inv, n_modes, ev_k, Q_k, Wstar_sc, vstar_sc,
        tv, sv, cf2_out, c_R1_m12_out);
}

int ym_spec_w2_ape_batch_eval(
    const ym_lat4_t *lat, const double *U_batch, const double *Vc_in, const double *xi_in,
    int32_t NB, int32_t n_ape, double alpha, double lam,
    double *S_out, double *gS_out, double *h_xi_out) {
    return ymcore::spec_w2_ape_batch_eval_impl(
        lat, U_batch, Vc_in, xi_in, NB, n_ape, alpha, lam, S_out, gS_out, h_xi_out);
}

/* ============================================================================
 * 7. ym_slab Exports
 * ============================================================================ */

ym_slab_graph_t *ym_slab_build(int32_t T, int32_t D, const char *cache_dir) {
    return ymcore::slab_build_impl(T, D, cache_dir);
}

void ym_slab_free(ym_slab_graph_t *g) {
    ymcore::slab_free_impl(g);
}

int ym_slab_get_info(const ym_slab_graph_t *g, ym_slab_info_t *info_out) {
    if (!g || !info_out) return -1;
    info_out->T = g->T;
    info_out->D = g->D;
    info_out->nO = g->nO;
    info_out->nnz = g->nnz;
    info_out->nnz_cw = g->nnz_cw;
    info_out->n_cols = g->n_cols;
    info_out->n_gp = g->n_gp;
    info_out->nV = g->nV;
    info_out->n_bn = g->n_bn;
    info_out->n_links = g->n_links;
    info_out->nE_torus = g->nE_torus;
    info_out->loaded_from_cache = g->loaded_from_cache;
    return 0;
}

int ym_slab_cw_f64(
    const ym_slab_graph_t *g,
    double w4, double w5,
    const double mult_tt[5],
    int32_t max_iters, double tol,
    double *rho_ub_out,
    double *r_sw_ub_out,
    double *u_out,
    double *u_sum_pl_out,
    double *u_sum_tr_out) {
    return ymcore::slab_cw_f64_impl(g, w4, w5, mult_tt, max_iters, tol,
                                    rho_ub_out, r_sw_ub_out, u_out, u_sum_pl_out, u_sum_tr_out);
}

int ym_slab_propagate_f32(
    const ym_slab_graph_t *g,
    int32_t start_is_tr,
    int32_t m_end,
    int32_t rmode,
    double w4, double w5,
    const double mult_tt[5],
    const double *u_cw,
    double *sf_pl_ret_out,
    double *sf_tr_ret_out,
    double *cl_pl_ret_out,
    double *cl_tr_ret_out,
    double *alpha_0_cw_out,
    double *alpha_oth_cw_out,
    double *wall_sec_out) {
    return ymcore::slab_propagate_f32_impl(
        g, start_is_tr, m_end, rmode, w4, w5, mult_tt, u_cw,
        sf_pl_ret_out, sf_tr_ret_out, cl_pl_ret_out, cl_tr_ret_out,
        alpha_0_cw_out, alpha_oth_cw_out, wall_sec_out);
}

int ym_slab_exact_cycles_dfs(
    const ym_slab_graph_t *g,
    int32_t exact_m_max,
    int32_t exact_indep_max,
    double w_base_hi, double w_base_lo,
    double sw_base_hi, double sw_base_lo,
    const double g_nosw[2],
    const double g_sw[3],
    const double Fch_m[4],
    const double Fch_s[4],
    double sw_m, double sw_s,
    const double lam12_s[2],
    const double lam_raw[2],
    const double sq4_tab_15[15],
    const double u3_tab_10[10],
    ym_slab_dfs_res_t *res_out) {
    return ymcore::slab_exact_cycles_dfs_impl(
        g, exact_m_max, exact_indep_max, w_base_hi, w_base_lo, sw_base_hi, sw_base_lo,
        g_nosw, g_sw, Fch_m, Fch_s, sw_m, sw_s, lam12_s, lam_raw,
        sq4_tab_15, u3_tab_10, res_out);
}

int ym_slab_section3_solve(
    double beta,
    double c2, double M22, double E2, double cl2,
    double a_kp,
    ym_slab_sec3_res_t *res_out) {
    return ymcore::slab_section3_solve_impl(beta, c2, M22, E2, cl2, a_kp, res_out);
}

} // extern "C"
