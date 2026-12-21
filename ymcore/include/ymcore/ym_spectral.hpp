#pragma once

#include "ymcore/ym_api.h"
#include "ymcore/ym_lattice.hpp"

namespace ymcore {

int spec_sym_eig_f64_impl(
    int32_t n, const double *A_rowmajor,
    double *evals_out, double *evecs_rowmajor_out,
    double *cert_radii_out);

int spec_gevp_f64_impl(
    int32_t n, const double *A_rowmajor, const double *B_rowmajor,
    double *evals_out, double *evecs_rowmajor_out);

int spec_cert_spd_f64_impl(
    int32_t n, const double *A_rowmajor, double shift_mu,
    int32_t *is_spd_out, double *cert_lam_min_lb_out, double *frob_err_ub_out);

int spec_dobrushin_cert_dense_f64_impl(
    int32_t n, const double *C_rowmajor, ym_dobrushin_cert_t *out);

int spec_lanczos_csr_f64_impl(
    int32_t n, const int32_t *indptr, const int32_t *indices, const double *data,
    int32_t max_iters, double tol, uint64_t seed,
    double *lam_min_out, double *lam_max_out,
    double *res_min_out, double *res_max_out);

int spec_cg_csr_f64_impl(
    int32_t n, const int32_t *indptr, const int32_t *indices, const double *data,
    const double *rhs, double *x_inout, int32_t max_iters, double tol,
    int32_t *iters_out, double *rel_res_out);

int spec_su2_cond_hessian_impl(
    const ym_lat4_t *lat, const double *U, const double *Vc,
    double beta, double lam, int32_t n_ape, double alpha,
    int32_t lanczos_iters, int32_t compute_theta, uint64_t seed,
    ym_cond_hess_res_t *res_out);

int spec_u1_cond_hessian_impl(
    const ym_lat4_t *lat, const double *th, const double *thc,
    double beta, double lam, int32_t n_ape, double alpha,
    int32_t lanczos_iters, int32_t compute_theta, uint64_t seed,
    ym_cond_hess_res_t *res_out);

int spec_bloch_uv_dispersion_impl(
    int32_t Nk, int32_t n_ape, double alpha, double lam,
    ym_bloch_uv_res_t *res_out);

int spec_submersion_d_sym_f64_impl(
    const ym_lat4_t *lat, double C_A,
    double *M0_inv_out, double *d_sym_out);

int spec_w2_bloch_eval_c0_impl(
    const ym_lat4_t *lat, int32_t n_ape, double alpha, double lam,
    int32_t NB, const double *u_c0_batch,
    double *gS_c0_out, double *h_xi_out);

int spec_w2_bloch_c1_terms_impl(
    const ym_lat4_t *lat, int32_t n_ape, double alpha, double lam,
    const double *M0_inv, int32_t n_modes, const double *ev_sc, const double *Q_sc,
    const double *Wstar_sc, const double *vstar_sc,
    double tv, double sv,
    double *c_metric_out, double *c_R0_3_out,
    double *c_metric_c0_out, double *c_metric_ch_out,
    double *c_R0_c0_out, double *c_R0_ch_out);

int spec_w2_bloch_cf2_block_impl(
    const ym_lat4_t *lat, int32_t n_ape, double alpha, double lam,
    const double *M0_inv, int32_t n_modes, const double *ev_k, const double *Q_k,
    const double *Wstar_sc, double *cf2_out);

int spec_w2_bloch_cf2_m12_block_impl(
    const ym_lat4_t *lat, int32_t n_ape, double alpha, double lam,
    const double *M0_inv, int32_t n_modes, const double *ev_k, const double *Q_k,
    const double *Wstar_sc, const double *vstar_sc, double tv, double sv,
    double *cf2_out, double *c_R1_m12_out);

int spec_w2_ape_batch_eval_impl(
    const ym_lat4_t *lat, const double *U_batch, const double *Vc_in, const double *xi_in,
    int32_t NB, int32_t n_ape, double alpha, double lam,
    double *S_out, double *gS_out, double *h_xi_out);

} // namespace ymcore
