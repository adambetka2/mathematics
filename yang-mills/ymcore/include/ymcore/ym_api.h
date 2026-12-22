#ifndef YMCORE_YM_API_H
#define YMCORE_YM_API_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif


#define YM_BACKEND_AUTO   0
#define YM_BACKEND_CPU    1
#define YM_BACKEND_METAL  2

#define YM_MODE_EXPLORE   0
#define YM_MODE_CERT_GPU  1
#define YM_MODE_CERT_CPU  2


int ym_init(int num_threads);
int ym_num_threads(void);
int ym_has_metal(void);
int ym_metal_device_name(char *buf, int buf_len);

int ym_self_test_directed_rounding(
    double *lo64_out, double *hi64_out,
    float *lo32_out, float *hi32_out,
    int *neon_ok_out, int *metal_ok_out);


int ym_mpfr_besseli_iv(
    int d, double x_lo, double x_hi,
    int prec_bits, int m_terms,
    double *out_lo, double *out_hi);

int ym_mpfr_bessel_ratios_iv(
    double beta, int d_max, int prec_bits, int m_terms,
    double *u_lo_out, double *u_hi_out);

int ym_certify_bessel_ratio_poly_iv(
    double beta, int d_spin, int k_pow, double s_max,
    int deg, const double *coeffs,
    int n_sub, int prec_bits, int m_terms,
    double *max_deficit_out);

int ym_certify_bessel_ratio_poly_batch_iv(
    int n_tasks,
    const double *betas, const int *d_spins, const int *k_pows, const double *s_maxs,
    int deg, const double *coeffs_flat,
    int n_sub, int prec_bits, int m_terms,
    double *deficits_out);

int ym_su2_block_max_norms(
    double beta, int btype, int r1, int r2,
    double *norms_out_30);

int ym_su2_sq4_u3_tables(
    double beta, int n_th, int n_al,
    double *sq4_out_15, double *u3_out_10);


typedef struct ym_symgraph_s ym_symgraph_t;

typedef struct {
    int32_t L;
    int32_t mem_depth;
    int32_t nE;
    int32_t nG;
    int32_t nG_half;
    int32_t n_uniq_ec;
    int32_t n_orb5;
    int32_t n_orb7;
    int64_t nnz7;
    int32_t n_scc7;
    int64_t nnz_scc7;
    int32_t coset_block_size;
    int32_t reordered_bfs;
    int32_t loaded_from_cache;

    const int32_t *csr_indptr;
    const int32_t *csr_indices;
    const int16_t *csr_ep_base;
    const int8_t  *csr_hp;
    const int32_t *ord_dst;

    const int32_t *q_rows7;
    const int32_t *q_cols7;
    const int16_t *q_se7;
    const int8_t  *q_sw7;
    const int16_t *q_gc7;

    const int32_t *lift_oi5;
    const int16_t *lift_gpre;
    const double  *lift_srat;
    const int32_t *lift_e4;
    const int8_t  *lift_sw1;
    const int32_t *lift_e5;
    const int8_t  *lift_sw2;
    const int16_t *last_e_orb7;
    const int8_t  *last_e_orb7_ecidx;
    const int32_t *ec_of_row_i32;
    const int8_t  *e_par7;

    const int8_t  *in_scc7;
    const int32_t *scc_idx7;
    const int8_t  *edge_ok7;
    const int32_t *r_scc7;
    const int32_t *c_scc7;

    const int16_t *perms_flat;
    const int16_t *G_e;
    const int16_t *mul_tab;
    const int16_t *inv_tab;
    const int8_t  *g_par;
    const int16_t *slot192;
    const int16_t *G_p0;
    const int16_t *G_p1;
    const int8_t  *e_par;
    const int32_t *uniq_last_e;
    const int32_t *e_orb_idx;
    const int8_t  *e_req_par;
    const double  *e_stab_sz;
    const int8_t  *e_ku;
    const int8_t  *e_kv;
    const int8_t  *e_lt;
    const int8_t  *e_spl;
    const int16_t *e_u;
    const int16_t *e_v;
    const int8_t  *e_bd;
    const int16_t *e_b6;
    const int16_t *e_b7;
    const int32_t *e_undir_lid;
} ym_symgraph_view_t;

ym_symgraph_t *ym_symgraph_build_hypercube_no8(
    int L, int mem_depth, const char *cache_dir, int reorder_bfs);

int ym_symgraph_get_view(const ym_symgraph_t *g, ym_symgraph_view_t *view_out);
void ym_symgraph_free(ym_symgraph_t *g);

typedef struct {
    int32_t degA;
    double  Sf[36];
    double  Snr[36];
    double  cle[6];
    double  clnre[6];
} ym_short_loop_res_t;

int ym_symgraph_short_loops_468(
    const ym_symgraph_t *g,
    const double *w_edge50,
    const double *sw_base_v,
    const double *g_nosw,
    const double *g_sw,
    const double *Fch_m,
    const double *Fch_s,
    const double *sw_m_m,
    const double *sw_m_s,
    const double *lam12_s_k7,
    const double *lam_raw_6,
    const double *sq4_tab_15,
    const double *u3_tab_10,
    ym_short_loop_res_t out_4[4]);

int ym_symgraph_exact_cycles_dfs(
    const ym_symgraph_t *g,
    int32_t exact_m_max,
    int32_t exact_indep_max,
    const double *w_edge_hi,
    const double *w_edge_lo,
    const double *sw_base_v,
    const double *g_nosw,
    const double *g_sw,
    const double *Fch_m,
    const double *Fch_s,
    const double *sw_m_m,
    const double *sw_m_s,
    const double *lam12_s_k7,
    const double *lam_raw_6,
    const double *sq4_tab_15,
    const double *u3_tab_10,
    ym_short_loop_res_t out_4[4],
    int64_t *total_hits_out);


typedef struct ym_transfer_ctx_s ym_transfer_ctx_t;

ym_transfer_ctx_t *ym_transfer_create(const ym_symgraph_t *g, int backend);
void ym_transfer_free(ym_transfer_ctx_t *ctx);
int ym_transfer_active_backend(const ym_transfer_ctx_t *ctx);

void ym_cast_f64_to_f32_directed(size_t n, int rmode, const double *src, float *dst);

void ym_spmm_perm_f32_cpu(
    int32_t n_rows, int32_t K, int32_t st_p, int32_t rmode,
    const int32_t *indptr, const int32_t *indices, const float *data,
    const int16_t *ep_base, const int16_t *perms_flat,
    const uint32_t *active_in, uint32_t *active_out,
    const float *V, float *Vn);

void ym_tail_step_f64_cpu(
    int32_t n_rows, int32_t n_cols, int32_t rmode,
    const int32_t *indptr, const int32_t *indices, const int8_t *hp,
    const double *d, const double *X0, const double *X1,
    double *nX0, double *nX1);

int ym_collatz_wielandt_f64(
    int32_t n_rows,
    const int32_t *indptr, const int32_t *indices, const double *data,
    int32_t warmup_iters, int32_t max_iters, double tol,
    int32_t certified_upward,
    double *u_out, double *rho_out);

int ym_propagate_192_session(
    ym_transfer_ctx_t *ctx,
    int32_t M_exact,
    int32_t rmode,
    int32_t rigor_mode,
    const double *q_dat,
    const double *lw,
    const double *w_e_base,
    const double *sw_b,
    const double *g_nosw,
    const double *g_sw,
    double *ex_readout_out,
    double *X0_out,
    double *X1_out,
    double *mix_rs_out,
    double *wall_sec_out);

int ym_propagate_tail_f64_session(
    const ym_symgraph_t *g,
    int32_t M_exact,
    int32_t M_q_end,
    int32_t rmode,
    const double *q_dat,
    double *X0_inout,
    double *X1_inout,
    double *by_m_r0_out,
    double *by_m_r1_out);


int64_t ym_wigner6j_count(int dmax);
int ym_wigner6j_build(
    int dmax, int exact_gmp,
    int32_t *idx_out_6,
    double *w_lo_out,
    double *w_hi_out);

typedef struct {
    int32_t converged;
    int32_t kt_verified;
    int32_t ok_M;
    double  std4_ub;
    double  w4_d11_ub;
    double  M_req[4];
    double  core_5[5];
    double  audit_37[37];
    double  core_max;
    double  audit_max;
    int32_t audit_worst_idx;
    double  wall_sec;
    double  kt_a4[16];
    double  kt_a34[16];
    double  kt_a33[16];
    double  kt_a32[16];
    double  kt_a23[16];
    double  kt_a22[16];
    double  kt_g4, kt_g34, kt_g33;
    double  kt_h4, kt_h34, kt_h33;
} ym_section3_res_t;

int ym_section3_solve(
    double beta,
    const double M_tup[4],
    const double c_tup[3],
    const double E_tup[3],
    const double cl_tup[3],
    const int32_t max_eta[10],
    double a_kp, double th43, double th32,
    int32_t dmax, int32_t dmax_v,
    int32_t use_exact_k4_std,
    int32_t full_audit,
    int32_t exact_gmp_6j,
    ym_section3_res_t *res_out);

int ym_section3_solve_bfs(
    double beta,
    const double M_tup[4],
    const double c_tup[3],
    const double E_tup[3],
    const double cl_tup[3],
    const int32_t max_eta[10],
    double a_kp, double th43, double th32,
    int32_t dmax, int32_t dmax_v,
    int32_t use_exact_k4_std,
    int32_t full_audit,
    int32_t exact_gmp_6j,
    int32_t bfs_mode,
    ym_section3_res_t *res_out);

typedef struct {
    int32_t u1_diverged[5];
    int32_t u1_iter[5];
    double  exact_su2_bare[3];
    double  abelian_k4[3];
    double  abelian_k4_k3[3];
    double  global_inf_ab43;
    double  wall_sec;
} ym_section4_res_t;

int ym_section4_controls(
    double beta_su2,
    const double c_tup[3],
    ym_section4_res_t *res_out);


typedef struct ym_lat4_s ym_lat4_t;

typedef struct {
    int32_t L[4];
    int32_t V;
    int32_t E;
    int32_t n_plaq;
    int32_t can_block2;
    int32_t Lc[4];
    int32_t Vc;
    int32_t Ec;
} ym_lat4_info_t;

typedef struct {
    double avg_plaq;
    double neg_plaq_frac;
    double polyakov_abs;
    double polyakov_re;
    double mean_spatial_plq;
    double mean_temporal_plq;
} ym_lat_obs_t;

ym_lat4_t *ym_lat4_create(int32_t L0, int32_t L1, int32_t L2, int32_t L3);
void ym_lat4_free(ym_lat4_t *lat);
int ym_lat4_info(const ym_lat4_t *lat, ym_lat4_info_t *info_out);

void ym_lat4_su2_init_cold(const ym_lat4_t *lat, double *U);
void ym_lat4_su2_init_hot(const ym_lat4_t *lat, uint64_t seed, double *U);
void ym_lat4_u1_init_cold(const ym_lat4_t *lat, double *theta);
void ym_lat4_u1_init_hot(const ym_lat4_t *lat, uint64_t seed, double *theta);

double ym_lat4_su2_heatbath(
    const ym_lat4_t *lat, double beta, int32_t n_hb, int32_t n_or,
    uint64_t seed, double *U);

int ym_lat4_su2_heatbath_metal(
    const ym_lat4_t *lat, double beta, int32_t n_hb, int32_t n_or,
    uint64_t seed, double *U, double *avg_plaq_out);

double ym_lat4_u1_metropolis(
    const ym_lat4_t *lat, double beta, int32_t n_sweeps, int32_t n_or,
    double step_size, uint64_t seed, double *theta);

void ym_lat4_su2_ape_smear(
    const ym_lat4_t *lat, const double *U_in, double *U_out,
    int32_t n_steps, double alpha);
void ym_lat4_u1_ape_smear(
    const ym_lat4_t *lat, const double *th_in, double *th_out,
    int32_t n_steps, double alpha);

int ym_lat4_su2_block_2x(
    const ym_lat4_t *lat, const double *U_in, int32_t n_ape, double alpha,
    double *Vc_out);
int ym_lat4_u1_block_2x(
    const ym_lat4_t *lat, const double *th_in, int32_t n_ape, double alpha,
    double *thc_out);

int ym_lat4_su2_soft_pin_grad(
    const ym_lat4_t *lat, const double *U, const double *Vc,
    double beta, double lam, int32_t n_ape, double alpha,
    double *action_out, double *grad_out);
int ym_lat4_u1_soft_pin_grad(
    const ym_lat4_t *lat, const double *th, const double *thc,
    double beta, double lam, int32_t n_ape, double alpha,
    double *action_out, double *grad_out);

int ym_lat4_su2_deturck_lc_run(
    const ym_lat4_t *lat, double beta, double lam, int32_t n_ape, double alpha,
    const double *Vc, double dt, double kappa_dt, int32_t n_steps, uint64_t seed,
    double *U, double *W, double *dist_out);
int ym_lat4_u1_deturck_lc_run(
    const ym_lat4_t *lat, double beta, double lam, int32_t n_ape, double alpha,
    const double *thc, double dt, double kappa_dt, int32_t n_steps, uint64_t seed,
    double *thU, double *thW, double *dist_out);

int ym_lat4_su2_observables(
    const ym_lat4_t *lat, const double *U, ym_lat_obs_t *obs_out,
    double *poly_corr_out, double *glue_0pp_out, double *shear_2pp_out);
int ym_lat4_u1_observables(
    const ym_lat4_t *lat, const double *th, ym_lat_obs_t *obs_out,
    double *poly_corr_out, double *glue_0pp_out, double *shear_2pp_out);

int ym_lat4_su2_wilson_loops(
    const ym_lat4_t *lat, const double *U,
    int32_t n_loops, const int32_t *R_arr, const int32_t *T_arr, double *vals_out);
int ym_lat4_u1_wilson_loops(
    const ym_lat4_t *lat, const double *th,
    int32_t n_loops, const int32_t *R_arr, const int32_t *T_arr, double *vals_out);


int ym_spec_sym_eig_f64(
    int32_t n, const double *A_rowmajor,
    double *evals_out, double *evecs_rowmajor_out,
    double *cert_radii_out);

int ym_spec_gevp_f64(
    int32_t n, const double *A_rowmajor, const double *B_rowmajor,
    double *evals_out, double *evecs_rowmajor_out);

int ym_spec_cert_spd_f64(
    int32_t n, const double *A_rowmajor, double shift_mu,
    int32_t *is_spd_out, double *cert_lam_min_lb_out, double *frob_err_ub_out);

typedef struct {
    double norm_1_ub;
    double norm_inf_ub;
    double rho_cw_ub;
    int32_t contracts;
} ym_dobrushin_cert_t;

int ym_spec_dobrushin_cert_dense_f64(
    int32_t n, const double *C_rowmajor, ym_dobrushin_cert_t *out);

int ym_spec_lanczos_csr_f64(
    int32_t n, const int32_t *indptr, const int32_t *indices, const double *data,
    int32_t max_iters, double tol, uint64_t seed,
    double *lam_min_out, double *lam_max_out,
    double *res_min_out, double *res_max_out);

int ym_spec_cg_csr_f64(
    int32_t n, const int32_t *indptr, const int32_t *indices, const double *data,
    const double *rhs, double *x_inout, int32_t max_iters, double tol,
    int32_t *iters_out, double *rel_res_out);

typedef struct {
    double lam_min_hor;
    double lam_max_hor;
    double res_min;
    double res_max;
    double theta_be;
    double sym_err;
    int32_t strictly_convex;
    double wall_sec;
} ym_cond_hess_res_t;

int ym_spec_su2_cond_hessian(
    const ym_lat4_t *lat, const double *U, const double *Vc,
    double beta, double lam, int32_t n_ape, double alpha,
    int32_t lanczos_iters, int32_t compute_theta, uint64_t seed,
    ym_cond_hess_res_t *res_out);

int ym_spec_u1_cond_hessian(
    const ym_lat4_t *lat, const double *th, const double *thc,
    double beta, double lam, int32_t n_ape, double alpha,
    int32_t lanczos_iters, int32_t compute_theta, uint64_t seed,
    ym_cond_hess_res_t *res_out);

typedef struct {
    double c0_hor;
    double theta_soft_max;
    double theta_hard_max;
    double wall_sec;
} ym_bloch_uv_res_t;

int ym_spec_bloch_uv_dispersion(
    int32_t Nk, int32_t n_ape, double alpha, double lam,
    ym_bloch_uv_res_t *res_out);

int ym_spec_submersion_d_sym_f64(
    const ym_lat4_t *lat, double C_A,
    double *M0_inv_out, double *d_sym_out);

int ym_spec_w2_bloch_eval_c0(
    const ym_lat4_t *lat, int32_t n_ape, double alpha, double lam,
    int32_t NB, const double *u_c0_batch,
    double *gS_c0_out, double *h_xi_out);

int ym_spec_w2_bloch_c1_terms(
    const ym_lat4_t *lat, int32_t n_ape, double alpha, double lam,
    const double *M0_inv, int32_t n_modes, const double *ev_sc, const double *Q_sc,
    const double *Wstar_sc, const double *vstar_sc,
    double tv, double sv,
    double *c_metric_out, double *c_R0_3_out,
    double *c_metric_c0_out, double *c_metric_ch_out,
    double *c_R0_c0_out, double *c_R0_ch_out);

int ym_spec_w2_bloch_cf2_block(
    const ym_lat4_t *lat, int32_t n_ape, double alpha, double lam,
    const double *M0_inv, int32_t n_modes, const double *ev_k, const double *Q_k,
    const double *Wstar_sc, double *cf2_out);

int ym_spec_w2_bloch_cf2_m12_block(
    const ym_lat4_t *lat, int32_t n_ape, double alpha, double lam,
    const double *M0_inv, int32_t n_modes, const double *ev_k, const double *Q_k,
    const double *Wstar_sc, const double *vstar_sc, double tv, double sv,
    double *cf2_out, double *c_R1_m12_out);

int ym_spec_w2_ape_batch_eval(
    const ym_lat4_t *lat, const double *U_batch, const double *Vc_in, const double *xi_in,
    int32_t NB, int32_t n_ape, double alpha, double lam,
    double *S_out, double *gS_out, double *h_xi_out);


typedef struct ym_slab_graph_s ym_slab_graph_t;

typedef struct {
    int32_t T;
    int32_t D;
    int32_t nO;
    int64_t nnz;
    int64_t nnz_cw;
    int32_t n_cols;
    int32_t n_gp;
    int32_t nV;
    int32_t n_bn;
    int32_t n_links;
    int32_t nE_torus;
    int32_t loaded_from_cache;
} ym_slab_info_t;

typedef struct {
    double Sf[25];
    double Snr[25];
    double cle[5];
    double clnre[5];
    int64_t total_hits;
    double wall_sec;
} ym_slab_dfs_res_t;

typedef struct {
    int32_t converged;
    int32_t kt_verified;
    double core_d2;
    double audit_d[8];
    double audit_max;
    double M22_req;
    int32_t ok_M;
    double a22_inf[10];
    int32_t u1_converged;
    int32_t u1_bare_div;
    double u1_core;
    double u1_bare_core;
    double wall_sec;
} ym_slab_sec3_res_t;

ym_slab_graph_t *ym_slab_build(int32_t T, int32_t D, const char *cache_dir);
void ym_slab_free(ym_slab_graph_t *g);
int ym_slab_get_info(const ym_slab_graph_t *g, ym_slab_info_t *info_out);

int ym_slab_cw_f64(
    const ym_slab_graph_t *g,
    double w4, double w5,
    const double mult_tt[5],
    int32_t max_iters, double tol,
    double *rho_ub_out,
    double *r_sw_ub_out,
    double *u_out,
    double *u_sum_pl_out,
    double *u_sum_tr_out);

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
    double *wall_sec_out);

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
    ym_slab_dfs_res_t *res_out);

int ym_slab_section3_solve(
    double beta,
    double c2, double M22, double E2, double cl2,
    double a_kp,
    ym_slab_sec3_res_t *res_out);

#ifdef __cplusplus
}
#endif

#endif
