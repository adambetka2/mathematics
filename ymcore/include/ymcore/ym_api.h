#ifndef YMCORE_YM_API_H
#define YMCORE_YM_API_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * ymcore — Unified C ABI for Rigorous & High-Speed Yang–Mills Computations
 * ============================================================================
 * Backends / modes:
 *   YM_BACKEND_AUTO      = 0  (Metal GPU if available, else ARM64 NEON CPU)
 *   YM_BACKEND_CPU       = 1  (ARM64 P-core NEON + hardware FE_UPWARD/FE_DOWNWARD)
 *   YM_BACKEND_METAL     = 2  (Apple Silicon Metal GPU)
 *
 * Rigor modes:
 *   YM_MODE_EXPLORE      = 0  (fast round-to-nearest fp32/fp64 exploration)
 *   YM_MODE_CERT_GPU     = 1  (certified GPU: fastMath=NO + nonnegative ULP-directed)
 *   YM_MODE_CERT_CPU     = 2  (certified CPU: ARM64 hardware FPCR FE_UPWARD/FE_DOWNWARD)
 */

#define YM_BACKEND_AUTO   0
#define YM_BACKEND_CPU    1
#define YM_BACKEND_METAL  2

#define YM_MODE_EXPLORE   0
#define YM_MODE_CERT_GPU  1
#define YM_MODE_CERT_CPU  2

/* ----------------------------------------------------------------------------
 * 0. Runtime, Thread Pool & Hardware Self-Test
 * ---------------------------------------------------------------------------- */

int ym_init(int num_threads);
int ym_num_threads(void);
int ym_has_metal(void);
int ym_metal_device_name(char *buf, int buf_len);

/* Self-tests scalar f64/f32, ARM64 NEON f32x4/f64x2 hardware directed rounding
 * on worker pthreads, and (if available) Metal GPU ULP-directed rounding.
 * Returns 0 if CPU directed rounding passed; fills neon_ok and metal_ok (1/0). */
int ym_self_test_directed_rounding(
    double *lo64_out, double *hi64_out,
    float *lo32_out, float *hi32_out,
    int *neon_ok_out, int *metal_ok_out);

/* ----------------------------------------------------------------------------
 * 1. ym_rigor — Certified MPFR/IEEE Interval Arithmetic & SU(2) Special Functions
 * ---------------------------------------------------------------------------- */

/* Rigorous MPFR interval enclosure of modified Bessel I_d(x) for x in [x_lo, x_hi] >= 0 */
int ym_mpfr_besseli_iv(
    int d, double x_lo, double x_hi,
    int prec_bits, int m_terms,
    double *out_lo, double *out_hi);

/* Rigorous MPFR interval table of u_d(beta) = I_d(beta) / I_1(beta) for d = 0..d_max
 * (u_0 = 0, u_1 = 1, u_d = I_d/I_1 for d >= 2). */
int ym_mpfr_bessel_ratios_iv(
    double beta, int d_max, int prec_bits, int m_terms,
    double *u_lo_out, double *u_hi_out);

/* Multithreaded MPFR interval certification of:
 *   max_{x in [0, s_max^2]} ( (I_{d_spin}(beta*sqrt(x)) / I_1(beta*sqrt(x)))^k_pow
 *                             - sum_{p=0..deg} coeffs[p] * x^p )
 * Assumes coeffs[1..deg] >= 0 (monotone polynomial on [0, s_max^2]).
 * Writes upper bound on max deficit (>= 0) into *max_deficit_out. */
int ym_certify_bessel_ratio_poly_iv(
    double beta, int d_spin, int k_pow, double s_max,
    int deg, const double *coeffs,
    int n_sub, int prec_bits, int m_terms,
    double *max_deficit_out);

/* Batch version parallelized across tasks & subintervals */
int ym_certify_bessel_ratio_poly_batch_iv(
    int n_tasks,
    const double *betas, const int *d_spins, const int *k_pows, const double *s_maxs,
    int deg, const double *coeffs_flat, /* n_tasks * (deg + 1) */
    int n_sub, int prec_bits, int m_terms,
    double *deficits_out);

/* Fast multithreaded SU(2) Section-1 quadrature kernels:
 *   - block_max_norms: btype=1 ("1", r1) or btype=2 ("2", r1, r2).
 *     Writes 30 entries for (k=1..two_m, two_m in {2,4,6,8,10}) in flat order.
 *   - sq4_and_u3: computes 15 sq4_c entries (s1<=s2<=s3<=s4 in {3,4,5}) and
 *     10 u3_c entries (s1<=s2<=s3 in {3,4,5}). */
int ym_su2_block_max_norms(
    double beta, int btype, int r1, int r2,
    double *norms_out_30);

int ym_su2_sq4_u3_tables(
    double beta, int n_th, int n_al,
    double *sq4_out_15, double *u3_out_10);

/* ----------------------------------------------------------------------------
 * 2. ym_symgraph — Equivariant Orbit Graph Builder, Mmap Cache & Short-Loop DFS
 * ---------------------------------------------------------------------------- */

typedef struct ym_symgraph_s ym_symgraph_t;

/* Metadata & zero-copy buffer view for a built hypercube no-8-ALL orbit graph */
typedef struct {
    int32_t L;
    int32_t mem_depth;
    int32_t nE;          /* 2304 for L=4 */
    int32_t nG;          /* 384 for B_4 */
    int32_t nG_half;     /* 192 */
    int32_t n_uniq_ec;   /* 9 for L=4 */
    int32_t n_orb5;      /* 25642 for L=4 */
    int32_t n_orb7;      /* 1557292 for L=4 */
    int64_t nnz7;        /* 12017969 for L=4 */
    int32_t n_scc7;
    int64_t nnz_scc7;
    int32_t coset_block_size; /* 8 for N_0-coset-ordered B_4 */
    int32_t reordered_bfs;    /* 1 if BFS/RCM reordered */
    int32_t loaded_from_cache;

    /* CSR of transposed transition matrix (shape n_orb7 x n_orb7) */
    const int32_t *csr_indptr;     /* [n_orb7 + 1] */
    const int32_t *csr_indices;    /* [nnz7] (src orbit) */
    const int16_t *csr_ep_base;    /* [nnz7] (gc*2 + e_par7[dst]) */
    const int8_t  *csr_hp;         /* [nnz7] */
    const int32_t *ord_dst;        /* [nnz7] maps original edge order -> CSR order */

    /* Original edge-list arrays [nnz7] */
    const int32_t *q_rows7;
    const int32_t *q_cols7;
    const int16_t *q_se7;
    const int8_t  *q_sw7;
    const int16_t *q_gc7;

    /* Per-orbit7 arrays [n_orb7] */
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

    /* SCC data */
    const int8_t  *in_scc7;        /* [n_orb7] */
    const int32_t *scc_idx7;       /* [n_scc7] */
    const int8_t  *edge_ok7;       /* [nnz7] */
    const int32_t *r_scc7;         /* [nnz_scc7] */
    const int32_t *c_scc7;         /* [nnz_scc7] */

    /* Group & edge tables */
    const int16_t *perms_flat;     /* [2*nG * nG_half] */
    const int16_t *G_e;            /* [nG * nE] */
    const int16_t *mul_tab;        /* [nG * nG] */
    const int16_t *inv_tab;        /* [nG] */
    const int8_t  *g_par;          /* [nG] */
    const int16_t *slot192;        /* [nG] */
    const int16_t *G_p0;           /* [nG_half] */
    const int16_t *G_p1;           /* [nG_half] */
    const int8_t  *e_par;          /* [nE] */
    const int32_t *uniq_last_e;    /* [n_uniq_ec] */
    const int32_t *e_orb_idx;      /* [nE] */
    const int8_t  *e_req_par;      /* [nE] */
    const double  *e_stab_sz;      /* [n_uniq_ec] */
    const int8_t  *e_ku;           /* [nE] */
    const int8_t  *e_kv;           /* [nE] */
    const int8_t  *e_lt;           /* [nE] */
    const int8_t  *e_spl;          /* [nE] */
    const int16_t *e_u;            /* [nE] */
    const int16_t *e_v;            /* [nE] */
    const int8_t  *e_bd;           /* [nE] */
    const int16_t *e_b6;           /* [nE] */
    const int16_t *e_b7;           /* [nE] */
    const int32_t *e_undir_lid;    /* [nE] undirected link id in [0, 768) */
} ym_symgraph_view_t;

ym_symgraph_t *ym_symgraph_build_hypercube_no8(
    int L, int mem_depth, const char *cache_dir, int reorder_bfs);

int ym_symgraph_get_view(const ym_symgraph_t *g, ym_symgraph_view_t *view_out);
void ym_symgraph_free(ym_symgraph_t *g);

/* Fast C++ Section-2G short-loop DFS (m = 4, 6, 8) for all 4 vertex types
 * (k4, k3, k2, k1). Computes Sf, Snr, cle, clnre directly in < 5 ms! */
typedef struct {
    int32_t degA;                  /* 3, 4, 5, 6 for k4, k3, k2, k1 */
    double  Sf[36];                /* degA x degA row-major */
    double  Snr[36];               /* degA x degA row-major */
    double  cle[6];                /* degA */
    double  clnre[6];              /* degA */
} ym_short_loop_res_t;

int ym_symgraph_short_loops_468(
    const ym_symgraph_t *g,
    const double *w_edge50,        /* [nE] */
    const double *sw_base_v,       /* [5] c_by_k[kv] * 2^(2/3) * ea * u12 / 2 */
    const double *g_nosw,          /* [5*5*5] */
    const double *g_sw,            /* [5*5*5] */
    const double *Fch_m,           /* [5*5] */
    const double *Fch_s,           /* [5*5] */
    const double *sw_m_m,          /* [5] */
    const double *sw_m_s,          /* [5] */
    const double *lam12_s_k7,      /* [6] indexed by s_pl in 0..5 */
    const double *lam_raw_6,       /* [6] iv(2, s*beta)/iv(1, s*beta) indexed by s in 0..5 */
    const double *sq4_tab_15,      /* [15] indexed by sorted (s1,s2,s3,s4) in {3,4,5} */
    const double *u3_tab_10,       /* [10] indexed by sorted (s1,s2,s3) in {3,4,5} */
    ym_short_loop_res_t out_4[4]); /* 0=k4, 1=k3, 2=k2, 3=k1 */

/* Hardware FE_UPWARD directed-rounding bn_id-simple-cycle DFS through even length
 * exact_m_max (e.g. 8, 10, 12, 14) with exact independent-set + u3 triangle reduction
 * through exact_indep_max. Uses persistent P-core ThreadPool with runtime rounding self-test. */
int ym_symgraph_exact_cycles_dfs(
    const ym_symgraph_t *g,
    int32_t exact_m_max,
    int32_t exact_indep_max,
    const double *w_edge_hi,       /* [nE] outward-rounded upper edge weights */
    const double *w_edge_lo,       /* [nE] outward-rounded lower edge weights */
    const double *sw_base_v,       /* [5] c_by_k[kv] * 2^(2/3) * ea * u12 / 2 */
    const double *g_nosw,          /* [5*5*5] */
    const double *g_sw,            /* [5*5*5] */
    const double *Fch_m,           /* [5*5] */
    const double *Fch_s,           /* [5*5] */
    const double *sw_m_m,          /* [5] */
    const double *sw_m_s,          /* [5] */
    const double *lam12_s_k7,      /* [6] */
    const double *lam_raw_6,       /* [6] */
    const double *sq4_tab_15,      /* [15] */
    const double *u3_tab_10,       /* [10] */
    ym_short_loop_res_t out_4[4],  /* 0=k4, 1=k3, 2=k2, 3=k1 */
    int64_t *total_hits_out);

/* ----------------------------------------------------------------------------
 * 3. ym_transfer — Equivariant Directed SpMM (CPU NEON + Metal GPU) & Collatz-Wielandt
 * ---------------------------------------------------------------------------- */

typedef struct ym_transfer_ctx_s ym_transfer_ctx_t;

ym_transfer_ctx_t *ym_transfer_create(const ym_symgraph_t *g, int backend);
void ym_transfer_free(ym_transfer_ctx_t *ctx);
int ym_transfer_active_backend(const ym_transfer_ctx_t *ctx);

/* Generic hardware-directed SpMM primitives (CPU NEON) */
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

/* Parallel Collatz-Wielandt spectral radius bound on general CSR matrix.
 * If certified_upward != 0, computes final ratio max((M u)_i / u_i) under
 * ARM64 hardware FE_UPWARD rounding! */
int ym_collatz_wielandt_f64(
    int32_t n_rows,
    const int32_t *indptr, const int32_t *indices, const double *data,
    int32_t warmup_iters, int32_t max_iters, double tol,
    int32_t certified_upward,
    double *u_out, double *rho_out);

/* Full Section-2F equivariant propagation session for ALL n_uniq_ec starting edges:
 *   - Runs init5 -> lift -> M_EXACT steps (recording even steps 10..M_EXACT) -> proj X0, X1
 *   - Uses Metal GPU or CPU NEON according to ctx & rigor_mode
 *   - rmode: +1 (upper bound "hi") or -1 (lower bound "lo")
 *   - rigor_mode: YM_MODE_EXPLORE / YM_MODE_CERT_GPU / YM_MODE_CERT_CPU
 * Output buffers:
 *   - ex_readout_out: [n_even_steps * n_uniq_ec * nE] (even m = 10, 12, ..., M_EXACT)
 *   - X0_out, X1_out: [n_orb7 * n_uniq_ec] float64
 *   - mix_rs_out:     [n_uniq_ec] float64
 *   - wall_sec_out:   optional double* timing */
int ym_propagate_192_session(
    ym_transfer_ctx_t *ctx,
    int32_t M_exact,
    int32_t rmode,
    int32_t rigor_mode,
    const double *q_dat,           /* [nnz7] in original edge order */
    const double *lw,              /* [n_orb7] lift weights */
    const double *w_e_base,        /* [nE] */
    const double *sw_b,            /* [nE] */
    const double *g_nosw,          /* [5*5*5] or NULL */
    const double *g_sw,            /* [5*5*5] or NULL */
    double *ex_readout_out,
    double *X0_out,
    double *X1_out,
    double *mix_rs_out,
    double *wall_sec_out);

/* Full Section-2F tail propagation (m = M_exact+1 .. M_q_end) in float64 with
 * hardware directed rounding (NEON CPU) + fused R_orb7 even-step readout.
 * Output:
 *   - by_m_r0_out, by_m_r1_out: [n_tail_even * n_uniq_ec * n_uniq_ec]
 *   - X0_inout, X1_inout: updated in-place to step M_q_end */
int ym_propagate_tail_f64_session(
    const ym_symgraph_t *g,
    int32_t M_exact,
    int32_t M_q_end,
    int32_t rmode,
    const double *q_dat,           /* [nnz7] in original edge order */
    double *X0_inout,              /* [n_orb7 * n_uniq_ec] */
    double *X1_inout,              /* [n_orb7 * n_uniq_ec] */
    double *by_m_r0_out,           /* [n_tail_even * 9 * 9] */
    double *by_m_r1_out);          /* [n_tail_even * 9 * 9] */

/* ----------------------------------------------------------------------------
 * 4. ym_reptheory — Exact Rational/Interval SU(2) 6j^2, Section 3 & Gate-1 Controls
 * ---------------------------------------------------------------------------- */

/* Exact Racah-Wigner 6j^2 table builder (exact GMP rational -> float64 + optional interval).
 * Returns number of non-zero 6j^2 tuples, or fills buffers if non-NULL. */
int64_t ym_wigner6j_count(int dmax);
int ym_wigner6j_build(
    int dmax, int exact_gmp,
    int32_t *idx_out_6,            /* [n_nz * 6] */
    double *w_lo_out,              /* [n_nz] */
    double *w_hi_out);             /* [n_nz] (can be NULL if not needed) */

/* Complete native C++ Section 3 solver (exact K4/K3/K2 Wigner-6j^2 + Knaster-Tarski
 * 12-component verification + CORE 5 + AUDIT 37 + M_req).
 * use_exact_k4_std: 0 = L^inf majorant (audit_certificate.py), 1 = exact DMAX_V 6j^2 std (push_l4.py) */
typedef struct {
    int32_t converged;
    int32_t kt_verified;           /* 1 if all 12 components of T_w6(x*) <= x* passed */
    int32_t ok_M;
    double  std4_ub;
    double  w4_d11_ub;
    double  M_req[4];
    double  core_5[5];             /* k4_d1, k4_d3t, k3_d1, k3_d3t, k2_d1 */
    double  audit_37[37];          /* canonical order matching audit_certificate.py */
    double  core_max;
    double  audit_max;
    int32_t audit_worst_idx;
    double  wall_sec;
    /* Certified Knaster-Tarski post-fixed-point witness (for Lean 4 export!) */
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

/* Extended Section 3 solver with Canonical BFS Bipartite Chord Domination:
 *   bfs_mode = 0 : baseline (chords allowed at root and pinned link endpoints)
 *   bfs_mode = 1 : Zero-Root-Chord + 2-Source Edge-Pin (A=0 at root v0 and both link endpoints)
 *   bfs_mode = 2 : Zero-Root-Chord + Zero-First-Child-Chord + 2-Source Edge-Pin (A=0 at v0 & w1) */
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

/* Complete native C++ Section 4 Gate-1 controls:
 *   - 4D U(1) DFT divergence on beta in {0.85, 0.90, 0.95, 1.011133, 1.02}
 *   - Haar-matched Abelianized SU(2) continuous global infimum check */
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

/* ============================================================================
 * 5. ym_lattice — Unified 4D SU(2) & Gate-1 U(1) Lattice Gauge Engine
 * ============================================================================ */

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
    double avg_plaq;        /* mean Re(U_p) in [-1, 1] */
    double neg_plaq_frac;   /* fraction of plaquettes with Re(U_p) < 0 (dislocation census) */
    double polyakov_abs;    /* |<P>| along axis 0 */
    double polyakov_re;     /* <Re P> along axis 0 */
    double mean_spatial_plq;
    double mean_temporal_plq;
} ym_lat_obs_t;

ym_lat4_t *ym_lat4_create(int32_t L0, int32_t L1, int32_t L2, int32_t L3);
void ym_lat4_free(ym_lat4_t *lat);
int ym_lat4_info(const ym_lat4_t *lat, ym_lat4_info_t *info_out);

/* Initialization (U is [E * 4] doubles for SU(2) quaternions; theta is [E] doubles for U(1)) */
void ym_lat4_su2_init_cold(const ym_lat4_t *lat, double *U);
void ym_lat4_su2_init_hot(const ym_lat4_t *lat, uint64_t seed, double *U);
void ym_lat4_u1_init_cold(const ym_lat4_t *lat, double *theta);
void ym_lat4_u1_init_hot(const ym_lat4_t *lat, uint64_t seed, double *theta);

/* Parallel checkerboard Kennedy-Pendleton heatbath + overrelaxation (returns final avg_plaq) */
double ym_lat4_su2_heatbath(
    const ym_lat4_t *lat, double beta, int32_t n_hb, int32_t n_or,
    uint64_t seed, double *U);

/* Metal GPU checkerboard SU(2) heatbath + overrelaxation (falls back to CPU if Metal unavailable) */
int ym_lat4_su2_heatbath_metal(
    const ym_lat4_t *lat, double beta, int32_t n_hb, int32_t n_or,
    uint64_t seed, double *U, double *avg_plaq_out);

/* Gate-1 4D U(1) parallel checkerboard Metropolis + microcanonical overrelaxation */
double ym_lat4_u1_metropolis(
    const ym_lat4_t *lat, double beta, int32_t n_sweeps, int32_t n_or,
    double step_size, uint64_t seed, double *theta);

/* Exact APE smearing & 2x gauge-covariant RG blocking */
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

/* Exact Wilson + APE soft-pinning action & reverse-mode AD Lie-algebra gradient
 * (grad_out is [E * 3] for SU(2), [E] for U(1); Vc may be NULL if lam == 0) */
int ym_lat4_su2_soft_pin_grad(
    const ym_lat4_t *lat, const double *U, const double *Vc,
    double beta, double lam, int32_t n_ape, double alpha,
    double *action_out, double *grad_out);
int ym_lat4_u1_soft_pin_grad(
    const ym_lat4_t *lat, const double *th, const double *thc,
    double beta, double lam, int32_t n_ape, double alpha,
    double *action_out, double *grad_out);

/* Zero-trig Levi-Civita DeTrkLC coupled Langevin (bare if Vc==NULL/lam==0, else conditional)
 * dist_out[n_steps] receives RMS chordal link distance after each step (optional, may be NULL) */
int ym_lat4_su2_deturck_lc_run(
    const ym_lat4_t *lat, double beta, double lam, int32_t n_ape, double alpha,
    const double *Vc, double dt, double kappa_dt, int32_t n_steps, uint64_t seed,
    double *U, double *W, double *dist_out);
int ym_lat4_u1_deturck_lc_run(
    const ym_lat4_t *lat, double beta, double lam, int32_t n_ape, double alpha,
    const double *thc, double dt, double kappa_dt, int32_t n_steps, uint64_t seed,
    double *thU, double *thW, double *dist_out);

/* Observables: plaquette, dislocation census, Polyakov/0++/2++ correlators, arbitrary R x T Wilson loops */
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

/* ============================================================================
 * 6. ym_spectral — Accelerate AMX Eigensolvers, Certified Bounds & Gauge Hessians
 * ============================================================================ */

/* Symmetric dense eigensolve (Accelerate LAPACK dsyevd_) + FE_UPWARD Bauer-Fike residual radii */
int ym_spec_sym_eig_f64(
    int32_t n, const double *A_rowmajor,
    double *evals_out, double *evecs_rowmajor_out,
    double *cert_radii_out);

/* Symmetric GEVP A v = lambda B v (Accelerate dsygvd_, B SPD) */
int ym_spec_gevp_f64(
    int32_t n, const double *A_rowmajor, const double *B_rowmajor,
    double *evals_out, double *evecs_rowmajor_out);

/* Rigorous SPD & minimum eigenvalue certificate via Cholesky + FE_UPWARD ||L L^T - (A - mu I)||_F */
int ym_spec_cert_spd_f64(
    int32_t n, const double *A_rowmajor, double shift_mu,
    int32_t *is_spd_out, double *cert_lam_min_lb_out, double *frob_err_ub_out);

/* Certified Dobrushin norms (||C||_1, ||C||_inf) + FE_UPWARD Collatz-Wielandt spectral radius */
typedef struct {
    double norm_1_ub;
    double norm_inf_ub;
    double rho_cw_ub;
    int32_t contracts;
} ym_dobrushin_cert_t;

int ym_spec_dobrushin_cert_dense_f64(
    int32_t n, const double *C_rowmajor, ym_dobrushin_cert_t *out);

/* Matrix-free Lanczos & CG on symmetric CSR matrices */
int ym_spec_lanczos_csr_f64(
    int32_t n, const int32_t *indptr, const int32_t *indices, const double *data,
    int32_t max_iters, double tol, uint64_t seed,
    double *lam_min_out, double *lam_max_out,
    double *res_min_out, double *res_max_out);

int ym_spec_cg_csr_f64(
    int32_t n, const int32_t *indptr, const int32_t *indices, const double *data,
    const double *rhs, double *x_inout, int32_t max_iters, double tol,
    int32_t *iters_out, double *rel_res_out);

/* Exact Nonlinear Levi-Civita Conditional Hessian (H_BE) analysis on 4D SU(2) vs Gate-1 U(1) */
typedef struct {
    double lam_min_hor;     /* lowest 15/16-horizontal eigenvalue of Ric/beta + H_cond(U|Vc) */
    double lam_max_hor;     /* highest 15/16-horizontal eigenvalue */
    double res_min;         /* certified Lanczos residual ||P_hor H v - lam v||_2 */
    double res_max;
    double theta_be;        /* lambda_max(F^* H_BE^{-2} F) if compute_theta != 0 (else 0) */
    double sym_err;         /* symmetry self-test |<x,Hy> - <Hx,y>| / (||x|| ||Hy||) */
    int32_t strictly_convex;/* 1 if lam_min_hor - res_min > 0 */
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

/* Zero-MC 4D Infinite-Volume Floquet-Bloch UV Dispersion Solver */
typedef struct {
    double c0_hor;          /* exact UV horizontal Hessian floor min_{k != 0} lam_min(H_hor(k)) */
    double theta_soft_max;  /* max_k theta_soft(k; lam) (exact = 4.000000 at k -> 0) */
    double theta_hard_max;  /* max_k theta_hard(k; APE_n(alpha)) (e.g. 625/162 = 3.8580 for APE2(0.30)) */
    double wall_sec;
} ym_bloch_uv_res_t;

int ym_spec_bloch_uv_dispersion(
    int32_t Nk, int32_t n_ape, double alpha, double lam,
    ym_bloch_uv_res_t *res_out);

/* Universal Graph Riemannian Submersion Laplacian & Exact W^(2) Dual-Thomson Bloch c_1 Engine */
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

/* ============================================================================
 * 7. ym_slab — 2D Periodic All-K_2 Slab (Z_L^2 x [0,1]^2) Certification Engine
 * ============================================================================ */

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
    double Sf[25];      /* 5x5 exact short-cycle same-face return matrix at (v0, bid=0) */
    double Snr[25];     /* 5x5 non-root-chord same-face return matrix */
    double cle[5];      /* 5-vector exact cross-face return sums */
    double clnre[5];    /* 5-vector non-root-chord cross-face return sums */
    int64_t total_hits;
    double wall_sec;
} ym_slab_dfs_res_t;

typedef struct {
    int32_t converged;
    int32_t kt_verified;
    double core_d2;
    double audit_d[8];      /* d = 3, 4, 5, 6, 7, 8, 9, 10 */
    double audit_max;
    double M22_req;
    int32_t ok_M;
    double a22_inf[10];     /* converged infinite-z message vector d=2..11 */
    /* Mandatory Gate-1 4D Wilson U(1) All-K_2 negative control */
    int32_t u1_converged;
    int32_t u1_bare_div;    /* 1 if bare 4D U(1) (E2=1, M22=1, cl2=0) fails/diverges */
    double u1_core;
    double u1_bare_core;
    double wall_sec;
} ym_slab_sec3_res_t;

ym_slab_graph_t *ym_slab_build(int32_t T, int32_t D, const char *cache_dir);
void ym_slab_free(ym_slab_graph_t *g);
int ym_slab_get_info(const ym_slab_graph_t *g, ym_slab_info_t *info_out);

/* Certified FE_UPWARD Collatz-Wielandt spectral radius on Slab 2x2 switch-reset graph */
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

/* Strict hardware FPCR directed-rounding n_cols-col equivariant propagation */
int ym_slab_propagate_f32(
    const ym_slab_graph_t *g,
    int32_t start_is_tr,
    int32_t m_end,
    int32_t rmode,
    double w4, double w5,
    const double mult_tt[5],
    const double *u_cw,
    double *sf_pl_ret_out,  /* [m_end + 1] */
    double *sf_tr_ret_out,  /* [m_end + 1] */
    double *cl_pl_ret_out,  /* [m_end + 1] */
    double *cl_tr_ret_out,  /* [m_end + 1] */
    double *alpha_0_cw_out,
    double *alpha_oth_cw_out,
    double *wall_sec_out);

/* Parallel hardware FE_UPWARD exact short-cycle DFS on Z_T^2 x [0,1]^2 (m = 4..exact_m_max) */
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

/* Exact All-K_2 36-pt Gauss-Chebyshev Section 3 solver + Gate-1 4D U(1) negative control */
int ym_slab_section3_solve(
    double beta,
    double c2, double M22, double E2, double cl2,
    double a_kp,
    ym_slab_sec3_res_t *res_out);

#ifdef __cplusplus
}
#endif

#endif /* YMCORE_YM_API_H */
