#pragma once

#include "ymcore/ym_api.h"
#include "ymcore/ym_symgraph.hpp"

#include <cstddef>
#include <cstdint>

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * Strict C11 Directed-Rounding CPU Kernels (src/ym_directed_cpu.c)
 * Compiled with -ffp-contract=off -frounding-math -fno-fast-math
 * ============================================================================ */

int ym_directed_cpu_self_test_worker(
    double *lo64, double *hi64,
    float *lo32, float *hi32,
    int *neon_ok);

void ym_cast_f64_to_f32_directed_range(
    size_t begin, size_t end, int rmode,
    const double *src, float *dst);

/* Fast ARM64 NEON 8-wide N_0-coset block SpMM (K = 192) */
void ym_spmm_192_coset_range_f32(
    int32_t row_start, int32_t row_end,
    int32_t st_p, int32_t rmode,
    const int32_t *indptr, const int32_t *indices, const float *data,
    const int16_t *ep_base,
    const uint8_t *blk_src, const uint8_t *blk_tbl_lo, const uint8_t *blk_tbl_hi,
    const uint32_t *active_in, uint32_t *active_out,
    const float *V, float *Vn);

/* General arbitrary-K directed SpMM fallback */
void ym_spmm_perm_generic_range_f32(
    int32_t row_start, int32_t row_end,
    int32_t K, int32_t st_p, int32_t rmode,
    const int32_t *indptr, const int32_t *indices, const float *data,
    const int16_t *ep_base, const int16_t *perms_flat,
    const uint32_t *active_in, uint32_t *active_out,
    const float *V, float *Vn);

/* Hardware-directed float64 NEON readout over [row_start, row_end) */
void ym_readout_9x192_range_f32(
    int32_t row_start, int32_t row_end, int32_t rmode,
    const int32_t *ec_of_row, const float *V, double *sums_9_local);

/* Directed reduction of thread-local sums_9 buffers */
void ym_reduce_add_f64_directed(size_t n, int32_t rmode, const double *src, double *dst);

/* Hardware-directed float64 NEON tail step (specialized for n_cols == 9 + generic) */
void ym_tail_step_range_f64(
    int32_t row_start, int32_t row_end, int32_t n_cols, int32_t rmode,
    const int32_t *indptr, const int32_t *indices, const int8_t *hp,
    const double *d, const double *X0, const double *X1,
    double *nX0, double *nX1);

/* Hardware FE_UPWARD SpMV + max ratio (M u)_i / u_i for certified Collatz-Wielandt */
double ym_spmv_cw_ratio_upward_range_f64(
    int32_t row_start, int32_t row_end,
    const int32_t *indptr, const int32_t *indices, const double *data,
    const double *u, double *Mu_out);

/* Fast round-to-nearest SpMV for power-iteration warmup */
void ym_spmv_rn_range_f64(
    int32_t row_start, int32_t row_end,
    const int32_t *indptr, const int32_t *indices, const double *data,
    const double *u, double *Mu_out);

#ifdef __cplusplus
}
#endif

namespace ymcore {

/* ============================================================================
 * Metal GPU Backend Interface (src/ym_transfer_metal.mm)
 * ============================================================================ */
struct MetalTransferState;

bool metal_is_available();
int metal_device_name_impl(char *buf, int buf_len);
bool metal_self_test_rounding();

MetalTransferState *metal_transfer_create(const ym_symgraph_t *g);
void metal_transfer_free(MetalTransferState *st);

int metal_propagate_192_session(
    MetalTransferState *st,
    const ym_symgraph_t *g,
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

/* CPU NEON session fallback/verifier */
int cpu_propagate_192_session(
    const ym_symgraph_t *g,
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

int collatz_wielandt_f64_impl(
    int32_t n_rows,
    const int32_t *indptr, const int32_t *indices, const double *data,
    int32_t warmup_iters, int32_t max_iters, double tol,
    int32_t certified_upward,
    double *u_out, double *rho_out);

int propagate_tail_f64_session_impl(
    const ym_symgraph_t *g,
    int32_t M_exact, int32_t M_q_end, int32_t rmode,
    const double *q_dat,
    double *X0_inout, double *X1_inout,
    double *by_m_r0_out, double *by_m_r1_out);

} // namespace ymcore
