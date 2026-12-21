#ifndef YMCORE_YM_DIRECTED_DFS_H
#define YMCORE_YM_DIRECTED_DFS_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct {
    int32_t n_states;
    int32_t nV;
    int32_t n_bn;
    int32_t n_links;
    int32_t u_words;
    const int16_t *u_vi;
    const int16_t *v_vi;
    const int8_t  *bd;
    const int8_t  *sp;
    const int32_t *lid;
    const int8_t  *ku;
    const int8_t  *kv;
    const int16_t *bn_u;
    const int16_t *bn_v;
    const double  *w_edge_hi;
    const double  *w_edge_lo;
    const int32_t *tr_off;
    const int32_t *tr_dst;
    const double  *tr_step_hi;
    const double  *tr_step0_lo;
    const uint64_t *adj_u_bits;
    const uint8_t  *dist_tab;   /* [nV * nV] row-major L1 distances */
    double lam_raw_hi[6];
    double lam12_s_hi[6];
    double sq4_hi[15];
    double u3_hi[6][6][6];
    double Fch_m_hi[5][5];
    double Fch_m_lo[5][5];
    double Fch_s_hi[5][5];
    double sw_m_hi[5];
    double sw_m_lo[5];
    double sw_s_hi[5];
} ym_dfs_graph_c_t;

typedef struct {
    int32_t vt;
    int32_t target_m;
    int32_t use_exact_indep;
    int32_t vpt;
    int32_t kv0;
    int32_t bA;
    int32_t bB;
    int32_t degA;
    int32_t i0;
    int32_t s0;
    int32_t p1;
    int16_t n2i_v[6];
} ym_dfs_task_c_t;

typedef struct {
    double Sf[4][36];
    double Snr[4][36];
    double cle[4][6];
    double clnre[4][6];
    int64_t hits;
    int32_t rounding_fail;
} ym_dfs_accum_c_t;

int ym_exact_cycles_dfs_batch_c(
    const ym_dfs_graph_c_t *G,
    const ym_dfs_task_c_t *tasks,
    int64_t t_begin,
    int64_t t_end,
    ym_dfs_accum_c_t *acc);

void ym_sum_upward_f64_c(int32_t n, double *dst, const double *src);
double ym_reduce_sum_directed_f64_c(int32_t n, int32_t rmode, const double *arr);

/* Hardware FPCR directed-rounding Slab 2x2 equivariant SpMM (n_cols <= 1024, e.g. 576 for T=12) */
void ym_slab_spmm_range_f32(
    int32_t row_start, int32_t row_end,
    int32_t n_cols, int32_t rmode,
    const int32_t *indptr, const int32_t *indices,
    const float *data, const int16_t *gp_idx,
    const int16_t *inv_slot_tbl,
    const uint32_t *active_in, uint32_t *active_out,
    const float *V, float *Vn);

/* Strict FE_UPWARD split max ratios: alpha_0 (col < split_c, bid==0) and alpha_oth (col >= split_c, bid!=0) */
void ym_slab_max_ratio_split_upward_f32(
    int32_t n_rows, int32_t n_cols, int32_t split_c,
    const float *V, const double *u,
    double *alpha_0_out, double *alpha_oth_out);

#ifdef __cplusplus
}
#endif

#endif /* YMCORE_YM_DIRECTED_DFS_H */
