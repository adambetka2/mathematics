#pragma once

#include "ymcore/ym_api.h"

#include <cstdint>
#include <vector>

struct ym_slab_graph_s {
    int32_t T = 12;
    int32_t D = 11;
    int32_t nO = 0;
    int64_t nnz = 0;
    int64_t nnz_cw = 0;
    int32_t n_cols = 0;
    int32_t n_gp = 0;
    int32_t loaded_from_cache = 0;

    std::vector<int32_t> csr_indptr;
    std::vector<int32_t> csr_indices;
    std::vector<int16_t> csr_gp;
    std::vector<int8_t>  csr_snext;
    std::vector<int8_t>  csr_tt;

    std::vector<int32_t> cw_indptr;
    std::vector<int32_t> cw_indices;
    std::vector<int8_t>  cw_snext;
    std::vector<int8_t>  cw_tt;
    std::vector<float>   cw_mult;

    std::vector<int8_t>  orb_depth;
    std::vector<int8_t>  orb_is_tr;

    std::vector<int16_t> inv_slot_0to1;
    std::vector<int16_t> inv_slot_1to0;

    int32_t slot_start_v0 = 0;
    int32_t slot_same_pl = 0;
    int32_t slot_oth_pl = 0;
    int32_t slot_same_tr = 0;
    int32_t slot_oth_tr = 0;

    int32_t nV = 0;
    int32_t n_bn = 0;
    int32_t n_links = 0;
    int32_t nE_torus = 0;
    int32_t u_words = 0;
    std::vector<int16_t> e_u;
    std::vector<int16_t> e_v;
    std::vector<int8_t>  e_bd;
    std::vector<int8_t>  e_sp;
    std::vector<int32_t> e_lid;
    std::vector<int8_t>  e_ku;
    std::vector<int8_t>  e_kv;
    std::vector<int16_t> e_bn_u;
    std::vector<int16_t> e_bn_v;
    std::vector<uint64_t> adj_u_bits;
    std::vector<uint8_t> dist_tab;
    int32_t v0_idx = 0;
    int32_t e0_A[5] = {0, 0, 0, 0, 0};
    int16_t n2i_v0[5] = {0, 0, 0, 0, 0};
};

namespace ymcore {

ym_slab_graph_t *slab_build_impl(int32_t T, int32_t D, const char *cache_dir);
void slab_free_impl(ym_slab_graph_t *g);

int slab_cw_f64_impl(
    const ym_slab_graph_t *g,
    double w4, double w5,
    const double mult_tt[5],
    int32_t max_iters, double tol,
    double *rho_ub_out,
    double *r_sw_ub_out,
    double *u_out,
    double *u_sum_pl_out,
    double *u_sum_tr_out);

int slab_propagate_f32_impl(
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

int slab_exact_cycles_dfs_impl(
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

int slab_section3_solve_impl(
    double beta,
    double c2, double M22, double E2, double cl2,
    double a_kp,
    ym_slab_sec3_res_t *res_out);

}
