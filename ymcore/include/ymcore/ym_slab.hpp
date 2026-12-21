#pragma once

#include "ymcore/ym_api.h"

#include <cstdint>
#include <vector>

struct ym_slab_graph_s {
    int32_t T = 12;
    int32_t D = 11;
    int32_t nO = 0;         // total switch-reset orbit states (depths 1..D)
    int64_t nnz = 0;        // transitions in full equivariant CSR (individual switch edges)
    int64_t nnz_cw = 0;     // transitions in collapsed CW CSR (parallel switch edges merged)
    int32_t n_cols = 0;     // 4 * T * T (576 for T=12): parity-split boundary nodes
    int32_t n_gp = 0;       // unique parity-flipping bn permutations
    int32_t loaded_from_cache = 0;

    // Transposed CSR (dst_row -> src_oi) for exact n_cols-col equivariant propagation
    std::vector<int32_t> csr_indptr;  // [nO + 1]
    std::vector<int32_t> csr_indices; // [nnz]
    std::vector<int16_t> csr_gp;      // [nnz]
    std::vector<int8_t>  csr_snext;   // [nnz] 0 = planar (s=4), 1 = trans (s=5)
    std::vector<int8_t>  csr_tt;      // [nnz] 0..4 transition type

    // Collapsed transposed CSR for fast 1-vector Collatz-Wielandt
    std::vector<int32_t> cw_indptr;   // [nO + 1]
    std::vector<int32_t> cw_indices;  // [nnz_cw]
    std::vector<int8_t>  cw_snext;    // [nnz_cw]
    std::vector<int8_t>  cw_tt;       // [nnz_cw]
    std::vector<float>   cw_mult;     // [nnz_cw]

    // Per-orbit metadata [nO]
    std::vector<int8_t>  orb_depth;   // 1..D
    std::vector<int8_t>  orb_is_tr;   // 0 = ends on rep_pl, 1 = ends on rep_tr

    // Parity-split inverse slot gather tables [n_gp * n_cols]:
    //   inv_slot_0to1: reading parity-0 (even) V -> writing parity-1 (odd) Vn
    //   inv_slot_1to0: reading parity-1 (odd)  V -> writing parity-0 (even) Vn
    std::vector<int16_t> inv_slot_0to1;
    std::vector<int16_t> inv_slot_1to0;

    // Seed & readout slots on Z_T^2 x [0,1]^2:
    int32_t slot_start_v0 = 0;     // parity-0 slot of bn((0,0,0,0), bid=0)
    int32_t slot_same_pl = 0;      // parity-1 slot of bn((1,0,0,0), bid=0)
    int32_t slot_oth_pl = 0;       // parity-1 slot of bn((1,0,0,0), bid=2)
    int32_t slot_same_tr = 0;      // parity-1 slot of bn((0,0,0,1), bid=0)
    int32_t slot_oth_tr = 0;       // parity-1 slot of bn((0,0,0,1), bid=3)

    // Finite-torus Z_T^2 x [0,1]^2 directed-edge graph for exact short-cycle DFS (m = 4..12)
    // and spin-1 / spin-3/2 closed-loop bounds
    int32_t nV = 0;                // 4 * T * T (576 for T=12)
    int32_t n_bn = 0;              // 8 * T * T (1152 for T=12)
    int32_t n_links = 0;           // 12 * T * T (1728 for T=12)
    int32_t nE_torus = 0;          // 40 * T * T (5760 for T=12)
    int32_t u_words = 0;
    std::vector<int16_t> e_u;
    std::vector<int16_t> e_v;
    std::vector<int8_t>  e_bd;
    std::vector<int8_t>  e_sp;     // 4 or 5
    std::vector<int32_t> e_lid;
    std::vector<int8_t>  e_ku;     // all 2
    std::vector<int8_t>  e_kv;     // all 2
    std::vector<int16_t> e_bn_u;
    std::vector<int16_t> e_bn_v;
    std::vector<uint64_t> adj_u_bits; // [n_links * u_words]
    std::vector<uint8_t> dist_tab;    // [nV * nV]
    int32_t v0_idx = 0;
    int32_t e0_A[5] = {0, 0, 0, 0, 0};     // 5 outgoing edges of (v0, bid=0): 4 planar + 1 trans
    int16_t n2i_v0[5] = {0, 0, 0, 0, 0};   // neighbor vertex of each e0_A[j]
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
    const double g_nosw[2],  // [0] = pl-pl, [1] = pl-tr
    const double g_sw[3],    // [0] = pl-pl, [1] = pl-tr, [2] = tr-tr
    const double Fch_m[4],
    const double Fch_s[4],
    double sw_m, double sw_s,
    const double lam12_s[2], // [0] = s=4, [1] = s=5
    const double lam_raw[2], // [0] = s=4, [1] = s=5
    const double sq4_tab_15[15],
    const double u3_tab_10[10],
    ym_slab_dfs_res_t *res_out);

int slab_section3_solve_impl(
    double beta,
    double c2, double M22, double E2, double cl2,
    double a_kp,
    ym_slab_sec3_res_t *res_out);

} // namespace ymcore
