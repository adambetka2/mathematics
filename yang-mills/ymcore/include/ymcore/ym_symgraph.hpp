#pragma once

#include "ymcore/ym_api.h"

#include <cstdint>
#include <string>
#include <vector>

struct ym_symgraph_s {
    int32_t L = 4;
    int32_t mem_depth = 7;
    int32_t nE = 0;
    int32_t nG = 384;
    int32_t nG_half = 192;
    int32_t n_uniq_ec = 0;
    int32_t n_orb5 = 0;
    int32_t n_orb7 = 0;
    int64_t nnz7 = 0;
    int32_t n_scc7 = 0;
    int64_t nnz_scc7 = 0;
    int32_t coset_block_size = 8;
    int32_t reordered_bfs = 0;
    int32_t loaded_from_cache = 0;

    std::vector<int32_t> csr_indptr;
    std::vector<int32_t> csr_indices;
    std::vector<int16_t> csr_ep_base;
    std::vector<int8_t>  csr_hp;
    std::vector<int32_t> ord_dst;

    std::vector<int32_t> q_rows7;
    std::vector<int32_t> q_cols7;
    std::vector<int16_t> q_se7;
    std::vector<int8_t>  q_sw7;
    std::vector<int16_t> q_gc7;

    std::vector<int32_t> lift_oi5;
    std::vector<int16_t> lift_gpre;
    std::vector<double>  lift_srat;
    std::vector<int32_t> lift_e4;
    std::vector<int8_t>  lift_sw1;
    std::vector<int32_t> lift_e5;
    std::vector<int8_t>  lift_sw2;
    std::vector<int16_t> last_e_orb7;
    std::vector<int8_t>  last_e_orb7_ecidx;
    std::vector<int32_t> ec_of_row_i32;
    std::vector<int8_t>  e_par7;

    std::vector<int8_t>  in_scc7;
    std::vector<int32_t> scc_idx7;
    std::vector<int8_t>  edge_ok7;
    std::vector<int32_t> r_scc7;
    std::vector<int32_t> c_scc7;

    std::vector<int16_t> perms_flat;
    std::vector<int16_t> G_e;
    std::vector<int16_t> mul_tab;
    std::vector<int16_t> inv_tab;
    std::vector<int8_t>  g_par;
    std::vector<int16_t> slot192;
    std::vector<int16_t> G_p0;
    std::vector<int16_t> G_p1;
    std::vector<int8_t>  e_par;
    std::vector<int32_t> uniq_last_e;
    std::vector<int32_t> e_orb_idx;
    std::vector<int8_t>  e_req_par;
    std::vector<double>  e_stab_sz;
    std::vector<int8_t>  e_ku;
    std::vector<int8_t>  e_kv;
    std::vector<int8_t>  e_lt;
    std::vector<int8_t>  e_spl;
    std::vector<int16_t> e_u;
    std::vector<int16_t> e_v;
    std::vector<int8_t>  e_bd;
    std::vector<int16_t> e_b6;
    std::vector<int16_t> e_b7;
    std::vector<int32_t> e_undir_lid;

    std::vector<std::vector<std::pair<int32_t, int8_t>>> adj_top;
    std::vector<std::vector<int16_t>> e_canon_gs;
    std::vector<std::vector<int16_t>> stabs5;
    std::vector<uint64_t> paths5_keys;
    std::vector<int32_t>  paths5_ids;

    struct LiftGroup {
        int8_t ep;
        std::vector<int32_t> idx;
        std::vector<int32_t> oi5;
        int16_t gs0[192];
        int16_t gs1[192];
    };
    std::vector<LiftGroup> lift_groups;

    struct RoEntry {
        int32_t o_j;
        std::vector<int16_t> slots;
    };
    std::vector<RoEntry> ro_map[2];

    int32_t coset_blocks_valid = 0;
    std::vector<uint8_t> blk_src;
    std::vector<uint8_t> blk_tbl_lo;
    std::vector<uint8_t> blk_tbl_hi;

    int32_t n_undir_links = 0;
    std::vector<std::vector<int32_t>> adj_q_undir;
};

namespace ymcore {

ym_symgraph_t *symgraph_build_hypercube_no8_impl(
    int L, int mem_depth, const char *cache_dir, int reorder_bfs);

int symgraph_init5_and_lift_f32(
    const ym_symgraph_t *g,
    int32_t ec_i, int32_t rmode,
    const double *lw64,
    const double *w_e_base, const double *sw_b,
    const double *g_nosw, const double *g_sw,
    float *V_out, uint32_t *active_out);

int symgraph_short_loops_468_impl(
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

int symgraph_exact_cycles_dfs_impl(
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

}
