#include "ymcore/ym_transfer.hpp"
#include "ymcore/ym_pool.hpp"

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstring>
#include <vector>

struct ym_transfer_ctx_s {
    const ym_symgraph_t *g = nullptr;
    int active_backend = YM_BACKEND_CPU;
    ymcore::MetalTransferState *metal = nullptr;
};

namespace ymcore {

/* ============================================================================
 * CPU NEON Hardware-Directed Equivariant Propagation Session
 * ============================================================================ */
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
    double *wall_sec_out) {

    if (!g || M_exact < 10 || (M_exact & 1)) return -1;
    auto t0 = std::chrono::steady_clock::now();

    const int32_t n_rows = g->n_orb7;
    const int64_t nnz = g->nnz7;
    const int32_t nE = g->nE;
    const int32_t n_ec = g->n_uniq_ec;
    const size_t act_words = (static_cast<size_t>(n_rows) + 31u) / 32u;

    const int32_t eff_rmode = (rigor_mode == YM_MODE_EXPLORE) ? 0 : rmode;
    const double gfac = (eff_rmode > 0) ? (1.0 + 1e-13) : (eff_rmode < 0 ? (1.0 - 1e-13) : 1.0);
    const double ro_guard = (eff_rmode > 0) ? (1.0 + 1e-14) : (eff_rmode < 0 ? (1.0 - 1e-14) : 1.0);

    auto &pool = ThreadPool::instance();
    const int nt = pool.num_threads();

    std::vector<float> data32(static_cast<size_t>(nnz));
    {
        std::vector<double> q64(static_cast<size_t>(nnz));
        const int32_t *ord = g->ord_dst.data();
        pool.parallel_for(nnz, 32768, [&](int, int64_t b0, int64_t b1) {
            for (int64_t k = b0; k < b1; ++k) q64[k] = q_dat[ord[k]] * gfac;
            ym_cast_f64_to_f32_directed_range(
                static_cast<size_t>(b0), static_cast<size_t>(b1),
                eff_rmode, q64.data(), data32.data());
        });
    }

    std::vector<double> lw64(static_cast<size_t>(n_rows));
    for (int32_t i = 0; i < n_rows; ++i) lw64[i] = lw[i] * gfac;

    std::memset(X0_out, 0, static_cast<size_t>(n_rows) * static_cast<size_t>(n_ec) * sizeof(double));
    std::memset(X1_out, 0, static_cast<size_t>(n_rows) * static_cast<size_t>(n_ec) * sizeof(double));

    std::vector<float> V(static_cast<size_t>(n_rows) * 192u, 0.0f);
    std::vector<float> Vn(static_cast<size_t>(n_rows) * 192u, 0.0f);
    std::vector<uint32_t> act0(act_words, 0), act1(act_words, 0);
    std::vector<double> t_sums(static_cast<size_t>(nt) * 9u * 192u);
    double sums_9[9 * 192];

    const bool use_coset = (g->coset_blocks_valid != 0 && g->nG_half == 192);

    for (int32_t ec_i = 0; ec_i < n_ec; ++ec_i) {
        int32_t ec = g->uniq_last_e[ec_i];
        float *curV = V.data();
        float *nxtV = Vn.data();
        uint32_t *curAct = act0.data();
        uint32_t *nxtAct = act1.data();

        symgraph_init5_and_lift_f32(
            g, ec_i, eff_rmode, lw64.data(), w_e_base, sw_b, g_nosw, g_sw,
            curV, curAct);

        int32_t ro_slot = 0;
        for (int32_t m_cur = 8; m_cur <= M_exact; ++m_cur) {
            std::memset(nxtAct, 0, act_words * sizeof(uint32_t));
            int32_t st_p = (g->e_par[ec] ^ (m_cur - 1)) & 1;
            const uint32_t *a_in = (m_cur <= 17) ? curAct : nullptr;
            uint32_t *a_out = (m_cur <= 17) ? nxtAct : nullptr;

            pool.parallel_for(n_rows, 4096, [&](int, int64_t r0, int64_t r1) {
                if (use_coset) {
                    ym_spmm_192_coset_range_f32(
                        static_cast<int32_t>(r0), static_cast<int32_t>(r1),
                        st_p, eff_rmode,
                        g->csr_indptr.data(), g->csr_indices.data(), data32.data(),
                        g->csr_ep_base.data(),
                        g->blk_src.data(), g->blk_tbl_lo.data(), g->blk_tbl_hi.data(),
                        a_in, a_out, curV, nxtV);
                } else {
                    ym_spmm_perm_generic_range_f32(
                        static_cast<int32_t>(r0), static_cast<int32_t>(r1),
                        g->nG_half, st_p, eff_rmode,
                        g->csr_indptr.data(), g->csr_indices.data(), data32.data(),
                        g->csr_ep_base.data(), g->perms_flat.data(),
                        a_in, a_out, curV, nxtV);
                }
            });
            std::swap(curV, nxtV);
            std::swap(curAct, nxtAct);

            if (m_cur >= 10 && (m_cur & 1) == 0) {
                std::fill(t_sums.begin(), t_sums.end(), 0.0);
                pool.parallel_for(n_rows, 16384, [&](int tid, int64_t r0, int64_t r1) {
                    double loc[9 * 192];
                    ym_readout_9x192_range_f32(
                        static_cast<int32_t>(r0), static_cast<int32_t>(r1),
                        eff_rmode, g->ec_of_row_i32.data(), curV, loc);
                    ym_reduce_add_f64_directed(9u * 192u, eff_rmode, loc,
                                               t_sums.data() + static_cast<size_t>(tid) * 9u * 192u);
                });
                std::memset(sums_9, 0, sizeof(sums_9));
                for (int t = 0; t < nt; ++t) {
                    ym_reduce_add_f64_directed(9u * 192u, eff_rmode,
                                               t_sums.data() + static_cast<size_t>(t) * 9u * 192u,
                                               sums_9);
                }
                double *out_row = ex_readout_out + (static_cast<size_t>(ro_slot) * n_ec + ec_i) * static_cast<size_t>(nE);
                const auto &rm = g->ro_map[st_p];
                for (int32_t ej = 0; ej < nE; ++ej) {
                    const auto &re = rm[ej];
                    double val = 0.0;
                    const double *s_o = sums_9 + static_cast<size_t>(re.o_j) * 192u;
                    for (int16_t sl : re.slots) val += s_o[sl];
                    out_row[ej] = val * ro_guard;
                }
                ++ro_slot;
            }
        }

        // Final max/min projection & v_mix across 8 P-cores
        int32_t st_p_end = (g->e_par[ec] ^ (M_exact - 1)) & 1;
        std::vector<double> t_sp(nt, 0.0), t_vs(nt, 0.0);
        const int8_t *ep7 = g->e_par7.data();
        pool.parallel_for(n_rows, 16384, [&](int tid, int64_t r0, int64_t r1) {
            double sp = 0.0, vs = 0.0;
            for (int64_t r = r0; r < r1; ++r) {
                const float *vp = curV + static_cast<size_t>(r) * 192u;
                float ext = vp[0];
                double rsum = 0.0;
                if (rmode >= 0) {
                    for (int c = 0; c < 192; ++c) {
                        float v = vp[c];
                        if (v > ext) ext = v;
                        rsum += static_cast<double>(v);
                    }
                } else {
                    for (int c = 0; c < 192; ++c) {
                        float v = vp[c];
                        if (v < ext) ext = v;
                        rsum += static_cast<double>(v);
                    }
                }
                sp += static_cast<double>(ext);
                vs += rsum;
                if (((ep7[r] ^ st_p_end) & 1) == 0) {
                    X0_out[static_cast<size_t>(r) * n_ec + ec_i] = static_cast<double>(ext);
                } else {
                    X1_out[static_cast<size_t>(r) * n_ec + ec_i] = static_cast<double>(ext);
                }
            }
            t_sp[tid] += sp;
            t_vs[tid] += vs;
        });
        double sum_proj = 0.0, vsum = 0.0;
        for (int t = 0; t < nt; ++t) { sum_proj += t_sp[t]; vsum += t_vs[t]; }
        if (mix_rs_out) mix_rs_out[ec_i] = sum_proj * 192.0 / std::max(1e-30, vsum);
    }

    auto t1 = std::chrono::steady_clock::now();
    if (wall_sec_out) *wall_sec_out = std::chrono::duration<double>(t1 - t0).count();
    return 0;
}

/* ============================================================================
 * Parallel Collatz-Wielandt Spectral Radius Bound (with hardware FE_UPWARD!)
 * ============================================================================ */
int collatz_wielandt_f64_impl(
    int32_t n_rows,
    const int32_t *indptr, const int32_t *indices, const double *data,
    int32_t warmup_iters, int32_t max_iters, double tol,
    int32_t certified_upward,
    double *u_out, double *rho_out) {

    if (n_rows <= 0 || !indptr || !indices || !data || !u_out || !rho_out) return -1;
    auto &pool = ThreadPool::instance();
    const int nt = pool.num_threads();

    std::vector<double> u(static_cast<size_t>(n_rows), 1.0);
    std::vector<double> nu(static_cast<size_t>(n_rows), 0.0);
    std::vector<double> t_max(nt), t_rmin(nt), t_rmax(nt);

    for (int32_t it = 0; it < warmup_iters; ++it) {
        std::fill(t_max.begin(), t_max.end(), 0.0);
        pool.parallel_for(n_rows, 16384, [&](int tid, int64_t r0, int64_t r1) {
            ym_spmv_rn_range_f64(static_cast<int32_t>(r0), static_cast<int32_t>(r1),
                                 indptr, indices, data, u.data(), nu.data());
            double mx = t_max[tid];
            for (int64_t r = r0; r < r1; ++r) if (nu[r] > mx) mx = nu[r];
            t_max[tid] = mx;
        });
        double mx = 0.0;
        for (double v : t_max) if (v > mx) mx = v;
        if (mx <= 0.0) break;
        double inv = 1.0 / mx;
        pool.parallel_for(n_rows, 32768, [&](int, int64_t r0, int64_t r1) {
            for (int64_t r = r0; r < r1; ++r) u[r] = nu[r] * inv;
        });
    }

    for (int32_t it = 0; it < max_iters; ++it) {
        std::fill(t_max.begin(), t_max.end(), 0.0);
        std::fill(t_rmax.begin(), t_rmax.end(), 0.0);
        std::fill(t_rmin.begin(), t_rmin.end(), 1e300);
        pool.parallel_for(n_rows, 16384, [&](int tid, int64_t r0, int64_t r1) {
            ym_spmv_rn_range_f64(static_cast<int32_t>(r0), static_cast<int32_t>(r1),
                                 indptr, indices, data, u.data(), nu.data());
            double mx = t_max[tid], rmx = t_rmax[tid], rmn = t_rmin[tid];
            for (int64_t r = r0; r < r1; ++r) {
                double v = nu[r];
                if (v > mx) mx = v;
                if (u[r] > 0.0) {
                    double q = v / u[r];
                    if (q > rmx) rmx = q;
                    if (q < rmn) rmn = q;
                }
            }
            t_max[tid] = mx; t_rmax[tid] = rmx; t_rmin[tid] = rmn;
        });
        double mx = 0.0, rmx = 0.0, rmn = 1e300;
        for (int t = 0; t < nt; ++t) {
            if (t_max[t] > mx) mx = t_max[t];
            if (t_rmax[t] > rmx) rmx = t_rmax[t];
            if (t_rmin[t] < rmn) rmn = t_rmin[t];
        }
        if (mx > 0.0) {
            double inv = 1.0 / mx;
            pool.parallel_for(n_rows, 32768, [&](int, int64_t r0, int64_t r1) {
                for (int64_t r = r0; r < r1; ++r) u[r] = nu[r] * inv;
            });
        }
        if (rmx - rmn < tol) break;
    }

    // Final certified Collatz-Wielandt upper bound max((M u)_i / u_i) under hardware FE_UPWARD!
    std::fill(t_rmax.begin(), t_rmax.end(), 0.0);
    pool.parallel_for(n_rows, 16384, [&](int tid, int64_t r0, int64_t r1) {
        double rmx;
        if (certified_upward) {
            rmx = ym_spmv_cw_ratio_upward_range_f64(
                static_cast<int32_t>(r0), static_cast<int32_t>(r1),
                indptr, indices, data, u.data(), nullptr);
        } else {
            ym_spmv_rn_range_f64(static_cast<int32_t>(r0), static_cast<int32_t>(r1),
                                 indptr, indices, data, u.data(), nu.data());
            rmx = 0.0;
            for (int64_t r = r0; r < r1; ++r) {
                if (u[r] > 0.0) {
                    double q = nu[r] / u[r];
                    if (q > rmx) rmx = q;
                }
            }
        }
        if (rmx > t_rmax[tid]) t_rmax[tid] = rmx;
    });

    double rho = 0.0;
    for (double v : t_rmax) if (v > rho) rho = v;
    std::memcpy(u_out, u.data(), static_cast<size_t>(n_rows) * sizeof(double));
    *rho_out = rho + 1e-12;
    return 0;
}

/* ============================================================================
 * Hardware-Directed Tail Propagation Session (float64 NEON + fused R_orb7 readout)
 * ============================================================================ */
int propagate_tail_f64_session_impl(
    const ym_symgraph_t *g,
    int32_t M_exact, int32_t M_q_end, int32_t rmode,
    const double *q_dat,
    double *X0_inout, double *X1_inout,
    double *by_m_r0_out, double *by_m_r1_out) {

    if (!g || M_q_end < M_exact) return -1;
    const int32_t n_rows = g->n_orb7;
    const int64_t nnz = g->nnz7;
    const int32_t n_ec = g->n_uniq_ec; // 9
    const double gfac = (rmode > 0) ? (1.0 + 1e-14) : (rmode < 0 ? (1.0 - 1e-14) : 1.0);

    auto &pool = ThreadPool::instance();
    const int nt = pool.num_threads();

    std::vector<double> d64(static_cast<size_t>(nnz));
    const int32_t *ord = g->ord_dst.data();
    pool.parallel_for(nnz, 32768, [&](int, int64_t b0, int64_t b1) {
        for (int64_t k = b0; k < b1; ++k) d64[k] = q_dat[ord[k]] * gfac;
    });

    std::vector<double> buf0(static_cast<size_t>(n_rows) * n_ec);
    std::vector<double> buf1(static_cast<size_t>(n_rows) * n_ec);
    double *cur0 = X0_inout, *cur1 = X1_inout;
    double *nxt0 = buf0.data(), *nxt1 = buf1.data();

    const int32_t *ecor = g->ec_of_row_i32.data();
    const double *stab = g->e_stab_sz.data();
    std::vector<double> t_r0(static_cast<size_t>(nt) * n_ec * n_ec);
    std::vector<double> t_r1(static_cast<size_t>(nt) * n_ec * n_ec);

    int32_t out_idx = 0;
    for (int32_t m_cur = M_exact + 1; m_cur <= M_q_end; ++m_cur) {
        pool.parallel_for(n_rows, 8192, [&](int, int64_t r0, int64_t r1) {
            ym_tail_step_range_f64(
                static_cast<int32_t>(r0), static_cast<int32_t>(r1), n_ec, rmode,
                g->csr_indptr.data(), g->csr_indices.data(), g->csr_hp.data(),
                d64.data(), cur0, cur1, nxt0, nxt1);
        });
        std::swap(cur0, nxt0);
        std::swap(cur1, nxt1);

        if ((m_cur & 1) == 0) {
            // Fused parallel R_orb7 @ X0 and R_orb7 @ X1:
            // Note (R_orb7 @ X).T[src_ec, dst_ec] = stab[dst_ec] * sum_{row: ec_of_row[row]==dst_ec} X[row, src_ec]
            std::fill(t_r0.begin(), t_r0.end(), 0.0);
            std::fill(t_r1.begin(), t_r1.end(), 0.0);
            pool.parallel_for(n_rows, 16384, [&](int tid, int64_t r0, int64_t r1) {
                double *l0 = t_r0.data() + static_cast<size_t>(tid) * n_ec * n_ec;
                double *l1 = t_r1.data() + static_cast<size_t>(tid) * n_ec * n_ec;
                for (int64_t r = r0; r < r1; ++r) {
                    int32_t dst_ec = ecor[r];
                    const double *x0r = cur0 + static_cast<size_t>(r) * n_ec;
                    const double *x1r = cur1 + static_cast<size_t>(r) * n_ec;
                    for (int32_t src_ec = 0; src_ec < n_ec; ++src_ec) {
                        l0[src_ec * n_ec + dst_ec] += x0r[src_ec];
                        l1[src_ec * n_ec + dst_ec] += x1r[src_ec];
                    }
                }
            });
            double *o0 = by_m_r0_out + static_cast<size_t>(out_idx) * n_ec * n_ec;
            double *o1 = by_m_r1_out + static_cast<size_t>(out_idx) * n_ec * n_ec;
            std::memset(o0, 0, static_cast<size_t>(n_ec) * n_ec * sizeof(double));
            std::memset(o1, 0, static_cast<size_t>(n_ec) * n_ec * sizeof(double));
            for (int t = 0; t < nt; ++t) {
                const double *l0 = t_r0.data() + static_cast<size_t>(t) * n_ec * n_ec;
                const double *l1 = t_r1.data() + static_cast<size_t>(t) * n_ec * n_ec;
                for (int k = 0; k < n_ec * n_ec; ++k) {
                    o0[k] += l0[k];
                    o1[k] += l1[k];
                }
            }
            for (int32_t src_ec = 0; src_ec < n_ec; ++src_ec) {
                for (int32_t dst_ec = 0; dst_ec < n_ec; ++dst_ec) {
                    double fac = stab[dst_ec] * gfac;
                    o0[src_ec * n_ec + dst_ec] *= fac;
                    o1[src_ec * n_ec + dst_ec] *= fac;
                }
            }
            ++out_idx;
        }
    }

    // Ensure final state lands back in X0_inout / X1_inout
    if (cur0 != X0_inout) {
        std::memcpy(X0_inout, cur0, static_cast<size_t>(n_rows) * n_ec * sizeof(double));
        std::memcpy(X1_inout, cur1, static_cast<size_t>(n_rows) * n_ec * sizeof(double));
    }
    return 0;
}

} // namespace ymcore

extern "C" {

ym_transfer_ctx_t *ym_transfer_create(const ym_symgraph_t *g, int backend) {
    if (!g) return nullptr;
    auto *ctx = new ym_transfer_ctx_t();
    ctx->g = g;
    if (backend == YM_BACKEND_AUTO || backend == YM_BACKEND_METAL) {
        ctx->metal = ymcore::metal_transfer_create(g);
        if (ctx->metal) {
            ctx->active_backend = YM_BACKEND_METAL;
            return ctx;
        }
        if (backend == YM_BACKEND_METAL) {
            delete ctx;
            return nullptr;
        }
    }
    ctx->active_backend = YM_BACKEND_CPU;
    return ctx;
}

void ym_transfer_free(ym_transfer_ctx_t *ctx) {
    if (!ctx) return;
    if (ctx->metal) ymcore::metal_transfer_free(ctx->metal);
    delete ctx;
}

int ym_transfer_active_backend(const ym_transfer_ctx_t *ctx) {
    return ctx ? ctx->active_backend : YM_BACKEND_CPU;
}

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
    double *wall_sec_out) {

    if (!ctx || !ctx->g) return -1;
    bool want_gpu = (rigor_mode != YM_MODE_CERT_CPU) && (ctx->metal != nullptr);
    if (want_gpu) {
        return ymcore::metal_propagate_192_session(
            ctx->metal, ctx->g, M_exact, rmode, rigor_mode,
            q_dat, lw, w_e_base, sw_b, g_nosw, g_sw,
            ex_readout_out, X0_out, X1_out, mix_rs_out, wall_sec_out);
    }
    return ymcore::cpu_propagate_192_session(
        ctx->g, M_exact, rmode, rigor_mode,
        q_dat, lw, w_e_base, sw_b, g_nosw, g_sw,
        ex_readout_out, X0_out, X1_out, mix_rs_out, wall_sec_out);
}

} // extern "C"
