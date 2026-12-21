#include "ymcore/ym_symgraph.hpp"
#include "ymcore/ym_directed_dfs.h"
#include "ymcore/ym_pool.hpp"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <numeric>
#include <queue>
#include <sys/stat.h>
#include <unordered_map>
#include <vector>

namespace ymcore {

/* ============================================================================
 * Bit-packed 7-edge canonical path key (128-bit big-endian lexicographic order)
 * ============================================================================ */
struct Key128 {
    uint64_t hi; // e0<<48 | e1<<32 | e2<<16 | e3
    uint64_t lo; // e4<<32 | e5<<16 | e6

    bool operator==(const Key128 &o) const noexcept { return hi == o.hi && lo == o.lo; }
    bool operator<(const Key128 &o) const noexcept {
        return (hi < o.hi) || (hi == o.hi && lo < o.lo);
    }
};

static inline Key128 pack5(uint16_t e0, uint16_t e1, uint16_t e2, uint16_t e3, uint16_t e4) {
    return {(uint64_t(e0) << 48) | (uint64_t(e1) << 32) | (uint64_t(e2) << 16) | uint64_t(e3),
            uint64_t(e4) << 32};
}

static inline Key128 pack6(uint16_t e0, uint16_t e1, uint16_t e2, uint16_t e3, uint16_t e4, uint16_t e5) {
    return {(uint64_t(e0) << 48) | (uint64_t(e1) << 32) | (uint64_t(e2) << 16) | uint64_t(e3),
            (uint64_t(e4) << 32) | (uint64_t(e5) << 16)};
}

static inline Key128 pack7(uint16_t e0, uint16_t e1, uint16_t e2, uint16_t e3, uint16_t e4, uint16_t e5, uint16_t e6) {
    return {(uint64_t(e0) << 48) | (uint64_t(e1) << 32) | (uint64_t(e2) << 16) | uint64_t(e3),
            (uint64_t(e4) << 32) | (uint64_t(e5) << 16) | uint64_t(e6)};
}

static inline void unpack7(const Key128 &k, uint16_t out[7]) {
    out[0] = static_cast<uint16_t>((k.hi >> 48) & 0xFFFFu);
    out[1] = static_cast<uint16_t>((k.hi >> 32) & 0xFFFFu);
    out[2] = static_cast<uint16_t>((k.hi >> 16) & 0xFFFFu);
    out[3] = static_cast<uint16_t>(k.hi & 0xFFFFu);
    out[4] = static_cast<uint16_t>((k.lo >> 32) & 0xFFFFu);
    out[5] = static_cast<uint16_t>((k.lo >> 16) & 0xFFFFu);
    out[6] = static_cast<uint16_t>(k.lo & 0xFFFFu);
}

static inline void unpack6(const Key128 &k, uint16_t out[6]) {
    out[0] = static_cast<uint16_t>((k.hi >> 48) & 0xFFFFu);
    out[1] = static_cast<uint16_t>((k.hi >> 32) & 0xFFFFu);
    out[2] = static_cast<uint16_t>((k.hi >> 16) & 0xFFFFu);
    out[3] = static_cast<uint16_t>(k.hi & 0xFFFFu);
    out[4] = static_cast<uint16_t>((k.lo >> 32) & 0xFFFFu);
    out[5] = static_cast<uint16_t>((k.lo >> 16) & 0xFFFFu);
}

// Fast open-addressed hash map Key128 -> int32_t (4M slots = 96 MB for 1.56M entries!)
class FlatKeyMap {
public:
    void build(const std::vector<Key128> &keys) {
        size_t cap = 1;
        while (cap < keys.size() * 2 + 64) cap <<= 1;
        mask_ = cap - 1;
        keys_.assign(cap, {UINT64_MAX, UINT64_MAX});
        vals_.assign(cap, -1);
        for (int32_t i = 0; i < static_cast<int32_t>(keys.size()); ++i) {
            size_t slot = hash(keys[i]) & mask_;
            while (vals_[slot] != -1) slot = (slot + 1) & mask_;
            keys_[slot] = keys[i];
            vals_[slot] = i;
        }
    }

    inline int32_t find(const Key128 &k) const noexcept {
        size_t slot = hash(k) & mask_;
        while (vals_[slot] != -1) {
            if (keys_[slot] == k) return vals_[slot];
            slot = (slot + 1) & mask_;
        }
        return -1;
    }

private:
    static inline uint64_t hash(const Key128 &k) noexcept {
        uint64_t x = k.hi ^ (k.lo * 0x9e3779b97f4a7c15ULL);
        x ^= x >> 30;
        x *= 0xbf58476d1ce4e5b9ULL;
        x ^= x >> 27;
        x *= 0x94d049bb133111ebULL;
        return x ^ (x >> 31);
    }

    size_t mask_ = 0;
    std::vector<Key128> keys_;
    std::vector<int32_t> vals_;
};

/* ============================================================================
 * Iterative Tarjan Strongly Connected Components (stack-safe for 1.56M nodes)
 * ============================================================================ */
static void tarjan_scc(int32_t n, const std::vector<int32_t> &indptr,
                       const std::vector<int32_t> &indices,
                       std::vector<int32_t> &comp_out, int32_t &n_comps_out) {
    std::vector<int32_t> disc(n, -1), low(n, 0);
    std::vector<int8_t> on_stk(n, 0);
    std::vector<int32_t> tarj_stk;
    tarj_stk.reserve(n);
    comp_out.assign(n, -1);

    struct Frame { int32_t u; int32_t p; };
    std::vector<Frame> call_stk;
    call_stk.reserve(n);

    int32_t timer = 0, n_comps = 0;
    for (int32_t root = 0; root < n; ++root) {
        if (disc[root] != -1) continue;
        disc[root] = low[root] = timer++;
        tarj_stk.push_back(root);
        on_stk[root] = 1;
        call_stk.push_back({root, indptr[root]});

        while (!call_stk.empty()) {
            auto &f = call_stk.back();
            int32_t u = f.u;
            if (f.p < indptr[u + 1]) {
                int32_t v = indices[f.p++];
                if (disc[v] == -1) {
                    disc[v] = low[v] = timer++;
                    tarj_stk.push_back(v);
                    on_stk[v] = 1;
                    call_stk.push_back({v, indptr[v]});
                } else if (on_stk[v]) {
                    if (disc[v] < low[u]) low[u] = disc[v];
                }
            } else {
                call_stk.pop_back();
                if (!call_stk.empty()) {
                    int32_t par = call_stk.back().u;
                    if (low[u] < low[par]) low[par] = low[u];
                }
                if (low[u] == disc[u]) {
                    for (;;) {
                        int32_t w = tarj_stk.back();
                        tarj_stk.pop_back();
                        on_stk[w] = 0;
                        comp_out[w] = n_comps;
                        if (w == u) break;
                    }
                    ++n_comps;
                }
            }
        }
    }
    n_comps_out = n_comps;
}

/* ============================================================================
 * Compile 8-wide N_0-coset block permutation tables for NEON vqtbl2q_u8
 * ============================================================================ */
static void compile_coset_blocks(ym_symgraph_t *g) {
    const int nP = 2 * g->nG;
    const int K = g->nG_half; // 192
    if (K != 192) {
        g->coset_blocks_valid = 0;
        return;
    }
    const int nB = K / 8; // 24
    g->blk_src.assign(static_cast<size_t>(nP) * nB, 0);
    g->blk_tbl_lo.assign(static_cast<size_t>(nP) * nB * 16, 0);
    g->blk_tbl_hi.assign(static_cast<size_t>(nP) * nB * 16, 0);

    bool ok = true;
    for (int pid = 0; pid < nP && ok; ++pid) {
        const int16_t *pm = g->perms_flat.data() + static_cast<size_t>(pid) * K;
        for (int b = 0; b < nB; ++b) {
            int dst0 = pm[b * 8];
            int sb = dst0 >> 3;
            uint8_t *tlo = g->blk_tbl_lo.data() + (static_cast<size_t>(pid) * nB + b) * 16;
            uint8_t *thi = g->blk_tbl_hi.data() + (static_cast<size_t>(pid) * nB + b) * 16;
            g->blk_src[static_cast<size_t>(pid) * nB + b] = static_cast<uint8_t>(sb);
            for (int lane = 0; lane < 8; ++lane) {
                int src_c = pm[b * 8 + lane];
                if ((src_c >> 3) != sb) {
                    ok = false;
                    break;
                }
                int sub = src_c & 7; // 0..7 within the 32-byte (8-float) block
                uint8_t *dst_tbl = (lane < 4) ? tlo : thi;
                int l4 = lane & 3;
                for (int byte = 0; byte < 4; ++byte) {
                    dst_tbl[l4 * 4 + byte] = static_cast<uint8_t>(sub * 4 + byte);
                }
            }
            if (!ok) break;
        }
    }
    g->coset_blocks_valid = ok ? 1 : 0;
}

/* ============================================================================
 * Build internal helper tables (lift_groups, ro_map, coset blocks) from core vectors
 * ============================================================================ */
static void finalize_derived_helpers(ym_symgraph_t *g) {
    const int nE = g->nE;
    const int nG = g->nG;
    const int n_orb7 = g->n_orb7;

    // 1. lift_groups grouped by (lift_gpre * 2 + e_par7)
    std::vector<std::vector<int32_t>> buckets(static_cast<size_t>(nG) * 2);
    for (int32_t i = 0; i < n_orb7; ++i) {
        int key = static_cast<int>(g->lift_gpre[i]) * 2 + static_cast<int>(g->e_par7[i]);
        buckets[key].push_back(i);
    }
    g->lift_groups.clear();
    for (int key = 0; key < nG * 2; ++key) {
        if (buckets[key].empty()) continue;
        ym_symgraph_s::LiftGroup lg;
        int gp = key >> 1;
        lg.ep = static_cast<int8_t>(key & 1);
        lg.idx = std::move(buckets[key]);
        lg.oi5.resize(lg.idx.size());
        for (size_t k = 0; k < lg.idx.size(); ++k) lg.oi5[k] = g->lift_oi5[lg.idx[k]];
        int inv_gp = g->inv_tab[gp];
        for (int c = 0; c < 192; ++c) {
            lg.gs0[c] = g->mul_tab[static_cast<size_t>(g->G_p0[c]) * nG + inv_gp];
            lg.gs1[c] = g->mul_tab[static_cast<size_t>(g->G_p1[c]) * nG + inv_gp];
        }
        g->lift_groups.push_back(std::move(lg));
    }

    // 2. ro_map[st_p][ej]
    std::vector<int8_t> ep_by_ec(g->n_uniq_ec);
    for (int k = 0; k < g->n_uniq_ec; ++k) ep_by_ec[k] = g->e_par[g->uniq_last_e[k]];
    for (int st_p = 0; st_p < 2; ++st_p) {
        g->ro_map[st_p].resize(nE);
        for (int ej = 0; ej < nE; ++ej) {
            int o_j = g->e_orb_idx[ej];
            int p_j = ep_by_ec[o_j] ^ st_p;
            g->ro_map[st_p][ej].o_j = o_j;
            g->ro_map[st_p][ej].slots.clear();
            for (int16_t gc : g->e_canon_gs[ej]) {
                int16_t gi = g->inv_tab[gc];
                if (g->g_par[gi] == p_j) {
                    g->ro_map[st_p][ej].slots.push_back(g->slot192[gi]);
                }
            }
        }
    }

    // 3. Compile 8-wide coset SIMD tables
    compile_coset_blocks(g);
}

/* ============================================================================
 * Binary Cache Save / Load (versioned magic header)
 * ============================================================================ */
static constexpr uint64_t YMG_MAGIC = 0x594D47344E4F3802ULL; // "YMG4NO8\x02"

template <typename T>
static bool write_vec(FILE *fp, const std::vector<T> &v) {
    uint64_t n = v.size();
    if (fwrite(&n, sizeof(n), 1, fp) != 1) return false;
    if (n > 0 && fwrite(v.data(), sizeof(T), n, fp) != n) return false;
    return true;
}

template <typename T>
static bool read_vec(FILE *fp, std::vector<T> &v) {
    uint64_t n = 0;
    if (fread(&n, sizeof(n), 1, fp) != 1) return false;
    v.resize(static_cast<size_t>(n));
    if (n > 0 && fread(v.data(), sizeof(T), n, fp) != n) return false;
    return true;
}

static bool save_cache(const std::string &path, const ym_symgraph_t *g) {
    std::string tmp = path + ".tmp";
    FILE *fp = std::fopen(tmp.c_str(), "wb");
    if (!fp) return false;
    uint64_t magic = YMG_MAGIC;
    int32_t hdr[10] = {g->L, g->mem_depth, g->nE, g->nG, g->nG_half,
                       g->n_uniq_ec, g->n_orb5, g->n_orb7, g->n_scc7, g->reordered_bfs};
    int64_t hdr64[2] = {g->nnz7, g->nnz_scc7};
    bool ok = (fwrite(&magic, sizeof(magic), 1, fp) == 1) &&
              (fwrite(hdr, sizeof(hdr), 1, fp) == 1) &&
              (fwrite(hdr64, sizeof(hdr64), 1, fp) == 1) &&
              write_vec(fp, g->csr_indptr) &&
              write_vec(fp, g->csr_indices) &&
              write_vec(fp, g->csr_ep_base) &&
              write_vec(fp, g->csr_hp) &&
              write_vec(fp, g->ord_dst) &&
              write_vec(fp, g->q_rows7) &&
              write_vec(fp, g->q_cols7) &&
              write_vec(fp, g->q_se7) &&
              write_vec(fp, g->q_sw7) &&
              write_vec(fp, g->q_gc7) &&
              write_vec(fp, g->lift_oi5) &&
              write_vec(fp, g->lift_gpre) &&
              write_vec(fp, g->lift_srat) &&
              write_vec(fp, g->lift_e4) &&
              write_vec(fp, g->lift_sw1) &&
              write_vec(fp, g->lift_e5) &&
              write_vec(fp, g->lift_sw2) &&
              write_vec(fp, g->last_e_orb7) &&
              write_vec(fp, g->last_e_orb7_ecidx) &&
              write_vec(fp, g->ec_of_row_i32) &&
              write_vec(fp, g->e_par7) &&
              write_vec(fp, g->in_scc7) &&
              write_vec(fp, g->scc_idx7) &&
              write_vec(fp, g->edge_ok7) &&
              write_vec(fp, g->r_scc7) &&
              write_vec(fp, g->c_scc7) &&
              write_vec(fp, g->paths5_keys) &&
              write_vec(fp, g->paths5_ids);
    if (ok) {
        uint64_t n5 = g->stabs5.size();
        ok = (fwrite(&n5, sizeof(n5), 1, fp) == 1);
        for (size_t i = 0; ok && i < n5; ++i) ok = write_vec(fp, g->stabs5[i]);
    }
    std::fclose(fp);
    if (!ok) {
        std::remove(tmp.c_str());
        return false;
    }
    std::rename(tmp.c_str(), path.c_str());
    return true;
}

static bool load_cache(const std::string &path, ym_symgraph_t *g) {
    FILE *fp = std::fopen(path.c_str(), "rb");
    if (!fp) return false;
    uint64_t magic = 0;
    int32_t hdr[10] = {0};
    int64_t hdr64[2] = {0};
    if (fread(&magic, sizeof(magic), 1, fp) != 1 || magic != YMG_MAGIC) { std::fclose(fp); return false; }
    if (fread(hdr, sizeof(hdr), 1, fp) != 1 || fread(hdr64, sizeof(hdr64), 1, fp) != 1) { std::fclose(fp); return false; }
    if (hdr[0] != g->L || hdr[1] != g->mem_depth || hdr[2] != g->nE || hdr[9] != g->reordered_bfs) {
        std::fclose(fp);
        return false;
    }
    g->n_uniq_ec = hdr[5]; g->n_orb5 = hdr[6]; g->n_orb7 = hdr[7]; g->n_scc7 = hdr[8];
    g->nnz7 = hdr64[0]; g->nnz_scc7 = hdr64[1];
    bool ok = read_vec(fp, g->csr_indptr) &&
              read_vec(fp, g->csr_indices) &&
              read_vec(fp, g->csr_ep_base) &&
              read_vec(fp, g->csr_hp) &&
              read_vec(fp, g->ord_dst) &&
              read_vec(fp, g->q_rows7) &&
              read_vec(fp, g->q_cols7) &&
              read_vec(fp, g->q_se7) &&
              read_vec(fp, g->q_sw7) &&
              read_vec(fp, g->q_gc7) &&
              read_vec(fp, g->lift_oi5) &&
              read_vec(fp, g->lift_gpre) &&
              read_vec(fp, g->lift_srat) &&
              read_vec(fp, g->lift_e4) &&
              read_vec(fp, g->lift_sw1) &&
              read_vec(fp, g->lift_e5) &&
              read_vec(fp, g->lift_sw2) &&
              read_vec(fp, g->last_e_orb7) &&
              read_vec(fp, g->last_e_orb7_ecidx) &&
              read_vec(fp, g->ec_of_row_i32) &&
              read_vec(fp, g->e_par7) &&
              read_vec(fp, g->in_scc7) &&
              read_vec(fp, g->scc_idx7) &&
              read_vec(fp, g->edge_ok7) &&
              read_vec(fp, g->r_scc7) &&
              read_vec(fp, g->c_scc7) &&
              read_vec(fp, g->paths5_keys) &&
              read_vec(fp, g->paths5_ids);
    if (ok) {
        uint64_t n5 = 0;
        ok = (fread(&n5, sizeof(n5), 1, fp) == 1);
        if (ok) {
            g->stabs5.resize(static_cast<size_t>(n5));
            for (size_t i = 0; ok && i < n5; ++i) ok = read_vec(fp, g->stabs5[i]);
        }
    }
    std::fclose(fp);
    return ok;
}

/* ============================================================================
 * Main Builder: Hypercube [0, L-1]^4 B_4-Equivariant no-8-ALL Orbit Graph
 * ============================================================================ */
ym_symgraph_t *symgraph_build_hypercube_no8_impl(
    int L, int mem_depth, const char *cache_dir, int reorder_bfs) {
    if (L < 3 || L > 6 || mem_depth != 7) return nullptr;

    auto *g = new ym_symgraph_t();
    g->L = L;
    g->mem_depth = mem_depth;
    g->nG = 384;
    g->nG_half = 192;
    g->reordered_bfs = reorder_bfs ? 1 : 0;

    const int nV = L * L * L * L;
    auto v2i = [L](int x0, int x1, int x2, int x3) -> int {
        return ((x0 * L + x1) * L + x2) * L + x3;
    };
    auto i2v = [L](int vi, int out[4]) {
        out[3] = vi % L; vi /= L;
        out[2] = vi % L; vi /= L;
        out[1] = vi % L; vi /= L;
        out[0] = vi;
    };

    // 1. Undirected links & plaquette adjacency (matches audit_certificate.py Section 1 link_id!)
    std::vector<int32_t> undir_id(static_cast<size_t>(nV) * 4, -1);
    int32_t n_undir = 0;
    for (int x0 = 0; x0 < L; ++x0)
        for (int x1 = 0; x1 < L; ++x1)
            for (int x2 = 0; x2 < L; ++x2)
                for (int x3 = 0; x3 < L; ++x3) {
                    int u[4] = {x0, x1, x2, x3};
                    int ui = v2i(x0, x1, x2, x3);
                    for (int ax = 0; ax < 4; ++ax) {
                        if (u[ax] + 1 < L) undir_id[ui * 4 + ax] = n_undir++;
                    }
                }
    g->n_undir_links = n_undir;
    g->adj_q_undir.assign(n_undir, {});
    for (int x0 = 0; x0 < L; ++x0)
        for (int x1 = 0; x1 < L; ++x1)
            for (int x2 = 0; x2 < L; ++x2)
                for (int x3 = 0; x3 < L; ++x3) {
                    int u[4] = {x0, x1, x2, x3};
                    int ui = v2i(x0, x1, x2, x3);
                    for (int a = 0; a < 4; ++a) {
                        if (u[a] + 1 >= L) continue;
                        for (int b = a + 1; b < 4; ++b) {
                            if (u[b] + 1 >= L) continue;
                            int va[4] = {x0, x1, x2, x3}; va[a]++;
                            int vb[4] = {x0, x1, x2, x3}; vb[b]++;
                            int p[4] = {
                                undir_id[ui * 4 + a],
                                undir_id[v2i(va[0], va[1], va[2], va[3]) * 4 + b],
                                undir_id[v2i(vb[0], vb[1], vb[2], vb[3]) * 4 + a],
                                undir_id[ui * 4 + b]
                            };
                            for (int i = 0; i < 4; ++i)
                                for (int j = 0; j < 4; ++j)
                                    if (i != j) g->adj_q_undir[p[i]].push_back(p[j]);
                        }
                    }
                }
    for (auto &nb : g->adj_q_undir) {
        std::sort(nb.begin(), nb.end());
        nb.erase(std::unique(nb.begin(), nb.end()), nb.end());
    }

    // 2. Boundary faces & directed cl1_edges (exact same ordering as audit_certificate.py!)
    int bdirs[8][2];
    for (int mu = 0; mu < 4; ++mu) {
        bdirs[mu * 2 + 0][0] = mu; bdirs[mu * 2 + 0][1] = 0;
        bdirs[mu * 2 + 1][0] = mu; bdirs[mu * 2 + 1][1] = L - 1;
    }
    std::vector<int8_t> k_of(nV);
    for (int vi = 0; vi < nV; ++vi) {
        int c[4]; i2v(vi, c);
        int k = 0;
        for (int r = 0; r < 4; ++r) if (c[r] == 0 || c[r] == L - 1) ++k;
        k_of[vi] = static_cast<int8_t>(k);
    }
    std::vector<int16_t> bn_id(static_cast<size_t>(nV) * 8, -1);
    int16_t n_bn = 0;
    for (int bid = 0; bid < 8; ++bid) {
        int mu = bdirs[bid][0], side = bdirs[bid][1];
        for (int vi = 0; vi < nV; ++vi) {
            int c[4]; i2v(vi, c);
            if (c[mu] == side) bn_id[vi * 8 + bid] = n_bn++;
        }
    }

    auto lt_to_idx = [](int ku, int kv) -> int8_t {
        if (ku > kv) std::swap(ku, kv);
        if (ku == 1 && kv == 1) return 0;
        if (ku == 1 && kv == 2) return 1;
        if (ku == 2 && kv == 2) return 2;
        if (ku == 2 && kv == 3) return 3;
        if (ku == 3 && kv == 3) return 4;
        return 5; // (3, 4)
    };

    std::vector<std::vector<int32_t>> cl1_by_u(nV);
    std::unordered_map<uint64_t, int32_t> cl1_lookup;
    auto edge_key = [](int bid, int u, int v) -> uint64_t {
        return (uint64_t(bid) << 32) | (uint64_t(u) << 16) | uint64_t(v);
    };

    for (int bid = 0; bid < 8; ++bid) {
        int mu = bdirs[bid][0], side = bdirs[bid][1];
        for (int vi = 0; vi < nV; ++vi) {
            int v[4]; i2v(vi, v);
            if (v[mu] != side) continue;
            for (int ax = 0; ax < 4; ++ax) {
                if (ax == mu) continue;
                for (int st : {-1, 1}) {
                    int nv = v[ax] + st;
                    if (nv < 0 || nv >= L) continue;
                    int w[4] = {v[0], v[1], v[2], v[3]};
                    w[ax] = nv;
                    int wi = v2i(w[0], w[1], w[2], w[3]);
                    int s_pl = 0;
                    for (int r = 0; r < 4; ++r) {
                        if (r != ax) s_pl += (v[r] == 0 || v[r] == L - 1) ? 1 : 2;
                    }
                    int32_t eid = static_cast<int32_t>(g->e_u.size());
                    g->e_u.push_back(static_cast<int16_t>(vi));
                    g->e_v.push_back(static_cast<int16_t>(wi));
                    g->e_bd.push_back(static_cast<int8_t>(bid));
                    g->e_spl.push_back(static_cast<int8_t>(s_pl));
                    g->e_lt.push_back(lt_to_idx(k_of[vi], k_of[wi]));
                    g->e_ku.push_back(k_of[vi]);
                    g->e_kv.push_back(k_of[wi]);
                    g->e_b6.push_back(bn_id[vi * 8 + bid]);
                    g->e_b7.push_back(bn_id[wi * 8 + bid]);
                    g->e_par.push_back(static_cast<int8_t>((w[0] + w[1] + w[2] + w[3]) & 1));
                    int u_min_i = (vi < wi) ? vi : wi;
                    g->e_undir_lid.push_back(undir_id[u_min_i * 4 + ax]);
                    cl1_by_u[vi].push_back(eid);
                    cl1_lookup[edge_key(bid, vi, wi)] = eid;
                }
            }
        }
    }
    const int nE = static_cast<int>(g->e_u.size());
    g->nE = nE;

    g->adj_top.assign(nE, {});
    std::vector<std::vector<std::pair<int32_t, int8_t>>> rev_adj(nE);
    for (int ei = 0; ei < nE; ++ei) {
        int u = g->e_u[ei], v = g->e_v[ei], bd1 = g->e_bd[ei];
        for (int ej : cl1_by_u[v]) {
            if (g->e_v[ej] == u) continue;
            int8_t swf = (g->e_bd[ej] != bd1) ? 1 : 0;
            g->adj_top[ei].push_back({ej, swf});
            rev_adj[ej].push_back({ei, swf});
        }
    }

    // 3. Build hyperoctahedral group B_4 (order 384)
    struct GElem { std::array<int, 4> p; int f; }; // f is 4-bit mask (bit r = flips[r])
    std::vector<GElem> G_elems;
    G_elems.reserve(384);
    int G_id_map[24][16];
    std::array<int, 4> perms24[24];
    {
        std::array<int, 4> p = {0, 1, 2, 3};
        int pi = 0;
        do {
            perms24[pi] = p;
            for (int f = 0; f < 16; ++f) {
                int idx = static_cast<int>(G_elems.size());
                G_elems.push_back({p, f});
                G_id_map[pi][f] = idx;
            }
            ++pi;
        } while (std::next_permutation(p.begin(), p.end()));
    }
    auto find_perm_idx = [&](const std::array<int, 4> &p) -> int {
        for (int pi = 0; pi < 24; ++pi) if (perms24[pi] == p) return pi;
        return -1;
    };

    g->mul_tab.assign(384 * 384, 0);
    g->inv_tab.assign(384, 0);
    g->g_par.assign(384, 0);
    for (int a = 0; a < 384; ++a) {
        g->g_par[a] = static_cast<int8_t>(__builtin_popcount(G_elems[a].f) & 1);
        for (int b = 0; b < 384; ++b) {
            std::array<int, 4> pc;
            int fc = 0;
            for (int r = 0; r < 4; ++r) {
                int pa_r = G_elems[a].p[r];
                pc[r] = G_elems[b].p[pa_r];
                int fa_r = (G_elems[a].f >> r) & 1;
                int fb_par = (G_elems[b].f >> pa_r) & 1;
                fc |= ((fa_r ^ fb_par) << r);
            }
            int c = G_id_map[find_perm_idx(pc)][fc];
            g->mul_tab[a * 384 + b] = static_cast<int16_t>(c);
            if (c == 0) g->inv_tab[a] = static_cast<int16_t>(b);
        }
    }

    // Order G_p0 and G_p1 into 24 aligned 8-element left cosets of N_0 (normal subgroup!)
    const int n0_flips[8] = {0, 3, 5, 6, 9, 10, 12, 15};
    g->G_p0.resize(192);
    g->G_p1.resize(192);
    g->slot192.assign(384, -1);
    for (int pi = 0; pi < 24; ++pi) {
        int rep0 = G_id_map[pi][0];
        int rep1 = G_id_map[pi][1]; // flip bit 0 -> odd parity
        for (int k = 0; k < 8; ++k) {
            int nk = G_id_map[0][n0_flips[k]]; // (id, f_even[k])
            int g0 = g->mul_tab[rep0 * 384 + nk];
            int g1 = g->mul_tab[rep1 * 384 + nk];
            int slot = pi * 8 + k;
            g->G_p0[slot] = static_cast<int16_t>(g0);
            g->G_p1[slot] = static_cast<int16_t>(g1);
            g->slot192[g0] = static_cast<int16_t>(slot);
            g->slot192[g1] = static_cast<int16_t>(slot);
        }
    }

    // Build perms_flat[768 * 192]
    g->perms_flat.resize(768 * 192);
    for (int h = 0; h < 384; ++h) {
        int16_t *p0 = g->perms_flat.data() + (2 * h) * 192;
        int16_t *p1 = g->perms_flat.data() + (2 * h + 1) * 192;
        for (int c = 0; c < 192; ++c) {
            p0[c] = g->slot192[g->mul_tab[g->G_p0[c] * 384 + h]];
            p1[c] = g->slot192[g->mul_tab[g->G_p1[c] * 384 + h]];
        }
    }

    // Build G_e[384 * nE]
    g->G_e.resize(static_cast<size_t>(384) * nE);
    for (int gi = 0; gi < 384; ++gi) {
        const auto &pe = G_elems[gi].p;
        int fl = G_elems[gi].f;
        std::vector<int> vm(nV);
        for (int vi = 0; vi < nV; ++vi) {
            int c[4], nc[4];
            i2v(vi, c);
            for (int r = 0; r < 4; ++r) {
                int v = c[pe[r]];
                nc[r] = ((fl >> r) & 1) ? (L - 1 - v) : v;
            }
            vm[vi] = v2i(nc[0], nc[1], nc[2], nc[3]);
        }
        int bm[8];
        for (int bid = 0; bid < 8; ++bid) {
            int mu = bdirs[bid][0], side = bdirs[bid][1];
            int p_inv = 0;
            for (int r = 0; r < 4; ++r) if (pe[r] == mu) { p_inv = r; break; }
            int nside = ((fl >> p_inv) & 1) ? (L - 1 - side) : side;
            bm[bid] = p_inv * 2 + (nside == L - 1 ? 1 : 0);
        }
        int16_t *row = g->G_e.data() + static_cast<size_t>(gi) * nE;
        for (int ei = 0; ei < nE; ++ei) {
            row[ei] = static_cast<int16_t>(cl1_lookup[edge_key(bm[g->e_bd[ei]], vm[g->e_u[ei]], vm[g->e_v[ei]])]);
        }
    }

    std::vector<int32_t> e_canon_rep(nE);
    g->e_canon_gs.resize(nE);
    for (int ei = 0; ei < nE; ++ei) {
        int best = nE;
        for (int gi = 0; gi < 384; ++gi) {
            int v = g->G_e[static_cast<size_t>(gi) * nE + ei];
            if (v < best) best = v;
        }
        e_canon_rep[ei] = best;
        for (int gi = 0; gi < 384; ++gi) {
            if (g->G_e[static_cast<size_t>(gi) * nE + ei] == best) {
                g->e_canon_gs[ei].push_back(static_cast<int16_t>(gi));
            }
        }
    }
    g->uniq_last_e = e_canon_rep;
    std::sort(g->uniq_last_e.begin(), g->uniq_last_e.end());
    g->uniq_last_e.erase(std::unique(g->uniq_last_e.begin(), g->uniq_last_e.end()), g->uniq_last_e.end());
    g->n_uniq_ec = static_cast<int32_t>(g->uniq_last_e.size());

    std::vector<int32_t> ec_to_idx(nE, -1);
    for (int k = 0; k < g->n_uniq_ec; ++k) ec_to_idx[g->uniq_last_e[k]] = k;
    g->e_orb_idx.resize(nE);
    g->e_req_par.resize(nE);
    for (int ei = 0; ei < nE; ++ei) {
        g->e_orb_idx[ei] = ec_to_idx[e_canon_rep[ei]];
        g->e_req_par[ei] = static_cast<int8_t>(g->e_par[ei] ^ g->e_par[e_canon_rep[ei]]);
    }
    g->e_stab_sz.resize(g->n_uniq_ec);
    for (int k = 0; k < g->n_uniq_ec; ++k) {
        g->e_stab_sz[k] = static_cast<double>(g->e_canon_gs[g->uniq_last_e[k]].size());
    }

    // 4. Try binary cache!
    std::string cache_path;
    if (cache_dir && cache_dir[0] != '\0') {
        mkdir(cache_dir, 0755);
        char fn[256];
        std::snprintf(fn, sizeof(fn), "%s/ym_no8_L%d_m%d_bfs%d.ymg",
                      cache_dir, L, mem_depth, g->reordered_bfs);
        cache_path = fn;
        if (load_cache(cache_path, g)) {
            g->loaded_from_cache = 1;
            finalize_derived_helpers(g);
            return g;
        }
    }

    // Helper: fast pruned path canonizers
    const int16_t *Ge = g->G_e.data();
    auto canon_len = [&](const uint16_t *p, int len, uint16_t *out_best, int16_t &best_g) {
        best_g = -1;
        out_best[0] = 0xFFFFu;
        for (int16_t gi : g->e_canon_gs[p[len - 1]]) {
            const int16_t *row = Ge + static_cast<size_t>(gi) * nE;
            uint16_t c0 = static_cast<uint16_t>(row[p[0]]);
            if (c0 > out_best[0]) continue;
            bool better = (best_g < 0) || (c0 < out_best[0]);
            uint16_t tmp[7];
            tmp[0] = c0;
            bool worse = false;
            for (int r = 1; r < len; ++r) {
                tmp[r] = static_cast<uint16_t>(row[p[r]]);
                if (!better) {
                    if (tmp[r] < out_best[r]) better = true;
                    else if (tmp[r] > out_best[r]) { worse = true; break; }
                }
            }
            if (!worse && better) {
                for (int r = 0; r < len; ++r) out_best[r] = tmp[r];
                best_g = gi;
            }
        }
    };

    auto canon5_fast = [&](uint16_t p0, uint16_t p1, uint16_t p2, uint16_t p3, uint16_t p4, int16_t &bg) -> Key128 {
        uint16_t in[5] = {p0, p1, p2, p3, p4}, out[5];
        canon_len(in, 5, out, bg);
        return pack5(out[0], out[1], out[2], out[3], out[4]);
    };

    auto canon6_fast = [&](uint16_t p0, uint16_t p1, uint16_t p2, uint16_t p3, uint16_t p4, uint16_t p5) -> Key128 {
        uint16_t in[6] = {p0, p1, p2, p3, p4, p5}, out[6];
        int16_t bg;
        canon_len(in, 6, out, bg);
        return pack6(out[0], out[1], out[2], out[3], out[4], out[5]);
    };

    auto canon7_fast = [&](uint16_t p0, uint16_t p1, uint16_t p2, uint16_t p3, uint16_t p4, uint16_t p5, uint16_t p6, int16_t &bg) -> Key128 {
        uint16_t in[7] = {p0, p1, p2, p3, p4, p5, p6}, out[7];
        canon_len(in, 7, out, bg);
        return pack7(out[0], out[1], out[2], out[3], out[4], out[5], out[6]);
    };

    // Bitset helper for forbidden (vi, bid) nodes (n_bn <= 1024; for L=4 n_bn = 512 -> 8 uint64_t!)
    const int forb_words = (n_bn + 63) / 64;
    auto check_bit = [](const uint64_t *bits, int b) -> bool {
        return (bits[b >> 6] >> (b & 63)) & 1ULL;
    };
    auto set_bit = [](uint64_t *bits, int b) {
        bits[b >> 6] |= (1ULL << (b & 63));
    };

    // 5. Build paths5 (sequential — tiny, takes ~5 ms)
    std::vector<std::array<uint16_t, 5>> paths5_arr;
    {
        std::vector<std::vector<uint16_t>> cur;
        for (int32_t e : g->uniq_last_e) cur.push_back({static_cast<uint16_t>(e)});
        for (int step = 0; step < 4; ++step) {
            std::vector<std::vector<uint16_t>> nxt;
            uint64_t forb[16];
            for (const auto &p : cur) {
                std::memset(forb, 0, sizeof(uint64_t) * forb_words);
                int ef = p[0];
                int bfa = g->e_b6[ef];
                for (size_t idx_e = 0; idx_e < p.size(); ++idx_e) {
                    set_bit(forb, g->e_b7[p[idx_e]]);
                    if (idx_e > 0) set_bit(forb, g->e_b6[p[idx_e]]);
                }
                for (auto [ep, sw] : rev_adj[ef]) {
                    int bpa = g->e_b6[ep], bpb = g->e_b7[ep];
                    if (check_bit(forb, bpa) || bpa == bfa) continue;
                    if (sw && (check_bit(forb, bpb) || bpb == bfa)) continue;
                    if (!sw && check_bit(forb, bpb)) continue;
                    uint16_t cand[7], best[7];
                    cand[0] = static_cast<uint16_t>(ep);
                    for (size_t r = 0; r < p.size(); ++r) cand[r + 1] = p[r];
                    int16_t bg;
                    int len = static_cast<int>(p.size()) + 1;
                    canon_len(cand, len, best, bg);
                    nxt.emplace_back(best, best + len);
                }
            }
            std::sort(nxt.begin(), nxt.end());
            nxt.erase(std::unique(nxt.begin(), nxt.end()), nxt.end());
            cur = std::move(nxt);
        }
        paths5_arr.resize(cur.size());
        for (size_t i = 0; i < cur.size(); ++i)
            for (int r = 0; r < 5; ++r) paths5_arr[i][r] = cur[i][r];
    }

    const int32_t n_orb5 = static_cast<int32_t>(paths5_arr.size());
    g->n_orb5 = n_orb5;
    std::vector<Key128> p5_keys(n_orb5);
    g->stabs5.resize(n_orb5);
    std::vector<double> stab_sz5(n_orb5);
    for (int32_t i = 0; i < n_orb5; ++i) {
        const auto &p = paths5_arr[i];
        p5_keys[i] = pack5(p[0], p[1], p[2], p[3], p[4]);
        for (int16_t gi : g->e_canon_gs[p[4]]) {
            const int16_t *row = Ge + static_cast<size_t>(gi) * nE;
            if (row[p[0]] == p[0] && row[p[1]] == p[1] && row[p[2]] == p[2] && row[p[3]] == p[3] && row[p[4]] == p[4]) {
                g->stabs5[i].push_back(gi);
            }
        }
        stab_sz5[i] = static_cast<double>(g->stabs5[i].size());
    }
    FlatKeyMap st_id5;
    st_id5.build(p5_keys);

    // Save compact sorted (key -> id) for init5 lookup (pack5 fits in 64+16 bits; pack as 5*12=60 bits!)
    // For L <= 6, nE <= 10000 < 4096 (for L=4 nE=2304 < 4096; use 12 bits per edge if nE <= 4096 -> 60 bits!)
    // Actually store a 64-bit hash/sorted pair? Better: store packed 60-bit key when nE <= 4096!
    {
        std::vector<std::pair<uint64_t, int32_t>> kv5(n_orb5);
        for (int32_t i = 0; i < n_orb5; ++i) {
            const auto &p = paths5_arr[i];
            uint64_t pk = (uint64_t(p[0]) << 48) | (uint64_t(p[1]) << 36) |
                          (uint64_t(p[2]) << 24) | (uint64_t(p[3]) << 12) | uint64_t(p[4]);
            kv5[i] = {pk, i};
        }
        std::sort(kv5.begin(), kv5.end());
        g->paths5_keys.resize(n_orb5);
        g->paths5_ids.resize(n_orb5);
        for (int32_t i = 0; i < n_orb5; ++i) {
            g->paths5_keys[i] = kv5[i].first;
            g->paths5_ids[i] = kv5[i].second;
        }
    }

    // 6. Parallel paths5 -> paths6
    auto &pool = ThreadPool::instance();
    int nt = pool.num_threads();
    std::vector<Key128> paths6;
    {
        std::vector<std::vector<Key128>> t_out(nt);
        pool.parallel_for(n_orb5, 256, [&](int tid, int64_t b0, int64_t b1) {
            auto &loc = t_out[tid];
            uint64_t forb[16];
            for (int64_t i = b0; i < b1; ++i) {
                const auto &p = paths5_arr[i];
                std::memset(forb, 0, sizeof(uint64_t) * forb_words);
                int ef = p[0], bfa = g->e_b6[ef];
                set_bit(forb, g->e_b7[p[0]]);
                for (int r = 1; r < 5; ++r) { set_bit(forb, g->e_b6[p[r]]); set_bit(forb, g->e_b7[p[r]]); }
                for (auto [ep, sw] : rev_adj[ef]) {
                    int bpa = g->e_b6[ep], bpb = g->e_b7[ep];
                    if (check_bit(forb, bpa) || bpa == bfa) continue;
                    if (sw && (check_bit(forb, bpb) || bpb == bfa)) continue;
                    if (!sw && check_bit(forb, bpb)) continue;
                    loc.push_back(canon6_fast(static_cast<uint16_t>(ep), p[0], p[1], p[2], p[3], p[4]));
                }
            }
        });
        size_t tot6 = 0;
        for (auto &v : t_out) tot6 += v.size();
        paths6.reserve(tot6);
        for (auto &v : t_out) { paths6.insert(paths6.end(), v.begin(), v.end()); v.clear(); v.shrink_to_fit(); }
        std::sort(paths6.begin(), paths6.end());
        paths6.erase(std::unique(paths6.begin(), paths6.end()), paths6.end());
    }

    // 7. Parallel paths6 -> paths7
    std::vector<Key128> paths7;
    {
        std::vector<std::vector<Key128>> t_out(nt);
        pool.parallel_for(static_cast<int64_t>(paths6.size()), 512, [&](int tid, int64_t b0, int64_t b1) {
            auto &loc = t_out[tid];
            uint64_t forb[16];
            uint16_t p[6];
            for (int64_t i = b0; i < b1; ++i) {
                unpack6(paths6[i], p);
                std::memset(forb, 0, sizeof(uint64_t) * forb_words);
                int ef = p[0], bfa = g->e_b6[ef];
                set_bit(forb, g->e_b7[p[0]]);
                for (int r = 1; r < 6; ++r) { set_bit(forb, g->e_b6[p[r]]); set_bit(forb, g->e_b7[p[r]]); }
                for (auto [ep, sw] : rev_adj[ef]) {
                    int bpa = g->e_b6[ep], bpb = g->e_b7[ep];
                    if (check_bit(forb, bpa) || bpa == bfa) continue;
                    if (sw && (check_bit(forb, bpb) || bpb == bfa)) continue;
                    if (!sw && check_bit(forb, bpb)) continue;
                    int16_t bg;
                    loc.push_back(canon7_fast(static_cast<uint16_t>(ep), p[0], p[1], p[2], p[3], p[4], p[5], bg));
                }
            }
        });
        paths6.clear(); paths6.shrink_to_fit();
        // Sort each thread's local vector in parallel, then merge!
        pool.parallel_for(nt, 1, [&](int, int64_t t0, int64_t t1) {
            for (int64_t t = t0; t < t1; ++t) {
                auto &v = t_out[t];
                std::sort(v.begin(), v.end());
                v.erase(std::unique(v.begin(), v.end()), v.end());
            }
        });
        size_t tot7 = 0;
        for (auto &v : t_out) tot7 += v.size();
        paths7.reserve(tot7);
        for (auto &v : t_out) { paths7.insert(paths7.end(), v.begin(), v.end()); v.clear(); v.shrink_to_fit(); }
        std::sort(paths7.begin(), paths7.end());
        paths7.erase(std::unique(paths7.begin(), paths7.end()), paths7.end());
    }

    const int32_t n_orb7 = static_cast<int32_t>(paths7.size());
    g->n_orb7 = n_orb7;

    FlatKeyMap st_id7;
    st_id7.build(paths7);

    // 8. Parallel lift tables + 7-edge transition graph
    g->lift_oi5.resize(n_orb7);
    g->lift_gpre.resize(n_orb7);
    g->lift_srat.resize(n_orb7);
    g->lift_e4.resize(n_orb7);
    g->lift_sw1.resize(n_orb7);
    g->lift_e5.resize(n_orb7);
    g->lift_sw2.resize(n_orb7);
    g->last_e_orb7.resize(n_orb7);
    g->last_e_orb7_ecidx.resize(n_orb7);
    g->ec_of_row_i32.resize(n_orb7);
    g->e_par7.resize(n_orb7);

    struct EdgeRec { int32_t r, c; int16_t se, gc; int8_t sw; };
    std::vector<std::vector<EdgeRec>> t_edges(nt);

    pool.parallel_for(n_orb7, 2048, [&](int tid, int64_t b0, int64_t b1) {
        auto &eloc = t_edges[tid];
        uint64_t forb[16];
        uint16_t p[7];
        for (int64_t i = b0; i < b1; ++i) {
            unpack7(paths7[i], p);
            int16_t g_pre;
            Key128 cp5 = canon5_fast(p[0], p[1], p[2], p[3], p[4], g_pre);
            int32_t oi5 = st_id5.find(cp5);
            g->lift_oi5[i] = oi5;
            g->lift_gpre[i] = g_pre;
            if (stab_sz5[oi5] == 1.0) {
                g->lift_srat[i] = 1.0;
            } else {
                int s7 = 0;
                for (int16_t gi : g->e_canon_gs[p[6]]) {
                    const int16_t *row = Ge + static_cast<size_t>(gi) * nE;
                    bool same = true;
                    for (int r = 0; r < 7; ++r) { if (row[p[r]] != p[r]) { same = false; break; } }
                    if (same) ++s7;
                }
                g->lift_srat[i] = stab_sz5[oi5] / static_cast<double>(s7);
            }
            g->lift_e4[i] = p[4];
            g->lift_sw1[i] = (g->e_bd[p[4]] != g->e_bd[p[5]]) ? 1 : 0;
            g->lift_e5[i] = p[5];
            g->lift_sw2[i] = (g->e_bd[p[5]] != g->e_bd[p[6]]) ? 1 : 0;
            g->last_e_orb7[i] = static_cast<int16_t>(p[6]);
            int8_t eci = static_cast<int8_t>(ec_to_idx[p[6]]);
            g->last_e_orb7_ecidx[i] = eci;
            g->ec_of_row_i32[i] = eci;
            g->e_par7[i] = g->e_par[p[6]];

            std::memset(forb, 0, sizeof(uint64_t) * forb_words);
            for (int r = 0; r < 7; ++r) { set_bit(forb, g->e_b6[p[r]]); set_bit(forb, g->e_b7[p[r]]); }
            for (auto [en, swf] : g->adj_top[p[6]]) {
                if (check_bit(forb, g->e_b7[en])) continue;
                if (swf && check_bit(forb, g->e_b6[en])) continue;
                int16_t gc7;
                Key128 cp7 = canon7_fast(p[1], p[2], p[3], p[4], p[5], p[6], static_cast<uint16_t>(en), gc7);
                int32_t dst = st_id7.find(cp7);
                eloc.push_back({static_cast<int32_t>(i), dst, static_cast<int16_t>(p[6]), gc7, swf});
            }
        }
    });
    paths7.clear(); paths7.shrink_to_fit();

    int64_t nnz7 = 0;
    for (auto &v : t_edges) nnz7 += static_cast<int64_t>(v.size());
    g->nnz7 = nnz7;
    g->q_rows7.resize(nnz7);
    g->q_cols7.resize(nnz7);
    g->q_se7.resize(nnz7);
    g->q_sw7.resize(nnz7);
    g->q_gc7.resize(nnz7);
    {
        int64_t pos = 0;
        for (auto &v : t_edges) {
            for (const auto &e : v) {
                g->q_rows7[pos] = e.r;
                g->q_cols7[pos] = e.c;
                g->q_se7[pos] = e.se;
                g->q_sw7[pos] = e.sw;
                g->q_gc7[pos] = e.gc;
                ++pos;
            }
            v.clear(); v.shrink_to_fit();
        }
    }

    // 9. Optional BFS cache-locality reordering of the n_orb7 orbits!
    if (g->reordered_bfs) {
        // Build forward CSR briefly for BFS traversal
        std::vector<int32_t> fwd_ptr(n_orb7 + 1, 0);
        for (int64_t k = 0; k < nnz7; ++k) fwd_ptr[g->q_rows7[k] + 1]++;
        for (int32_t i = 0; i < n_orb7; ++i) fwd_ptr[i + 1] += fwd_ptr[i];
        std::vector<int32_t> fwd_idx(nnz7);
        {
            std::vector<int32_t> cur = fwd_ptr;
            for (int64_t k = 0; k < nnz7; ++k) fwd_idx[cur[g->q_rows7[k]]++] = g->q_cols7[k];
        }
        std::vector<int32_t> old2new(n_orb7, -1);
        std::vector<int32_t> order;
        order.reserve(n_orb7);
        std::vector<int32_t> q;
        q.reserve(n_orb7);
        for (int32_t s = 0; s < n_orb7; ++s) {
            if (old2new[s] != -1) continue;
            old2new[s] = static_cast<int32_t>(order.size());
            order.push_back(s);
            q.clear();
            q.push_back(s);
            size_t head = 0;
            while (head < q.size()) {
                int32_t u = q[head++];
                for (int32_t p = fwd_ptr[u]; p < fwd_ptr[u + 1]; ++p) {
                    int32_t v = fwd_idx[p];
                    if (old2new[v] == -1) {
                        old2new[v] = static_cast<int32_t>(order.size());
                        order.push_back(v);
                        q.push_back(v);
                    }
                }
            }
        }
        // Permute per-orbit arrays according to `order` (new_id -> old_id)
        auto perm_vec = [&](auto &vec) {
            auto tmp = vec;
            for (int32_t ni = 0; ni < n_orb7; ++ni) vec[ni] = tmp[order[ni]];
        };
        perm_vec(g->lift_oi5);
        perm_vec(g->lift_gpre);
        perm_vec(g->lift_srat);
        perm_vec(g->lift_e4);
        perm_vec(g->lift_sw1);
        perm_vec(g->lift_e5);
        perm_vec(g->lift_sw2);
        perm_vec(g->last_e_orb7);
        perm_vec(g->last_e_orb7_ecidx);
        perm_vec(g->ec_of_row_i32);
        perm_vec(g->e_par7);
        for (int64_t k = 0; k < nnz7; ++k) {
            g->q_rows7[k] = old2new[g->q_rows7[k]];
            g->q_cols7[k] = old2new[g->q_cols7[k]];
        }
    }

    // 10. Strongly connected components (Tarjan on forward graph)
    {
        std::vector<int32_t> fwd_ptr(n_orb7 + 1, 0);
        for (int64_t k = 0; k < nnz7; ++k) fwd_ptr[g->q_rows7[k] + 1]++;
        for (int32_t i = 0; i < n_orb7; ++i) fwd_ptr[i + 1] += fwd_ptr[i];
        std::vector<int32_t> fwd_idx(nnz7);
        std::vector<int32_t> cur = fwd_ptr;
        for (int64_t k = 0; k < nnz7; ++k) fwd_idx[cur[g->q_rows7[k]]++] = g->q_cols7[k];

        std::vector<int32_t> labels;
        int32_t n_comps = 0;
        tarjan_scc(n_orb7, fwd_ptr, fwd_idx, labels, n_comps);

        std::vector<int32_t> comp_cnt(n_comps, 0);
        for (int32_t c : labels) comp_cnt[c]++;
        int32_t main_scc = static_cast<int32_t>(std::max_element(comp_cnt.begin(), comp_cnt.end()) - comp_cnt.begin());

        g->in_scc7.assign(n_orb7, 0);
        std::vector<int32_t> old2scc(n_orb7, -1);
        g->scc_idx7.reserve(comp_cnt[main_scc]);
        for (int32_t i = 0; i < n_orb7; ++i) {
            if (labels[i] == main_scc) {
                g->in_scc7[i] = 1;
                old2scc[i] = static_cast<int32_t>(g->scc_idx7.size());
                g->scc_idx7.push_back(i);
            }
        }
        g->n_scc7 = static_cast<int32_t>(g->scc_idx7.size());
        g->edge_ok7.resize(nnz7);
        int64_t cnt_ok = 0;
        for (int64_t k = 0; k < nnz7; ++k) {
            int8_t ok = (g->in_scc7[g->q_rows7[k]] && g->in_scc7[g->q_cols7[k]]) ? 1 : 0;
            g->edge_ok7[k] = ok;
            cnt_ok += ok;
        }
        g->nnz_scc7 = cnt_ok;
        g->r_scc7.resize(cnt_ok);
        g->c_scc7.resize(cnt_ok);
        int64_t pos = 0;
        for (int64_t k = 0; k < nnz7; ++k) {
            if (g->edge_ok7[k]) {
                g->r_scc7[pos] = old2scc[g->q_rows7[k]];
                g->c_scc7[pos] = old2scc[g->q_cols7[k]];
                ++pos;
            }
        }
    }

    // 11. Build transposed CSR sorted stably by dst (q_cols7) using counting sort O(nnz7)
    g->csr_indptr.assign(n_orb7 + 1, 0);
    for (int64_t k = 0; k < nnz7; ++k) g->csr_indptr[g->q_cols7[k] + 1]++;
    for (int32_t i = 0; i < n_orb7; ++i) g->csr_indptr[i + 1] += g->csr_indptr[i];

    g->ord_dst.resize(nnz7);
    g->csr_indices.resize(nnz7);
    g->csr_ep_base.resize(nnz7);
    g->csr_hp.resize(nnz7);
    {
        std::vector<int32_t> cur = g->csr_indptr;
        for (int64_t k = 0; k < nnz7; ++k) {
            int32_t dst = g->q_cols7[k];
            int32_t pos = cur[dst]++;
            g->ord_dst[pos] = static_cast<int32_t>(k);
            g->csr_indices[pos] = g->q_rows7[k];
            g->csr_ep_base[pos] = static_cast<int16_t>(g->q_gc7[k] * 2 + g->e_par7[dst]);
            g->csr_hp[pos] = g->g_par[g->q_gc7[k]];
        }
    }

    finalize_derived_helpers(g);

    if (!cache_path.empty()) {
        save_cache(cache_path, g);
    }
    return g;
}

/* ============================================================================
 * Fast C++ init5 + Lift -> V_out (float32 with hardware directed cast) + active bitmask
 * ============================================================================ */
int symgraph_init5_and_lift_f32(
    const ym_symgraph_t *g,
    int32_t ec_i, int32_t rmode,
    const double *lw64,
    const double *w_e_base, const double *sw_b,
    const double *g_nosw, const double *g_sw,
    float *V_out, uint32_t *active_out) {

    const int nE = g->nE;
    const int nG = g->nG;
    const int n_orb5 = g->n_orb5;
    const int n_orb7 = g->n_orb7;
    const int32_t ec = g->uniq_last_e[ec_i];
    const double gfac = (rmode > 0) ? (1.0 + 1e-13) : (rmode < 0 ? (1.0 - 1e-13) : 1.0);
    const int16_t *Ge = g->G_e.data();

    // V5[n_orb5 * 384] in float64 (~78 MB)
    std::vector<double> V5(static_cast<size_t>(n_orb5) * nG, 0.0);

    // Lookup canonical 5-path -> oi5 via binary search in paths5_keys
    auto lookup_p5 = [&](const uint16_t p[5]) -> int32_t {
        uint64_t pk = (uint64_t(p[0]) << 48) | (uint64_t(p[1]) << 36) |
                      (uint64_t(p[2]) << 24) | (uint64_t(p[3]) << 12) | uint64_t(p[4]);
        auto it = std::lower_bound(g->paths5_keys.begin(), g->paths5_keys.end(), pk);
        if (it == g->paths5_keys.end() || *it != pk) return -1;
        return g->paths5_ids[static_cast<size_t>(it - g->paths5_keys.begin())];
    };

    uint16_t path[5];
    path[0] = static_cast<uint16_t>(ec);

    auto dfs5 = [&](auto &&self, int depth, double w_cur) -> void {
        if (depth == 5) {
            uint16_t best[5];
            best[0] = 0xFFFFu;
            int16_t best_g = -1;
            for (int16_t gi : g->e_canon_gs[path[4]]) {
                const int16_t *row = Ge + static_cast<size_t>(gi) * nE;
                uint16_t c0 = static_cast<uint16_t>(row[path[0]]);
                if (c0 > best[0]) continue;
                bool better = (best_g < 0) || (c0 < best[0]);
                uint16_t tmp[5];
                tmp[0] = c0;
                bool worse = false;
                for (int r = 1; r < 5; ++r) {
                    tmp[r] = static_cast<uint16_t>(row[path[r]]);
                    if (!better) {
                        if (tmp[r] < best[r]) better = true;
                        else if (tmp[r] > best[r]) { worse = true; break; }
                    }
                }
                if (!worse && better) {
                    for (int r = 0; r < 5; ++r) best[r] = tmp[r];
                    best_g = gi;
                }
            }
            int32_t oi = lookup_p5(best);
            int g0 = g->inv_tab[best_g];
            const auto &st = g->stabs5[oi];
            double ws = (w_cur / static_cast<double>(st.size())) * gfac;
            double *dst_row = V5.data() + static_cast<size_t>(oi) * nG;
            for (int16_t s : st) {
                dst_row[g->mul_tab[g0 * nG + s]] += ws;
            }
            return;
        }
        uint64_t forb[16] = {0};
        for (int r = 0; r < depth; ++r) {
            int b6 = g->e_b6[path[r]], b7 = g->e_b7[path[r]];
            forb[b6 >> 6] |= (1ULL << (b6 & 63));
            forb[b7 >> 6] |= (1ULL << (b7 & 63));
        }
        int el = path[depth - 1];
        int ku = g->e_ku[el], kv = g->e_kv[el];
        double we = w_e_base[el], sb = sw_b[el];
        for (auto [en, swf] : g->adj_top[el]) {
            int b7 = g->e_b7[en];
            if ((forb[b7 >> 6] >> (b7 & 63)) & 1ULL) continue;
            if (swf) {
                int b6 = g->e_b6[en];
                if ((forb[b6 >> 6] >> (b6 & 63)) & 1ULL) continue;
            }
            int kw = g->e_kv[en];
            int idx3 = (kv * 5 + ku) * 5 + kw;
            double sw_step = swf ? (we * sb * (g_sw ? g_sw[idx3] : 1.0))
                                 : (we * (g_nosw ? g_nosw[idx3] : 1.0));
            path[depth] = static_cast<uint16_t>(en);
            self(self, depth + 1, w_cur * sw_step);
        }
    };
    dfs5(dfs5, 1, 1.0);

    // Track which oi5 rows are nonzero so lift skips 95%+ empty rows!
    std::vector<uint8_t> oi5_nz(n_orb5, 0);
    for (int32_t oi = 0; oi < n_orb5; ++oi) {
        const double *r = V5.data() + static_cast<size_t>(oi) * nG;
        for (int c = 0; c < nG; ++c) {
            if (r[c] != 0.0) { oi5_nz[oi] = 1; break; }
        }
    }

    const int32_t st_p7 = (g->e_par[ec] ^ 6) & 1;
    const size_t n_words = (static_cast<size_t>(n_orb7) + 31) / 32;
    if (active_out) std::memset(active_out, 0, n_words * sizeof(uint32_t));

    // Parallel sequential zero of V_out (10x faster than scattered per-row memset across lift_groups!)
    auto &pool = ThreadPool::instance();
    pool.parallel_for(static_cast<int64_t>(n_orb7), 8192, [&](int, int64_t r0, int64_t r1) {
        std::memset(V_out + static_cast<size_t>(r0) * 192u, 0,
                    static_cast<size_t>(r1 - r0) * 192u * sizeof(float));
    });

    // Parallel lift across lift_groups (only touches nonzero oi5 rows, with hardware directed cast!)
    pool.parallel_for(static_cast<int64_t>(g->lift_groups.size()), 4, [&](int, int64_t b0, int64_t b1) {
        double tmp64[192];
        for (int64_t gi = b0; gi < b1; ++gi) {
            const auto &lg = g->lift_groups[gi];
            const int16_t *g_src = ((lg.ep ^ st_p7) == 0) ? lg.gs0 : lg.gs1;
            const size_t m = lg.idx.size();
            for (size_t k = 0; k < m; ++k) {
                int32_t oi = lg.oi5[k];
                if (!oi5_nz[oi]) continue;
                int32_t row = lg.idx[k];
                const double *src5 = V5.data() + static_cast<size_t>(oi) * nG;
                double w = lw64[row];
                bool any_nz = false;
                for (int c = 0; c < 192; ++c) {
                    double v = src5[g_src[c]] * w;
                    tmp64[c] = v;
                    if (v != 0.0) any_nz = true;
                }
                if (any_nz) {
                    float *dst = V_out + static_cast<size_t>(row) * 192u;
                    ym_cast_f64_to_f32_directed(192, rmode, tmp64, dst);
                    if (active_out) {
                        __atomic_fetch_or(&active_out[row >> 5], 1u << (row & 31), __ATOMIC_RELAXED);
                    }
                }
            }
        }
    });

    return 0;
}

/* ============================================================================
 * Fast Bitmask C++ Section-2G Short-Loop DFS (m = 4, 6, 8)
 * Exact mirror of audit_certificate.py lines 1556-1725, ~2000x faster!
 * ============================================================================ */

static inline int sq4_tuple_idx(int a, int b, int c, int d) {
    // Sort 4 ints in {3, 4, 5}
    int v[4] = {a, b, c, d};
    for (int i = 0; i < 4; ++i)
        for (int j = i + 1; j < 4; ++j)
            if (v[j] < v[i]) std::swap(v[i], v[j]);
    int idx = 0;
    for (int s1 = 3; s1 <= 5; ++s1)
        for (int s2 = s1; s2 <= 5; ++s2)
            for (int s3 = s2; s3 <= 5; ++s3)
                for (int s4 = s3; s4 <= 5; ++s4) {
                    if (s1 == v[0] && s2 == v[1] && s3 == v[2] && s4 == v[3]) return idx;
                    ++idx;
                }
    return 0;
}

static inline int u3_tuple_idx(int a, int b, int c) {
    int v[3] = {a, b, c};
    if (v[1] < v[0]) std::swap(v[0], v[1]);
    if (v[2] < v[1]) std::swap(v[1], v[2]);
    if (v[1] < v[0]) std::swap(v[0], v[1]);
    int idx = 0;
    for (int s1 = 3; s1 <= 5; ++s1)
        for (int s2 = s1; s2 <= 5; ++s2)
            for (int s3 = s2; s3 <= 5; ++s3) {
                if (s1 == v[0] && s2 == v[1] && s3 == v[2]) return idx;
                ++idx;
            }
    return 0;
}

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
    ym_short_loop_res_t out_4[4]) {

    const int L = g->L;
    const int nE = g->nE;
    const int nV = L * L * L * L;
    auto v2i = [L](int x0, int x1, int x2, int x3) -> int {
        return ((x0 * L + x1) * L + x2) * L + x3;
    };

    // Precompute decoded 4D coordinates & L1 distances between vertices (256 x 256 -> 64 KB)
    std::vector<uint8_t> vx(nV * 4);
    for (int vi = 0; vi < nV; ++vi) {
        int t = vi;
        vx[vi * 4 + 3] = static_cast<uint8_t>(t % L); t /= L;
        vx[vi * 4 + 2] = static_cast<uint8_t>(t % L); t /= L;
        vx[vi * 4 + 1] = static_cast<uint8_t>(t % L); t /= L;
        vx[vi * 4 + 0] = static_cast<uint8_t>(t);
    }
    auto l1_dist = [&](int a, int b) -> int {
        return std::abs(int(vx[a * 4 + 0]) - int(vx[b * 4 + 0])) +
               std::abs(int(vx[a * 4 + 1]) - int(vx[b * 4 + 1])) +
               std::abs(int(vx[a * 4 + 2]) - int(vx[b * 4 + 2])) +
               std::abs(int(vx[a * 4 + 3]) - int(vx[b * 4 + 3]));
    };

    // Fast O(1) undirected link adjacency bitmatrix (768 x 768 bits = 72 KB)
    const int nU = g->n_undir_links;
    const int u_words = (nU + 63) / 64;
    std::vector<uint64_t> adj_u_bits(static_cast<size_t>(nU) * u_words, 0);
    for (int u = 0; u < nU; ++u) {
        for (int w : g->adj_q_undir[u]) {
            adj_u_bits[static_cast<size_t>(u) * u_words + (w >> 6)] |= (1ULL << (w & 63));
        }
    }
    auto is_adj_u = [&](int a, int b) -> bool {
        return (adj_u_bits[static_cast<size_t>(a) * u_words + (b >> 6)] >> (b & 63)) & 1ULL;
    };

    // Build transition lists tr[s] with (next_s, sw_m, sw_0)
    struct Tr { int32_t j; double sw_m; double sw_0; };
    std::vector<std::vector<Tr>> tr(nE);
    std::vector<std::vector<int32_t>> state_by_u(nV);
    for (int i = 0; i < nE; ++i) state_by_u[g->e_u[i]].push_back(i);
    for (int i = 0; i < nE; ++i) {
        int ku = g->e_ku[i], kv = g->e_kv[i], bd1 = g->e_bd[i];
        double sw = sw_base_v[kv];
        int u = g->e_u[i], v = g->e_v[i];
        for (int j : state_by_u[v]) {
            if (g->e_v[j] == u) continue;
            int bd2 = g->e_bd[j], kw = g->e_kv[j];
            int idx3 = (kv * 5 + ku) * 5 + kw;
            double swm = (bd2 == bd1) ? g_nosw[idx3] : (g_sw[idx3] * sw);
            double sw0 = (bd2 == bd1) ? 1.0 : sw;
            tr[i].push_back({j, swm, sw0});
        }
    }

    double lam_raw[6];
    for (int s = 0; s < 6; ++s) {
        lam_raw[s] = lam_raw_6 ? lam_raw_6[s] : std::sqrt(std::max(0.0, lam12_s_k7[s]));
    }

    // Exact bitmask port of best_indep_or_U3_bound_sq for m = 6 or 8
    auto best_indep_or_U3 = [&](const int32_t *lids, const int8_t *ss, int m) -> double {
        double p = 1.0;
        for (int i = 0; i < m; ++i) p *= lam12_s_k7[ss[i]];
        double best_sq = std::sqrt(p);
        // Check duplicate lids
        for (int i = 0; i < m; ++i)
            for (int j = i + 1; j < m; ++j)
                if (lids[i] == lids[j]) return best_sq;

        uint8_t nbr[8] = {0};
        for (int i = 0; i < m; ++i)
            for (int j = i + 1; j < m; ++j)
                if (is_adj_u(lids[i], lids[j])) {
                    nbr[i] |= static_cast<uint8_t>(1u << j);
                    nbr[j] |= static_cast<uint8_t>(1u << i);
                }

        auto dfs_ind = [&](auto &&self, int idx, uint8_t forb, double cur_prod) -> void {
            double sq = cur_prod * cur_prod;
            if (sq < best_sq) best_sq = sq;
            for (int i = idx; i < m; ++i) {
                if (!(forb & (1u << i))) {
                    self(self, i + 1, static_cast<uint8_t>(forb | nbr[i] | (1u << i)), cur_prod * lam_raw[ss[i]]);
                }
            }
        };
        dfs_ind(dfs_ind, 0, 0, 1.0);

        struct U3 { uint8_t mask, forb; double val; };
        U3 u3s[8];
        int n_u3 = 0;
        for (int k = 0; k < m; ++k) {
            int a = k, b = (k + 1) % m, c = (k + 2) % m;
            if ((nbr[a] & (1u << b)) && (nbr[b] & (1u << c)) && (nbr[a] & (1u << c))) {
                uint8_t mask = static_cast<uint8_t>((1u << a) | (1u << b) | (1u << c));
                uint8_t forb = static_cast<uint8_t>(mask | nbr[a] | nbr[b] | nbr[c]);
                u3s[n_u3++] = {mask, forb, u3_tab_10[u3_tuple_idx(ss[a], ss[b], ss[c])]};
            }
        }
        for (int i = 0; i < n_u3; ++i) {
            dfs_ind(dfs_ind, 0, u3s[i].forb, u3s[i].val);
            for (int j = i + 1; j < n_u3; ++j) {
                if (!(u3s[i].forb & u3s[j].mask)) {
                    dfs_ind(dfs_ind, 0, static_cast<uint8_t>(u3s[i].forb | u3s[j].forb), u3s[i].val * u3s[j].val);
                }
            }
        }
        return best_sq;
    };

    // Exact bitmask port of exact_loop_ch_pair for m = 4, 6, 8
    auto exact_loop_ch = [&](const double *Fch, const double *sw_tab,
                             const int16_t *verts, const int8_t *bds, const int8_t *kvs,
                             int m, double &pa, double &pnr) {
        bool dup = false;
        for (int i = 0; i < m && !dup; ++i)
            for (int j = i + 1; j < m; ++j)
                if (verts[i] == verts[j]) { dup = true; break; }
        if (dup) {
            pa = 1.0; pnr = 1.0;
            for (int idx = 0; idx < m; ++idx) {
                bool is_sw = (bds[(idx + m - 1) % m] != bds[idx]);
                double vf = (is_sw && kvs[idx] >= 2) ? sw_tab[kvs[idx]] : Fch[kvs[idx] * 5 + 4];
                pa *= vf;
                if (idx > 0) pnr *= vf;
            }
            return;
        }
        uint8_t vb[8];
        for (int i = 0; i < m; ++i) vb[i] = static_cast<uint8_t>((1u << bds[i]) | (1u << bds[(i + m - 1) % m]));
        int dc[8] = {0};
        for (int i = 0; i < m; ++i) {
            for (int j = i + 1; j < m; ++j) {
                // Skip adjacent vertices on the cycle (i, j) in ce!
                if (j == i + 1 || (i == 0 && j == m - 1)) continue;
                if ((vb[i] & vb[j]) && l1_dist(verts[i], verts[j]) == 1) {
                    dc[i]++; dc[j]++;
                }
            }
        }
        pa = 1.0; pnr = 1.0;
        for (int idx = 0; idx < m; ++idx) {
            bool is_sw = (bds[(idx + m - 1) % m] != bds[idx]);
            int d = dc[idx] < 4 ? dc[idx] : 4;
            double vf = (is_sw && kvs[idx] >= 2) ? sw_tab[kvs[idx]] : Fch[kvs[idx] * 5 + d];
            pa *= vf;
            if (idx > 0) pnr *= vf;
        }
    };

    const int vpts[4][4] = {{0, 0, 0, 0}, {1, 0, 0, 0}, {1, 1, 0, 0}, {1, 1, 1, 0}};
    const int nbs[4] = {4, 3, 2, 1};

    // Build flat work list of (vt_idx, i0) pairs (~18 total) and run in parallel across P-cores!
    struct Task { int vt, i0, vpt_i, bA, bB, degA; int8_t kv0; int32_t s0; int16_t n2i_v[6]; };
    std::vector<Task> tasks;
    for (int vt = 0; vt < 4; ++vt) {
        std::memset(&out_4[vt], 0, sizeof(ym_short_loop_res_t));
        int vpt_i = v2i(vpts[vt][0], vpts[vt][1], vpts[vt][2], vpts[vt][3]);
        int8_t kv0 = static_cast<int8_t>(nbs[vt]);
        std::vector<int8_t> bds_v;
        for (int sid : state_by_u[vpt_i]) bds_v.push_back(g->e_bd[sid]);
        std::sort(bds_v.begin(), bds_v.end());
        bds_v.erase(std::unique(bds_v.begin(), bds_v.end()), bds_v.end());
        int bA = bds_v[0];
        int bB = (nbs[vt] >= 2) ? bds_v[1] : -1;
        std::vector<int32_t> sids_A;
        for (int sid : state_by_u[vpt_i]) if (g->e_bd[sid] == bA) sids_A.push_back(sid);
        int degA = static_cast<int>(sids_A.size());
        out_4[vt].degA = degA;
        int16_t n2i_v[6] = {-1, -1, -1, -1, -1, -1};
        for (int idx = 0; idx < degA; ++idx) n2i_v[idx] = g->e_v[sids_A[idx]];
        for (int i0 = 0; i0 < degA; ++i0) {
            Task t{vt, i0, vpt_i, bA, bB, degA, kv0, sids_A[i0], {}};
            for (int k = 0; k < 6; ++k) t.n2i_v[k] = n2i_v[k];
            tasks.push_back(t);
        }
    }

    auto &pool = ThreadPool::instance();
    pool.parallel_for(static_cast<int64_t>(tasks.size()), 1, [&](int, int64_t b0, int64_t b1) {
        const int16_t *ev = g->e_v.data();
        const int8_t *ebd = g->e_bd.data();
        const int8_t *espl = g->e_spl.data();
        const int8_t *ekv = g->e_kv.data();
        const int32_t *elid = g->e_undir_lid.data();

        for (int64_t ti = b0; ti < b1; ++ti) {
            const auto &tk = tasks[ti];
            const int vpt = tk.vpt_i, bA = tk.bA, bB = tk.bB, degA = tk.degA, i0 = tk.i0;
            const int8_t kv0 = tk.kv0;
            auto find_n2i = [&](int16_t v_end) -> int {
                for (int k = 0; k < degA; ++k) if (tk.n2i_v[k] == v_end) return k;
                return -1;
            };
            double sf_row[6] = {0}, snr_row[6] = {0};
            double cle_val = 0.0, clnre_val = 0.0;

            int32_t s0 = tk.s0;
            int16_t v1 = ev[s0]; int8_t bd0 = ebd[s0], sp0 = espl[s0], k1 = ekv[s0]; int32_t lid0 = elid[s0];
            double w0 = w_edge50[s0];

            for (const auto &t1 : tr[s0]) {
                int32_t s1 = t1.j;
                int16_t v2 = ev[s1]; int8_t bd1 = ebd[s1], sp1 = espl[s1], k2 = ekv[s1]; int32_t lid1 = elid[s1];
                double w1 = w0 * t1.sw_m * w_edge50[s1];
                double w1_0 = w0 * t1.sw_0 * w_edge50[s1];
                for (const auto &t2 : tr[s1]) {
                    int32_t s2 = t2.j;
                    int16_t v3 = ev[s2]; int8_t bd2 = ebd[s2], sp2 = espl[s2], k3 = ekv[s2]; int32_t lid2 = elid[s2];
                    double w2 = w1 * t2.sw_m * w_edge50[s2];
                    double w2_0 = w1_0 * t2.sw_0 * w_edge50[s2];
                    for (const auto &t3 : tr[s2]) {
                        int32_t s3 = t3.j;
                        int16_t v4 = ev[s3]; int8_t bd3 = ebd[s3], sp3 = espl[s3]; int32_t lid3 = elid[s3];
                        double w3 = w2 * t3.sw_m * w_edge50[s3];
                        double w3_0 = w2_0 * t3.sw_0 * w_edge50[s3];
                        if (v4 == vpt) {
                            if (v3 != v1) {
                                double sq = sq4_tab_15[sq4_tuple_idx(sp0, sp1, sp2, sp3)];
                                int16_t vs4[4] = {static_cast<int16_t>(vpt), v1, v2, v3};
                                int8_t bs4[4] = {bd0, bd1, bd2, bd3};
                                int8_t ks4[4] = {kv0, k1, k2, k3};
                                double cm_a, cm_n, cs_a, cs_n;
                                exact_loop_ch(Fch_m, sw_m_m, vs4, bs4, ks4, 4, cm_a, cm_n);
                                exact_loop_ch(Fch_s, sw_m_s, vs4, bs4, ks4, 4, cs_a, cs_n);
                                double ta = (w3_0 * cs_a + (w3 - w3_0) * cm_a) * sq;
                                double tn = w3 * cm_n * sq;
                                if (bd3 == bA) { int c = find_n2i(v3); sf_row[c] += 0.5 * ta; snr_row[c] += 0.5 * tn; }
                                if (bB >= 0 && bd3 == bB) { cle_val += ta; clnre_val += tn; }
                            }
                            continue;
                        }
                        if (l1_dist(v4, vpt) > 4) continue;
                        int8_t k4 = ekv[s3];
                        for (const auto &t4 : tr[s3]) {
                            int32_t s4 = t4.j;
                            int16_t v5 = ev[s4];
                            if (l1_dist(v5, vpt) > 3) continue;
                            int8_t bd4 = ebd[s4], sp4 = espl[s4], k5 = ekv[s4]; int32_t lid4 = elid[s4];
                            double w4 = w3 * t4.sw_m * w_edge50[s4];
                            double w4_0 = w3_0 * t4.sw_0 * w_edge50[s4];
                            for (const auto &t5 : tr[s4]) {
                                int32_t s5 = t5.j;
                                int16_t v6 = ev[s5]; int8_t bd5 = ebd[s5], sp5 = espl[s5]; int32_t lid5 = elid[s5];
                                if (v6 == vpt) {
                                    if (v5 != v1) {
                                        double w5 = w4 * t5.sw_m * w_edge50[s5];
                                        double w5_0 = w4_0 * t5.sw_0 * w_edge50[s5];
                                        int32_t ls6[6] = {lid0, lid1, lid2, lid3, lid4, lid5};
                                        int8_t ss6[6] = {sp0, sp1, sp2, sp3, sp4, sp5};
                                        double ex6 = best_indep_or_U3(ls6, ss6, 6);
                                        int16_t vs6[6] = {static_cast<int16_t>(vpt), v1, v2, v3, v4, v5};
                                        int8_t bs6[6] = {bd0, bd1, bd2, bd3, bd4, bd5};
                                        int8_t ks6[6] = {kv0, k1, k2, k3, k4, k5};
                                        double ca, cn, cs, csn;
                                        exact_loop_ch(Fch_m, sw_m_m, vs6, bs6, ks6, 6, ca, cn);
                                        exact_loop_ch(Fch_s, sw_m_s, vs6, bs6, ks6, 6, cs, csn);
                                        double ta = (w5_0 * cs + (w5 - w5_0) * ca) * ex6;
                                        double tn = w5 * cn * ex6;
                                        if (bd5 == bA) { int c = find_n2i(v5); sf_row[c] += 0.5 * ta; snr_row[c] += 0.5 * tn; }
                                        if (bB >= 0 && bd5 == bB) { cle_val += ta; clnre_val += tn; }
                                    }
                                    continue;
                                }
                                if (l1_dist(v6, vpt) > 2) continue;
                                int8_t k6 = ekv[s5];
                                double w5 = w4 * t5.sw_m * w_edge50[s5];
                                double w5_0 = w4_0 * t5.sw_0 * w_edge50[s5];
                                for (const auto &t6 : tr[s5]) {
                                    int32_t s6 = t6.j;
                                    int16_t v7 = ev[s6];
                                    if (l1_dist(v7, vpt) != 1) continue;
                                    int8_t bd6 = ebd[s6], sp6 = espl[s6], k7 = ekv[s6]; int32_t lid6 = elid[s6];
                                    double w6 = w5 * t6.sw_m * w_edge50[s6];
                                    double w6_0 = w5_0 * t6.sw_0 * w_edge50[s6];
                                    for (const auto &t7 : tr[s6]) {
                                        int32_t s7 = t7.j;
                                        if (ev[s7] != vpt || v7 == v1) continue;
                                        int8_t bd7 = ebd[s7];
                                        if (bd7 != bA && !(bB >= 0 && bd7 == bB)) continue;
                                        int8_t sp7 = espl[s7]; int32_t lid7 = elid[s7];
                                        double w7 = w6 * t7.sw_m * w_edge50[s7];
                                        double w7_0 = w6_0 * t7.sw_0 * w_edge50[s7];
                                        int32_t ls8[8] = {lid0, lid1, lid2, lid3, lid4, lid5, lid6, lid7};
                                        int8_t ss8[8] = {sp0, sp1, sp2, sp3, sp4, sp5, sp6, sp7};
                                        double ex8 = best_indep_or_U3(ls8, ss8, 8);
                                        int16_t vs8[8] = {static_cast<int16_t>(vpt), v1, v2, v3, v4, v5, v6, v7};
                                        int8_t bs8[8] = {bd0, bd1, bd2, bd3, bd4, bd5, bd6, bd7};
                                        int8_t ks8[8] = {kv0, k1, k2, k3, k4, k5, k6, k7};
                                        double ca, cn, cs, csn;
                                        exact_loop_ch(Fch_m, sw_m_m, vs8, bs8, ks8, 8, ca, cn);
                                        exact_loop_ch(Fch_s, sw_m_s, vs8, bs8, ks8, 8, cs, csn);
                                        double ta = (w7_0 * cs + (w7 - w7_0) * ca) * ex8;
                                        double tn = w7 * cn * ex8;
                                        if (bd7 == bA) { int c = find_n2i(v7); sf_row[c] += 0.5 * ta; snr_row[c] += 0.5 * tn; }
                                        if (bB >= 0 && bd7 == bB) { cle_val += ta; clnre_val += tn; }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            for (int c = 0; c < degA; ++c) {
                out_4[tk.vt].Sf[i0 * degA + c] = sf_row[c];
                out_4[tk.vt].Snr[i0 * degA + c] = snr_row[c];
            }
            out_4[tk.vt].cle[i0] = cle_val;
            out_4[tk.vt].clnre[i0] = clnre_val;
        }
    });

    return 0;
}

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
    int64_t *total_hits_out) {

    if (!g || !w_edge_hi || !sw_base_v || !g_nosw || !g_sw ||
        !Fch_m || !Fch_s || !sw_m_m || !sw_m_s ||
        !lam12_s_k7 || !sq4_tab_15 || !u3_tab_10 || !out_4) {
        return -1;
    }
    if (exact_m_max < 4 || exact_m_max > 16 || (exact_m_max & 1)) {
        return -2;
    }

    const int L = g->L;
    const int nE = g->nE;
    const int nV = L * L * L * L;
    if (nV > 1024) return -3;

    auto v2i = [L](int x0, int x1, int x2, int x3) -> int {
        return ((x0 * L + x1) * L + x2) * L + x3;
    };

    // Precompute decoded 4D coordinates & L1 distance table [nV x nV]
    std::vector<uint8_t> vx(static_cast<size_t>(nV) * 4);
    for (int vi = 0; vi < nV; ++vi) {
        int t = vi;
        vx[vi * 4 + 3] = static_cast<uint8_t>(t % L); t /= L;
        vx[vi * 4 + 2] = static_cast<uint8_t>(t % L); t /= L;
        vx[vi * 4 + 1] = static_cast<uint8_t>(t % L); t /= L;
        vx[vi * 4 + 0] = static_cast<uint8_t>(t);
    }
    std::vector<uint8_t> dist_tab(static_cast<size_t>(nV) * static_cast<size_t>(nV));
    for (int a = 0; a < nV; ++a) {
        for (int b = 0; b < nV; ++b) {
            int d = std::abs(int(vx[a * 4 + 0]) - int(vx[b * 4 + 0])) +
                    std::abs(int(vx[a * 4 + 1]) - int(vx[b * 4 + 1])) +
                    std::abs(int(vx[a * 4 + 2]) - int(vx[b * 4 + 2])) +
                    std::abs(int(vx[a * 4 + 3]) - int(vx[b * 4 + 3]));
            dist_tab[static_cast<size_t>(a) * nV + b] = static_cast<uint8_t>(d);
        }
    }

    // Compact bitmatrix of undirected link plaquette adjacency
    const int nU = g->n_undir_links;
    const int u_words = (nU + 63) / 64;
    std::vector<uint64_t> adj_u_bits(static_cast<size_t>(nU) * static_cast<size_t>(u_words), 0ULL);
    for (int u = 0; u < nU; ++u) {
        for (int w : g->adj_q_undir[u]) {
            adj_u_bits[static_cast<size_t>(u) * u_words + (w >> 6)] |= (1ULL << (w & 63));
        }
    }

    // Outward-rounded edge weights and CSR transition table
    std::vector<double> we_hi(nE), we_lo(nE);
    for (int i = 0; i < nE; ++i) {
        we_hi[i] = w_edge_hi[i] * (1.0 + 1e-13);
        we_lo[i] = (w_edge_lo ? w_edge_lo[i] : w_edge_hi[i]) * (1.0 - 1e-13);
    }

    std::vector<std::vector<int32_t>> state_by_u(nV);
    for (int i = 0; i < nE; ++i) state_by_u[g->e_u[i]].push_back(i);

    std::vector<int32_t> tr_off(nE + 1, 0);
    std::vector<int32_t> tr_dst;
    std::vector<double> tr_step_hi;
    std::vector<double> tr_step0_lo;
    tr_dst.reserve(static_cast<size_t>(nE) * 16);
    tr_step_hi.reserve(static_cast<size_t>(nE) * 16);
    tr_step0_lo.reserve(static_cast<size_t>(nE) * 16);

    for (int i = 0; i < nE; ++i) {
        int ku = g->e_ku[i], kv = g->e_kv[i], bd1 = g->e_bd[i];
        double sw = sw_base_v[kv];
        int u = g->e_u[i], v = g->e_v[i];
        for (int j : state_by_u[v]) {
            if (g->e_v[j] == u) continue;
            int bd2 = g->e_bd[j], kw = g->e_kv[j];
            int idx3 = (kv * 5 + ku) * 5 + kw;
            double tw_hi = ((bd2 == bd1) ? g_nosw[idx3] : (g_sw[idx3] * sw)) * (1.0 + 1e-13);
            double tw0_lo = ((bd2 == bd1) ? 1.0 : sw) * (1.0 - 1e-13);
            tr_dst.push_back(j);
            tr_step_hi.push_back(tw_hi * we_hi[j] * (1.0 + 1e-14));
            tr_step0_lo.push_back(tw0_lo * we_lo[j] * (1.0 - 1e-14));
        }
        tr_off[i + 1] = static_cast<int32_t>(tr_dst.size());
    }

    int32_t max_bn = 0;
    for (int i = 0; i < nE; ++i) {
        if (g->e_b6[i] > max_bn) max_bn = g->e_b6[i];
        if (g->e_b7[i] > max_bn) max_bn = g->e_b7[i];
    }
    if (max_bn >= 1024) return -4;

    ym_dfs_graph_c_t Gc{};
    Gc.n_states = nE;
    Gc.nV = nV;
    Gc.n_bn = max_bn + 1;
    Gc.n_links = nU;
    Gc.u_words = u_words;
    Gc.u_vi = g->e_u.data();
    Gc.v_vi = g->e_v.data();
    Gc.bd = g->e_bd.data();
    Gc.sp = g->e_spl.data();
    Gc.lid = g->e_undir_lid.data();
    Gc.ku = g->e_ku.data();
    Gc.kv = g->e_kv.data();
    Gc.bn_u = g->e_b6.data();
    Gc.bn_v = g->e_b7.data();
    Gc.w_edge_hi = we_hi.data();
    Gc.w_edge_lo = we_lo.data();
    Gc.tr_off = tr_off.data();
    Gc.tr_dst = tr_dst.data();
    Gc.tr_step_hi = tr_step_hi.data();
    Gc.tr_step0_lo = tr_step0_lo.data();
    Gc.adj_u_bits = adj_u_bits.data();
    Gc.dist_tab = dist_tab.data();

    for (int s = 0; s < 6; ++s) {
        double lr = lam_raw_6 ? lam_raw_6[s] : std::sqrt(std::max(0.0, lam12_s_k7[s]));
        Gc.lam_raw_hi[s] = lr * (1.0 + 1e-13);
        Gc.lam12_s_hi[s] = lam12_s_k7[s] * (1.0 + 1e-13);
    }
    for (int i = 0; i < 15; ++i) {
        Gc.sq4_hi[i] = sq4_tab_15[i] * (1.0 + 1e-13);
    }
    {
        int idx = 0;
        for (int s1 = 3; s1 <= 5; ++s1)
            for (int s2 = s1; s2 <= 5; ++s2)
                for (int s3 = s2; s3 <= 5; ++s3) {
                    Gc.u3_hi[s1][s2][s3] = u3_tab_10[idx++] * (1.0 + 1e-13);
                }
    }
    for (int kv = 0; kv < 5; ++kv) {
        for (int r = 0; r < 5; ++r) {
            double fm = Fch_m[kv * 5 + r];
            double fs = Fch_s[kv * 5 + r];
            Gc.Fch_m_hi[kv][r] = fm * (1.0 + 1e-13);
            Gc.Fch_m_lo[kv][r] = fm * (1.0 - 1e-13);
            Gc.Fch_s_hi[kv][r] = fs * (1.0 + 1e-13);
        }
        Gc.sw_m_hi[kv] = sw_m_m[kv] * (1.0 + 1e-13);
        Gc.sw_m_lo[kv] = sw_m_m[kv] * (1.0 - 1e-13);
        Gc.sw_s_hi[kv] = sw_m_s[kv] * (1.0 + 1e-13);
    }

    const int vpts[4][4] = {{0, 0, 0, 0}, {1, 0, 0, 0}, {1, 1, 0, 0}, {1, 1, 1, 0}};
    const int nbs[4] = {4, 3, 2, 1};

    std::vector<ym_dfs_task_c_t> tasks;
    for (int vt = 0; vt < 4; ++vt) {
        std::memset(&out_4[vt], 0, sizeof(ym_short_loop_res_t));
        int vpt_i = v2i(vpts[vt][0], vpts[vt][1], vpts[vt][2], vpts[vt][3]);
        int kv0 = nbs[vt];
        std::vector<int8_t> bds_v;
        for (int sid : state_by_u[vpt_i]) bds_v.push_back(g->e_bd[sid]);
        std::sort(bds_v.begin(), bds_v.end());
        bds_v.erase(std::unique(bds_v.begin(), bds_v.end()), bds_v.end());
        int bA = bds_v[0];
        int bB = (kv0 >= 2) ? bds_v[1] : -1;
        std::vector<int32_t> sids_A;
        for (int sid : state_by_u[vpt_i]) if (g->e_bd[sid] == bA) sids_A.push_back(sid);
        int degA = static_cast<int>(sids_A.size());
        out_4[vt].degA = degA;
        int16_t n2i_v[6] = {-1, -1, -1, -1, -1, -1};
        for (int idx = 0; idx < degA; ++idx) n2i_v[idx] = g->e_v[sids_A[idx]];

        for (int target_m = exact_m_max; target_m >= 4; target_m -= 2) {
            int use_exact = (target_m <= exact_indep_max) ? 1 : 0;
            for (int i0 = 0; i0 < degA; ++i0) {
                int s0 = sids_A[i0];
                for (int p1 = tr_off[s0]; p1 < tr_off[s0 + 1]; ++p1) {
                    ym_dfs_task_c_t tk{};
                    tk.vt = vt;
                    tk.target_m = target_m;
                    tk.use_exact_indep = use_exact;
                    tk.vpt = vpt_i;
                    tk.kv0 = kv0;
                    tk.bA = bA;
                    tk.bB = bB;
                    tk.degA = degA;
                    tk.i0 = i0;
                    tk.s0 = s0;
                    tk.p1 = p1;
                    for (int k = 0; k < 6; ++k) tk.n2i_v[k] = n2i_v[k];
                    tasks.push_back(tk);
                }
            }
        }
    }

    auto &pool = ThreadPool::instance();
    const int nt = pool.num_threads();
    std::vector<ym_dfs_accum_c_t> accs(static_cast<size_t>(nt));
    for (auto &a : accs) std::memset(&a, 0, sizeof(ym_dfs_accum_c_t));

    pool.parallel_for(static_cast<int64_t>(tasks.size()), 1, [&](int tid, int64_t b0, int64_t b1) {
        ym_exact_cycles_dfs_batch_c(&Gc, tasks.data(), b0, b1, &accs[tid]);
    });

    int64_t total_hits = 0;
    for (int t = 0; t < nt; ++t) {
        if (accs[t].rounding_fail) return -10;
        total_hits += accs[t].hits;
        for (int vt = 0; vt < 4; ++vt) {
            int d = out_4[vt].degA;
            ym_sum_upward_f64_c(d * d, out_4[vt].Sf, accs[t].Sf[vt]);
            ym_sum_upward_f64_c(d * d, out_4[vt].Snr, accs[t].Snr[vt]);
            ym_sum_upward_f64_c(d, out_4[vt].cle, accs[t].cle[vt]);
            ym_sum_upward_f64_c(d, out_4[vt].clnre, accs[t].clnre[vt]);
        }
    }
    if (total_hits_out) *total_hits_out = total_hits;
    return 0;
}

} // namespace ymcore
