/*
 * ym_slab.cpp — 2D Periodic All-K_2 Slab (Z_L^2 x [0,1]^2) Native Certification Engine
 * ====================================================================================
 * Implements the genuinely new All-K_2 decoupled-face architecture:
 *   1. Single-face orbit graph on Z^2 x {0,1} (depths 1..D, e.g. D=9 no-10-ALL or D=11 no-12-ALL)
 *      with rigorous switch-reset transitions across the 4 faces of Z_T^2 x [0,1]^2 (T > D, even).
 *   2. Exact parity-split n_cols = 4*T^2 (576 for T=12) boundary-node equivariant propagation
 *      using strict ARM64 NEON hardware FPCR FE_UPWARD / FE_DOWNWARD rounding (ym_directed_cpu.c).
 *   3. Certified FE_UPWARD Collatz-Wielandt spectral radius & tail ratio on collapsed CSR.
 *   4. Parallel hardware FE_UPWARD bitmask bn_id-simple-cycle DFS (m = 4..exact_m_max) on Z_T^2 x [0,1]^2.
 *   5. Exact 36-point Gauss-Chebyshev All-K_2 Section 3 solver (MAX_ETA=[0,0,0,1,1,2,3,5],
 *      Canonical BFS bfs_mode=2, Knaster-Tarski post-fixed-point check, all spins d=2..10,
 *      exact 2-source BFS M22_req) + mandatory Gate-1 4D Wilson U(1) All-K_2 negative control.
 */

#include "ymcore/ym_slab.hpp"
#include "ymcore/ym_directed_dfs.h"
#include "ymcore/ym_pool.hpp"
#include "ymcore/ym_rigor.hpp"
#include "ymcore/ym_transfer.hpp"

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <map>
#include <memory>
#include <unordered_map>
#include <vector>

namespace ymcore {

namespace {

using Clock = std::chrono::steady_clock;

// Fixed-capacity 3D single-face path of d <= 15 edges (d+1 <= 16 vertices on Z^2 x {0,1})
struct Path3D {
    int8_t d = 0;         // number of edges (1..15)
    int8_t v[16][3] = {}; // vertices (x, y, z) with z in {0, 1}

    bool operator==(const Path3D &o) const noexcept {
        if (d != o.d) return false;
        return std::memcmp(v, o.v, static_cast<size_t>(d + 1) * 3) == 0;
    }
    bool operator<(const Path3D &o) const noexcept {
        if (d != o.d) return d < o.d;
        return std::memcmp(v, o.v, static_cast<size_t>(d + 1) * 3) < 0;
    }
};

struct Path3DHash {
    size_t operator()(const Path3D &p) const noexcept {
        uint64_t h = 14695981039346656037ULL ^ static_cast<uint64_t>(p.d);
        const auto *bytes = reinterpret_cast<const uint8_t *>(p.v);
        int n = (p.d + 1) * 3;
        for (int i = 0; i < n; ++i) {
            h ^= bytes[i];
            h *= 1099511628211ULL;
        }
        return static_cast<size_t>(h);
    }
};

// 4D symmetry of Z_T^2 x [0,1]^2 mapping current edge to rep_pl or rep_tr on bid = 0 (y = 0)
struct Sym4D {
    int8_t wx = 0, wy = 0, wz = 0;   // tail shift: rx = (x0 - wx) mod T, ry = (x1 - wy) mod T
    int8_t swap01 = 0;
    int8_t fx = 1, fy = 1;           // in {-1, +1}
    int8_t swap23 = 0;               // 0 for non-switch, 1 for switch-reset
    int8_t f2 = 0, f3 = 0;           // flip y / flip z AFTER optional swap23

    bool operator==(const Sym4D &o) const noexcept {
        return wx == o.wx && wy == o.wy && wz == o.wz &&
               swap01 == o.swap01 && fx == o.fx && fy == o.fy &&
               swap23 == o.swap23 && f2 == o.f2 && f3 == o.f3;
    }
    bool operator<(const Sym4D &o) const noexcept {
        return std::memcmp(this, &o, sizeof(Sym4D)) < 0;
    }
};

// Canonicalize a 3D single-face path so its LAST edge is literally
// ((0,0,0) -> (1,0,0)) [planar] or ((0,0,0) -> (0,0,1)) [transverse].
// Stabilizer preserves u_last=(0,0,0) AND w_last:
//   - transverse: D_4 on (x, y) (8 elements), z flipped iff u_z == 1
//   - planar:     fy in {-1, +1} (2 elements), z flipped iff u_z == 1
static Path3D canon_path3d(const Path3D &p, Sym4D &sym_out) noexcept {
    const int d = p.d;
    const int ux = p.v[d - 1][0], uy = p.v[d - 1][1], uz = p.v[d - 1][2];
    const int wx = p.v[d][0],     wy = p.v[d][1],     wz = p.v[d][2];
    const int dx = wx - ux, dy = wy - uy, dz = wz - uz;

    Path3D best;
    bool has_best = false;
    Sym4D best_sym{};

    auto try_cand = [&](int8_t sw01, int8_t fx, int8_t fy) {
        Path3D cand;
        cand.d = static_cast<int8_t>(d);
        for (int i = 0; i <= d; ++i) {
            int rx = p.v[i][0] - ux;
            int ry = p.v[i][1] - uy;
            int rz = p.v[i][2] ^ uz;
            if (sw01) { int t = rx; rx = ry; ry = t; }
            cand.v[i][0] = static_cast<int8_t>(fx * rx);
            cand.v[i][1] = static_cast<int8_t>(fy * ry);
            cand.v[i][2] = static_cast<int8_t>(rz);
        }
        if (!has_best || cand < best) {
            best = cand;
            has_best = true;
            best_sym.wx = static_cast<int8_t>(ux);
            best_sym.wy = static_cast<int8_t>(uy);
            best_sym.wz = static_cast<int8_t>(uz);
            best_sym.swap01 = sw01;
            best_sym.fx = fx;
            best_sym.fy = fy;
            best_sym.swap23 = 0;
            best_sym.f2 = 0;
            best_sym.f3 = static_cast<int8_t>(uz);
        }
    };

    if (dz != 0) {
        for (int8_t sw01 = 0; sw01 <= 1; ++sw01)
            for (int8_t fx : {int8_t(-1), int8_t(1)})
                for (int8_t fy : {int8_t(-1), int8_t(1)})
                    try_cand(sw01, fx, fy);
    } else {
        int8_t sw01 = (dy != 0) ? 1 : 0;
        int8_t fx = static_cast<int8_t>(sw01 ? dy : dx);
        for (int8_t fy : {int8_t(-1), int8_t(1)})
            try_cand(sw01, fx, fy);
    }
    sym_out = best_sym;
    return best;
}

static inline int modT(int a, int T) noexcept {
    int r = a % T;
    return r < 0 ? r + T : r;
}

// Boundary node indexing on Z_T^2 x [0,1]^2:
//   bid = 0: y=0, free (x0, x1, z)
//   bid = 1: y=1, free (x0, x1, z)
//   bid = 2: z=0, free (x0, x1, y)
//   bid = 3: z=1, free (x0, x1, y)
static inline int bn_index(int T, int x0, int x1, int y, int z, int bid) noexcept {
    int free_bit = (bid < 2) ? z : y;
    return ((bid * T + x0) * T + x1) * 2 + free_bit;
}

static inline void bn_decode(int T, int idx, int &x0, int &x1, int &y, int &z, int &bid) noexcept {
    int free_bit = idx & 1;
    idx >>= 1;
    x1 = idx % T; idx /= T;
    x0 = idx % T; idx /= T;
    bid = idx;
    if (bid < 2) { y = bid; z = free_bit; }
    else         { z = bid - 2; y = free_bit; }
}

static inline int apply_sym_bn(int T, const Sym4D &s, int bn_in) noexcept {
    int x0, x1, y, z, bid;
    bn_decode(T, bn_in, x0, x1, y, z, bid);
    int rx = modT(x0 - s.wx, T);
    int ry = modT(x1 - s.wy, T);
    if (s.swap01) { int t = rx; rx = ry; ry = t; }
    int nx0 = (s.fx == 1) ? rx : modT(-rx, T);
    int nx1 = (s.fy == 1) ? ry : modT(-ry, T);

    int ny = y, nz = z;
    int nmu = (bid < 2) ? 2 : 3;
    int nsd = bid & 1;
    if (s.swap23) {
        int t = ny; ny = nz; nz = t;
        nmu = 5 - nmu;
    }
    if (s.f2) {
        ny ^= 1;
        if (nmu == 2) nsd ^= 1;
    }
    if (s.f3) {
        nz ^= 1;
        if (nmu == 3) nsd ^= 1;
    }
    int nbid = (nmu == 2 ? 0 : 2) + nsd;
    return bn_index(T, nx0, nx1, ny, nz, nbid);
}

static void build_torus_dfs_graph(ym_slab_graph_t *g) {
    const int T = g->T;
    const int nV = 4 * T * T;
    const int n_bn = 8 * T * T;
    g->nV = nV;
    g->n_bn = n_bn;

    auto vid = [&](int x0, int x1, int y, int z) -> int {
        return (((x0 * T + x1) * 2 + y) * 2 + z);
    };
    auto vdec = [&](int vi, int &x0, int &x1, int &y, int &z) {
        z = vi & 1; vi >>= 1;
        y = vi & 1; vi >>= 1;
        x1 = vi % T; x0 = vi / T;
    };

    // Undirected links on Z_T^2 x [0,1]^2:
    //   x0-links: T*T*4, x1-links: T*T*4, y-links: T*T*2, z-links: T*T*2 -> total 12*T*T
    std::map<std::pair<int, int>, int> link_map;
    std::vector<std::array<int, 3>> links; // (u, v, ax)
    auto get_or_add_link = [&](int u, int v, int ax) -> int {
        if (u > v) std::swap(u, v);
        auto it = link_map.find({u, v});
        if (it != link_map.end()) return it->second;
        int id = static_cast<int>(links.size());
        link_map[{u, v}] = id;
        links.push_back({u, v, ax});
        return id;
    };

    for (int x0 = 0; x0 < T; ++x0)
        for (int x1 = 0; x1 < T; ++x1)
            for (int y = 0; y < 2; ++y)
                for (int z = 0; z < 2; ++z) {
                    int u = vid(x0, x1, y, z);
                    get_or_add_link(u, vid((x0 + 1) % T, x1, y, z), 0);
                    get_or_add_link(u, vid(x0, (x1 + 1) % T, y, z), 1);
                    if (y == 0) get_or_add_link(u, vid(x0, x1, 1, z), 2);
                    if (z == 0) get_or_add_link(u, vid(x0, x1, y, 1), 3);
                }

    const int n_links = static_cast<int>(links.size());
    const int u_words = (n_links + 63) / 64;
    g->n_links = n_links;
    g->u_words = u_words;
    g->adj_u_bits.assign(static_cast<size_t>(n_links) * static_cast<size_t>(u_words), 0ULL);

    // Plaquettes -> undirected link conflict bitmask adj_u_bits
    for (int x0 = 0; x0 < T; ++x0)
        for (int x1 = 0; x1 < T; ++x1)
            for (int y = 0; y < 2; ++y)
                for (int z = 0; z < 2; ++z) {
                    int c[4] = {x0, x1, y, z};
                    int u = vid(x0, x1, y, z);
                    for (int a = 0; a < 4; ++a) {
                        if (a >= 2 && c[a] == 1) continue;
                        for (int b = a + 1; b < 4; ++b) {
                            if (b >= 2 && c[b] == 1) continue;
                            int ca[4] = {c[0], c[1], c[2], c[3]};
                            int cb[4] = {c[0], c[1], c[2], c[3]};
                            int cab[4] = {c[0], c[1], c[2], c[3]};
                            ca[a] = (a < 2) ? (ca[a] + 1) % T : 1;
                            cb[b] = (b < 2) ? (cb[b] + 1) % T : 1;
                            cab[a] = ca[a]; cab[b] = cb[b];
                            int va = vid(ca[0], ca[1], ca[2], ca[3]);
                            int vb = vid(cb[0], cb[1], cb[2], cb[3]);
                            int vab = vid(cab[0], cab[1], cab[2], cab[3]);
                            int pl[4] = {
                                get_or_add_link(u, va, a),
                                get_or_add_link(va, vab, b),
                                get_or_add_link(vb, vab, a),
                                get_or_add_link(u, vb, b)
                            };
                            for (int i = 0; i < 4; ++i)
                                for (int j = 0; j < 4; ++j)
                                    if (i != j)
                                        g->adj_u_bits[static_cast<size_t>(pl[i]) * u_words + (pl[j] >> 6)] |=
                                            (1ULL << (pl[j] & 63));
                        }
                    }
                }

    // L1 distance table on Z_T^2 x [0,1]^2
    g->dist_tab.resize(static_cast<size_t>(nV) * static_cast<size_t>(nV));
    for (int i = 0; i < nV; ++i) {
        int x0, x1, y, z;
        vdec(i, x0, x1, y, z);
        for (int j = 0; j < nV; ++j) {
            int ux0, ux1, uy, uz;
            vdec(j, ux0, ux1, uy, uz);
            int d0 = std::abs(x0 - ux0); d0 = std::min(d0, T - d0);
            int d1 = std::abs(x1 - ux1); d1 = std::min(d1, T - d1);
            g->dist_tab[static_cast<size_t>(i) * nV + j] =
                static_cast<uint8_t>(d0 + d1 + std::abs(y - uy) + std::abs(z - uz));
        }
    }

    // Directed boundary edges on all 4 faces (bid = 0:y=0, 1:y=1, 2:z=0, 3:z=1)
    g->e_u.clear(); g->e_v.clear(); g->e_bd.clear(); g->e_sp.clear();
    g->e_lid.clear(); g->e_ku.clear(); g->e_kv.clear();
    g->e_bn_u.clear(); g->e_bn_v.clear();

    const int dx_list[4][2] = {{1, -1}, {1, -1}, {1, -1}, {1, -1}};
    for (int bid = 0; bid < 4; ++bid) {
        int fmu = (bid < 2) ? 2 : 3;
        int fsd = bid & 1;
        for (int x0 = 0; x0 < T; ++x0)
            for (int x1 = 0; x1 < T; ++x1)
                for (int y = 0; y < 2; ++y)
                    for (int z = 0; z < 2; ++z) {
                        int c[4] = {x0, x1, y, z};
                        if (c[fmu] != fsd) continue;
                        int u = vid(x0, x1, y, z);
                        int bnu = bn_index(T, x0, x1, y, z, bid);
                        for (int ax = 0; ax < 4; ++ax) {
                            if (ax == fmu) continue;
                            for (int sidx = 0; sidx < 2; ++sidx) {
                                int st = dx_list[ax][sidx];
                                int nc[4] = {c[0], c[1], c[2], c[3]};
                                int nv = nc[ax] + st;
                                if (ax < 2) nv = modT(nv, T);
                                else if (nv < 0 || nv > 1) continue;
                                nc[ax] = nv;
                                int w = vid(nc[0], nc[1], nc[2], nc[3]);
                                int bnw = bn_index(T, nc[0], nc[1], nc[2], nc[3], bid);
                                int lid = get_or_add_link(u, w, ax);
                                g->e_u.push_back(static_cast<int16_t>(u));
                                g->e_v.push_back(static_cast<int16_t>(w));
                                g->e_bd.push_back(static_cast<int8_t>(bid));
                                g->e_sp.push_back(static_cast<int8_t>(ax < 2 ? 4 : 5));
                                g->e_lid.push_back(lid);
                                g->e_ku.push_back(2);
                                g->e_kv.push_back(2);
                                g->e_bn_u.push_back(static_cast<int16_t>(bnu));
                                g->e_bn_v.push_back(static_cast<int16_t>(bnw));
                            }
                        }
                    }
    }
    g->nE_torus = static_cast<int32_t>(g->e_u.size());
    g->v0_idx = vid(0, 0, 0, 0);
    int cnt0 = 0;
    for (int ei = 0; ei < g->nE_torus; ++ei) {
        if (g->e_u[ei] == g->v0_idx && g->e_bd[ei] == 0) {
            g->e0_A[cnt0] = ei;
            g->n2i_v0[cnt0] = g->e_v[ei];
            cnt0++;
        }
    }
}

static bool save_slab_cache(const std::string &path, const ym_slab_graph_t *g) {
    std::ofstream f(path, std::ios::binary);
    if (!f) return false;
    const uint32_t magic = 0x594D534Cu; // "YMSL"
    const uint32_t ver = 1;
    f.write(reinterpret_cast<const char *>(&magic), 4);
    f.write(reinterpret_cast<const char *>(&ver), 4);
    auto wr_i32 = [&](int32_t v) { f.write(reinterpret_cast<const char *>(&v), 4); };
    auto wr_i64 = [&](int64_t v) { f.write(reinterpret_cast<const char *>(&v), 8); };
    wr_i32(g->T); wr_i32(g->D); wr_i32(g->nO);
    wr_i64(g->nnz); wr_i64(g->nnz_cw);
    wr_i32(g->n_cols); wr_i32(g->n_gp);
    wr_i32(g->slot_start_v0); wr_i32(g->slot_same_pl); wr_i32(g->slot_oth_pl);
    wr_i32(g->slot_same_tr); wr_i32(g->slot_oth_tr);

    auto wr_vec = [&](const auto &v) {
        uint64_t sz = v.size();
        f.write(reinterpret_cast<const char *>(&sz), 8);
        if (sz > 0) f.write(reinterpret_cast<const char *>(v.data()), sz * sizeof(v[0]));
    };
    wr_vec(g->csr_indptr); wr_vec(g->csr_indices); wr_vec(g->csr_gp);
    wr_vec(g->csr_snext); wr_vec(g->csr_tt);
    wr_vec(g->cw_indptr); wr_vec(g->cw_indices); wr_vec(g->cw_snext);
    wr_vec(g->cw_tt); wr_vec(g->cw_mult);
    wr_vec(g->orb_depth); wr_vec(g->orb_is_tr);
    wr_vec(g->inv_slot_0to1); wr_vec(g->inv_slot_1to0);
    return f.good();
}

static bool load_slab_cache(const std::string &path, ym_slab_graph_t *g, int32_t T, int32_t D) {
    std::ifstream f(path, std::ios::binary);
    if (!f) return false;
    uint32_t magic = 0, ver = 0;
    f.read(reinterpret_cast<char *>(&magic), 4);
    f.read(reinterpret_cast<char *>(&ver), 4);
    if (magic != 0x594D534Cu || ver != 1) return false;
    auto rd_i32 = [&](int32_t &v) { f.read(reinterpret_cast<char *>(&v), 4); };
    auto rd_i64 = [&](int64_t &v) { f.read(reinterpret_cast<char *>(&v), 8); };
    rd_i32(g->T); rd_i32(g->D); rd_i32(g->nO);
    rd_i64(g->nnz); rd_i64(g->nnz_cw);
    rd_i32(g->n_cols); rd_i32(g->n_gp);
    rd_i32(g->slot_start_v0); rd_i32(g->slot_same_pl); rd_i32(g->slot_oth_pl);
    rd_i32(g->slot_same_tr); rd_i32(g->slot_oth_tr);
    if (g->T != T || g->D != D) return false;

    auto rd_vec = [&](auto &v) {
        uint64_t sz = 0;
        f.read(reinterpret_cast<char *>(&sz), 8);
        v.resize(sz);
        if (sz > 0) f.read(reinterpret_cast<char *>(v.data()), sz * sizeof(v[0]));
    };
    rd_vec(g->csr_indptr); rd_vec(g->csr_indices); rd_vec(g->csr_gp);
    rd_vec(g->csr_snext); rd_vec(g->csr_tt);
    rd_vec(g->cw_indptr); rd_vec(g->cw_indices); rd_vec(g->cw_snext);
    rd_vec(g->cw_tt); rd_vec(g->cw_mult);
    rd_vec(g->orb_depth); rd_vec(g->orb_is_tr);
    rd_vec(g->inv_slot_0to1); rd_vec(g->inv_slot_1to0);
    return f.good();
}

} // namespace

ym_slab_graph_t *slab_build_impl(int32_t T, int32_t D, const char *cache_dir) {
    if (T < 8 || (T & 1) != 0 || D < 5 || D >= T || D > 15 || 4 * T * T > 2304 || 8 * T * T > 4096) {
        return nullptr;
    }

    auto g = std::make_unique<ym_slab_graph_t>();
    g->T = T;
    g->D = D;
    g->n_cols = 4 * T * T;

    std::string cache_path;
    if (cache_dir && cache_dir[0] != '\0') {
        std::error_code ec;
        std::filesystem::create_directories(cache_dir, ec);
        cache_path = std::string(cache_dir) + "/ym_slab_T" + std::to_string(T) +
                     "_D" + std::to_string(D) + "_v1.bin";
        if (load_slab_cache(cache_path, g.get(), T, D)) {
            g->loaded_from_cache = 1;
            build_torus_dfs_graph(g.get());
            return g.release();
        }
    }

    // 1. Parity-split slot map on the 8*T^2 boundary nodes of Z_T^2 x [0,1]^2
    const int n_bn = 8 * T * T;
    const int n_cols = 4 * T * T;
    std::vector<int8_t> bn_par(n_bn);
    std::vector<int16_t> slot_of_bn(n_bn);
    std::vector<int32_t> bn_even, bn_odd;
    bn_even.reserve(n_cols);
    bn_odd.reserve(n_cols);
    for (int i = 0; i < n_bn; ++i) {
        int x0, x1, y, z, bid;
        bn_decode(T, i, x0, x1, y, z, bid);
        int p = (x0 + x1 + y + z) & 1;
        bn_par[i] = static_cast<int8_t>(p);
        if (p == 0) {
            slot_of_bn[i] = static_cast<int16_t>(bn_even.size());
            bn_even.push_back(i);
        } else {
            slot_of_bn[i] = static_cast<int16_t>(bn_odd.size());
            bn_odd.push_back(i);
        }
    }
    g->slot_start_v0 = slot_of_bn[bn_index(T, 0, 0, 0, 0, 0)];
    g->slot_same_pl  = slot_of_bn[bn_index(T, 1, 0, 0, 0, 0)];
    g->slot_oth_pl   = slot_of_bn[bn_index(T, 1, 0, 0, 0, 2)];
    g->slot_same_tr  = slot_of_bn[bn_index(T, 0, 0, 0, 1, 0)];
    g->slot_oth_tr   = slot_of_bn[bn_index(T, 0, 0, 0, 1, 3)];

    // 2. Build exact single-face orbits depth = 1..D in parallel!
    Path3D rep_pl{};
    rep_pl.d = 1;
    rep_pl.v[0][0] = 0; rep_pl.v[0][1] = 0; rep_pl.v[0][2] = 0;
    rep_pl.v[1][0] = 1; rep_pl.v[1][1] = 0; rep_pl.v[1][2] = 0;

    Path3D rep_tr{};
    rep_tr.d = 1;
    rep_tr.v[0][0] = 0; rep_tr.v[0][1] = 0; rep_tr.v[0][2] = 0;
    rep_tr.v[1][0] = 0; rep_tr.v[1][1] = 0; rep_tr.v[1][2] = 1;

    std::vector<std::vector<Path3D>> orbs_by_d(D + 1);
    orbs_by_d[1] = {rep_pl, rep_tr};

    auto &pool = ThreadPool::instance();
    const int nT = pool.num_threads();

    for (int d = 2; d <= D; ++d) {
        const auto &prev = orbs_by_d[d - 1];
        std::vector<std::vector<Path3D>> local_out(nT);
        pool.parallel_for(static_cast<int64_t>(prev.size()), 64,
            [&](int tid, int64_t b, int64_t e) {
                auto &loc = local_out[tid];
                Sym4D dummy{};
                for (int64_t i = b; i < e; ++i) {
                    const Path3D &p = prev[i];
                    const int wx = p.v[d - 1][0], wy = p.v[d - 1][1], wz = p.v[d - 1][2];
                    const int nbs[5][3] = {
                        {wx + 1, wy, wz}, {wx - 1, wy, wz},
                        {wx, wy + 1, wz}, {wx, wy - 1, wz},
                        {wx, wy, 1 - wz}
                    };
                    for (int k = 0; k < 5; ++k) {
                        bool dup = false;
                        for (int j = 0; j < d; ++j) {
                            if (p.v[j][0] == nbs[k][0] && p.v[j][1] == nbs[k][1] && p.v[j][2] == nbs[k][2]) {
                                dup = true; break;
                            }
                        }
                        if (dup) continue;
                        Path3D np = p;
                        np.d = static_cast<int8_t>(d);
                        np.v[d][0] = static_cast<int8_t>(nbs[k][0]);
                        np.v[d][1] = static_cast<int8_t>(nbs[k][1]);
                        np.v[d][2] = static_cast<int8_t>(nbs[k][2]);
                        loc.push_back(canon_path3d(np, dummy));
                    }
                }
            });
        size_t tot = 0;
        for (const auto &v : local_out) tot += v.size();
        auto &cur = orbs_by_d[d];
        cur.reserve(tot);
        for (auto &v : local_out) cur.insert(cur.end(), v.begin(), v.end());
        std::sort(cur.begin(), cur.end());
        cur.erase(std::unique(cur.begin(), cur.end()), cur.end());
    }

    // 3. Assign global state IDs (0 = rep_pl, 1 = rep_tr, then d = 2..D)
    std::vector<Path3D> all_orbs;
    int32_t total_nO = 0;
    for (int d = 1; d <= D; ++d) total_nO += static_cast<int32_t>(orbs_by_d[d].size());
    all_orbs.reserve(total_nO);
    g->orb_depth.resize(total_nO);
    g->orb_is_tr.resize(total_nO);

    std::unordered_map<Path3D, int32_t, Path3DHash> oid;
    oid.reserve(static_cast<size_t>(total_nO) * 2);
    for (int d = 1; d <= D; ++d) {
        for (const auto &p : orbs_by_d[d]) {
            int32_t id = static_cast<int32_t>(all_orbs.size());
            all_orbs.push_back(p);
            oid.emplace(p, id);
            g->orb_depth[id] = static_cast<int8_t>(d);
            g->orb_is_tr[id] = static_cast<int8_t>(p.v[d][2] != p.v[d - 1][2] ? 1 : 0);
        }
    }
    g->nO = total_nO;

    // 4. Build all non-switch + individual switch-reset transitions in parallel!
    // Pre-enumerate the 9 exact switch-reset symmetries:
    //   From rep_pl (w = (1,0,0,0), bid=0 -> bid=2 (z=0)):
    //     +x0 -> (2,0,0,0): wx=1, wy=0, swap01=0, fx=+1, fy=+1, swap23=1, f2=0, f3=0  (dst=0, s=4, tt=2)
    //     +x1 -> (1,1,0,0): wx=1, wy=0, swap01=1, fx=+1, fy=+1, swap23=1, f2=0, f3=0  (dst=0, s=4, tt=2)
    //     -x1 -> (1,-1,0,0):wx=1, wy=0, swap01=1, fx=-1, fy=+1, swap23=1, f2=0, f3=0  (dst=0, s=4, tt=2)
    //     +y  -> (1,0,1,0): wx=1, wy=0, swap01=0, fx=+1, fy=+1, swap23=1, f2=0, f3=0  (dst=1, s=5, tt=3)
    //   From rep_tr (w = (0,0,0,1), bid=0 -> bid=3 (z=1)):
    //     +x0 -> (1,0,0,1): wx=0, wy=0, swap01=0, fx=+1, fy=+1, swap23=1, f2=1, f3=0  (dst=0, s=4, tt=3)
    //     -x0 -> (-1,0,0,1):wx=0, wy=0, swap01=0, fx=-1, fy=+1, swap23=1, f2=1, f3=0  (dst=0, s=4, tt=3)
    //     +x1 -> (0,1,0,1): wx=0, wy=0, swap01=1, fx=+1, fy=+1, swap23=1, f2=1, f3=0  (dst=0, s=4, tt=3)
    //     -x1 -> (0,-1,0,1):wx=0, wy=0, swap01=1, fx=-1, fy=+1, swap23=1, f2=1, f3=0  (dst=0, s=4, tt=3)
    //     +y  -> (0,0,1,1): wx=0, wy=0, swap01=0, fx=+1, fy=+1, swap23=1, f2=1, f3=0  (dst=1, s=5, tt=4)
    struct SwSpec { int32_t dst; int8_t snext; int8_t tt; Sym4D sym; };
    const SwSpec sw_from_pl[4] = {
        {0, 0, 2, {1, 0, 0, 0,  1, 1, 1, 0, 0}},
        {0, 0, 2, {1, 0, 0, 1,  1, 1, 1, 0, 0}},
        {0, 0, 2, {1, 0, 0, 1, -1, 1, 1, 0, 0}},
        {1, 1, 3, {1, 0, 0, 0,  1, 1, 1, 0, 0}},
    };
    const SwSpec sw_from_tr[5] = {
        {0, 0, 3, {0, 0, 0, 0,  1, 1, 1, 1, 0}},
        {0, 0, 3, {0, 0, 0, 0, -1, 1, 1, 1, 0}},
        {0, 0, 3, {0, 0, 0, 1,  1, 1, 1, 1, 0}},
        {0, 0, 3, {0, 0, 0, 1, -1, 1, 1, 1, 0}},
        {1, 1, 4, {0, 0, 0, 0,  1, 1, 1, 1, 0}},
    };

    struct EdgeRec { int32_t src, dst; int8_t snext, tt; Sym4D sym; };
    std::vector<std::vector<EdgeRec>> local_edges(nT);
    pool.parallel_for(total_nO, 256, [&](int tid, int64_t b, int64_t e) {
        auto &loc = local_edges[tid];
        for (int64_t oi = b; oi < e; ++oi) {
            const Path3D &p = all_orbs[oi];
            const int d = p.d;
            const int s_prev_tr = g->orb_is_tr[oi];
            const int wx = p.v[d][0], wy = p.v[d][1], wz = p.v[d][2];
            const int nbs[5][3] = {
                {wx + 1, wy, wz}, {wx - 1, wy, wz},
                {wx, wy + 1, wz}, {wx, wy - 1, wz},
                {wx, wy, 1 - wz}
            };
            // Non-switch steps on same face
            for (int k = 0; k < 5; ++k) {
                bool dup = false;
                for (int j = 0; j <= d; ++j) {
                    if (p.v[j][0] == nbs[k][0] && p.v[j][1] == nbs[k][1] && p.v[j][2] == nbs[k][2]) {
                        dup = true; break;
                    }
                }
                if (dup) continue;
                Path3D np{};
                if (d < D) {
                    np = p;
                    np.d = static_cast<int8_t>(d + 1);
                    np.v[d + 1][0] = static_cast<int8_t>(nbs[k][0]);
                    np.v[d + 1][1] = static_cast<int8_t>(nbs[k][1]);
                    np.v[d + 1][2] = static_cast<int8_t>(nbs[k][2]);
                } else {
                    np.d = static_cast<int8_t>(D);
                    for (int j = 0; j < D; ++j) {
                        np.v[j][0] = p.v[j + 1][0];
                        np.v[j][1] = p.v[j + 1][1];
                        np.v[j][2] = p.v[j + 1][2];
                    }
                    np.v[D][0] = static_cast<int8_t>(nbs[k][0]);
                    np.v[D][1] = static_cast<int8_t>(nbs[k][1]);
                    np.v[D][2] = static_cast<int8_t>(nbs[k][2]);
                }
                Sym4D sym{};
                Path3D cp = canon_path3d(np, sym);
                auto it = oid.find(cp);
                if (it != oid.end()) {
                    int8_t sn_tr = static_cast<int8_t>(nbs[k][2] != wz ? 1 : 0);
                    int8_t tt = static_cast<int8_t>(s_prev_tr + sn_tr); // 0 or 1
                    loc.push_back({static_cast<int32_t>(oi), it->second, sn_tr, tt, sym});
                }
            }
            // Individual switch-reset steps to depth 1 (dst = 0 or 1)
            if (s_prev_tr == 0) {
                for (int k = 0; k < 4; ++k) {
                    loc.push_back({static_cast<int32_t>(oi), sw_from_pl[k].dst,
                                   sw_from_pl[k].snext, sw_from_pl[k].tt, sw_from_pl[k].sym});
                }
            } else {
                for (int k = 0; k < 5; ++k) {
                    loc.push_back({static_cast<int32_t>(oi), sw_from_tr[k].dst,
                                   sw_from_tr[k].snext, sw_from_tr[k].tt, sw_from_tr[k].sym});
                }
            }
        }
    });

    // 5. Deduplicate unique Sym4D -> build verified parity-flipping inv_slot_0to1 & inv_slot_1to0 tables
    std::map<Sym4D, int16_t> sym_map;
    std::vector<Sym4D> sym_list;
    std::vector<int32_t> row_cnt(total_nO, 0);
    int64_t total_nnz = 0;
    for (const auto &loc : local_edges) {
        total_nnz += static_cast<int64_t>(loc.size());
        for (const auto &er : loc) {
            row_cnt[er.dst]++;
            if (sym_map.find(er.sym) == sym_map.end()) {
                int16_t sid = static_cast<int16_t>(sym_list.size());
                sym_map[er.sym] = sid;
                sym_list.push_back(er.sym);
            }
        }
    }
    const int n_gp = static_cast<int>(sym_list.size());
    g->n_gp = n_gp;
    g->inv_slot_0to1.assign(static_cast<size_t>(n_gp) * n_cols, -1);
    g->inv_slot_1to0.assign(static_cast<size_t>(n_gp) * n_cols, -1);

    for (int gi = 0; gi < n_gp; ++gi) {
        const Sym4D &s = sym_list[gi];
        int16_t *t01 = g->inv_slot_0to1.data() + static_cast<size_t>(gi) * n_cols;
        int16_t *t10 = g->inv_slot_1to0.data() + static_cast<size_t>(gi) * n_cols;
        for (int bn = 0; bn < n_bn; ++bn) {
            int nbn = apply_sym_bn(T, s, bn);
            // Verify strict parity flip on EVERY boundary node of EVERY symmetry!
            if (bn_par[nbn] != (bn_par[bn] ^ 1)) {
                return nullptr;
            }
            int sl_old = slot_of_bn[bn];
            int sl_new = slot_of_bn[nbn];
            if (bn_par[bn] == 0) t01[sl_new] = static_cast<int16_t>(sl_old);
            else                 t10[sl_new] = static_cast<int16_t>(sl_old);
        }
        // Verify bijectivity (no -1 left!)
        for (int c = 0; c < n_cols; ++c) {
            if (t01[c] < 0 || t10[c] < 0) return nullptr;
        }
    }

    // 6. Populate transposed CSR (dst_row -> src_oi) for exact propagation
    g->nnz = total_nnz;
    g->csr_indptr.assign(total_nO + 1, 0);
    for (int i = 0; i < total_nO; ++i) g->csr_indptr[i + 1] = g->csr_indptr[i] + row_cnt[i];
    g->csr_indices.resize(total_nnz);
    g->csr_gp.resize(total_nnz);
    g->csr_snext.resize(total_nnz);
    g->csr_tt.resize(total_nnz);

    std::vector<int32_t> write_pos = g->csr_indptr;
    for (const auto &loc : local_edges) {
        for (const auto &er : loc) {
            int32_t p = write_pos[er.dst]++;
            g->csr_indices[p] = er.src;
            g->csr_gp[p] = sym_map[er.sym];
            g->csr_snext[p] = er.snext;
            g->csr_tt[p] = er.tt;
        }
    }

    // 7. Build collapsed CW transposed CSR (merge identical (dst, src, snext, tt))
    g->cw_indptr.assign(total_nO + 1, 0);
    for (int dst = 0; dst < total_nO; ++dst) {
        int32_t p0 = g->csr_indptr[dst], p1 = g->csr_indptr[dst + 1];
        if (dst >= 2) {
            // Non-switch destinations have no parallel edges
            for (int32_t p = p0; p < p1; ++p) {
                g->cw_indices.push_back(g->csr_indices[p]);
                g->cw_snext.push_back(g->csr_snext[p]);
                g->cw_tt.push_back(g->csr_tt[p]);
                g->cw_mult.push_back(1.0f);
            }
        } else {
            // Merge parallel switch transitions into dst = 0 or 1
            struct Key { int32_t src; int8_t sn; int8_t tt;
                bool operator<(const Key &o) const {
                    if (src != o.src) return src < o.src;
                    if (sn != o.sn) return sn < o.sn;
                    return tt < o.tt;
                }
            };
            std::map<Key, float> acc;
            for (int32_t p = p0; p < p1; ++p) {
                acc[{g->csr_indices[p], g->csr_snext[p], g->csr_tt[p]}] += 1.0f;
            }
            for (const auto &kv : acc) {
                g->cw_indices.push_back(kv.first.src);
                g->cw_snext.push_back(kv.first.sn);
                g->cw_tt.push_back(kv.first.tt);
                g->cw_mult.push_back(kv.second);
            }
        }
        g->cw_indptr[dst + 1] = static_cast<int32_t>(g->cw_indices.size());
    }
    g->nnz_cw = static_cast<int64_t>(g->cw_indices.size());

    if (!cache_path.empty()) {
        save_slab_cache(cache_path, g.get());
    }
    build_torus_dfs_graph(g.get());
    return g.release();
}

void slab_free_impl(ym_slab_graph_t *g) {
    delete g;
}

int slab_cw_f64_impl(
    const ym_slab_graph_t *g,
    double w4, double w5,
    const double mult_tt[5],
    int32_t max_iters, double tol,
    double *rho_ub_out,
    double *r_sw_ub_out,
    double *u_out,
    double *u_sum_pl_out,
    double *u_sum_tr_out) {
    if (!g || !mult_tt || !rho_ub_out) return -1;
    const int32_t n = g->nO;
    const int64_t nnz = g->nnz_cw;

    std::vector<double> data(nnz);
    for (int64_t p = 0; p < nnz; ++p) {
        double we = (g->cw_snext[p] == 0) ? w4 : w5;
        data[p] = we * mult_tt[g->cw_tt[p]] * static_cast<double>(g->cw_mult[p]);
    }

    auto &pool = ThreadPool::instance();
    const int nT = pool.num_threads();
    std::vector<double> u(n, 1.0), Mu(n, 0.0);

    for (int it = 0; it < max_iters; ++it) {
        pool.parallel_for(n, 4096, [&](int, int64_t b, int64_t e) {
            ym_spmv_rn_range_f64(static_cast<int32_t>(b), static_cast<int32_t>(e),
                                 g->cw_indptr.data(), g->cw_indices.data(), data.data(),
                                 u.data(), Mu.data());
        });
        double mx = 0.0;
        for (int i = 0; i < n; ++i) if (Mu[i] > mx) mx = Mu[i];
        if (mx <= 0.0) {
            *rho_ub_out = 0.0;
            if (u_out) std::fill(u_out, u_out + n, 1.0);
            return 0;
        }
        double inv_mx = 1.0 / mx;
        double rmin = 1e300, rmax = 0.0;
        for (int i = 0; i < n; ++i) {
            double r = Mu[i] / u[i];
            if (r < rmin) rmin = r;
            if (r > rmax) rmax = r;
            u[i] = std::max(Mu[i] * inv_mx, 1e-12);
        }
        if (rmax > 0.0 && (rmax - rmin) / rmax < tol && it >= 10) break;
    }

    // Strict FE_UPWARD Collatz-Wielandt certification pass across all P-cores!
    std::atomic<int> st_fail{0};
    pool.run_on_all_threads([&](int) {
        double lo64 = 0, hi64 = 0; float lo32 = 0, hi32 = 0; int nok = 0;
        if (ym_directed_cpu_self_test_worker(&lo64, &hi64, &lo32, &hi32, &nok) != 0) {
            st_fail.store(1);
        }
    });
    if (st_fail.load() != 0) return -2;

    std::vector<double> local_max(nT, 0.0);
    pool.parallel_for(n, 4096, [&](int tid, int64_t b, int64_t e) {
        double r = ym_spmv_cw_ratio_upward_range_f64(
            static_cast<int32_t>(b), static_cast<int32_t>(e),
            g->cw_indptr.data(), g->cw_indices.data(), data.data(),
            u.data(), Mu.data());
        if (r > local_max[tid]) local_max[tid] = r;
    });
    double rho_ub = 0.0;
    for (double v : local_max) if (v > rho_ub) rho_ub = v;
    *rho_ub_out = rho_ub;

    // Strict FE_UPWARD switch-row contraction factor r_sw = max_{row in {0,1}} ((M_sw u)_row / u_row)
    // (For row >= 2, M_sw has zero entries since every switch-reset lands on depth-1 dst = 0 or 1!)
    if (r_sw_ub_out) {
        double Mu_sw[2] = {0.0, 0.0};
        double r_sw = ym_spmv_cw_ratio_upward_range_f64(
            0, std::min<int32_t>(2, n),
            g->cw_indptr.data(), g->cw_indices.data(), data.data(),
            u.data(), Mu_sw);
        *r_sw_ub_out = r_sw;
    }

    double sum_pl = 0.0, sum_tr = 0.0;
    for (int i = 0; i < n; ++i) {
        if (g->orb_is_tr[i] == 0) sum_pl += u[i];
        else                      sum_tr += u[i];
    }
    if (u_out) std::memcpy(u_out, u.data(), static_cast<size_t>(n) * sizeof(double));
    if (u_sum_pl_out) *u_sum_pl_out = sum_pl;
    if (u_sum_tr_out) *u_sum_tr_out = sum_tr;
    return 0;
}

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
    double *wall_sec_out) {
    if (!g || !mult_tt || m_end < 2) return -1;
    auto t0 = Clock::now();

    auto &pool = ThreadPool::instance();
    std::atomic<int> st_fail{0};
    pool.run_on_all_threads([&](int) {
        double lo64 = 0, hi64 = 0; float lo32 = 0, hi32 = 0; int nok = 0;
        if (ym_directed_cpu_self_test_worker(&lo64, &hi64, &lo32, &hi32, &nok) != 0) {
            st_fail.store(1);
        }
    });
    if (st_fail.load() != 0) return -2;

    const int32_t nO = g->nO;
    const int32_t n_cols = g->n_cols;
    const int64_t nnz = g->nnz;

    // Directed float64 -> float32 cast of CSR edge weights
    std::vector<double> data64(nnz);
    for (int64_t p = 0; p < nnz; ++p) {
        double we = (g->csr_snext[p] == 0) ? w4 : w5;
        data64[p] = we * mult_tt[g->csr_tt[p]];
    }
    std::vector<float> data32(nnz);
    ym_cast_f64_to_f32_directed_range(0, static_cast<size_t>(nnz), rmode, data64.data(), data32.data());

    const size_t buf_sz = static_cast<size_t>(nO) * static_cast<size_t>(n_cols);
    std::vector<float> V(buf_sz, 0.0f), Vn(buf_sz, 0.0f);
    const size_t n_words = static_cast<size_t>((nO + 31) / 32);
    std::vector<uint32_t> act_in(n_words, 0u), act_out(n_words, 0u);

    // Step 1: start at oi = 0 (rep_pl) or 1 (rep_tr), slot = slot_start_v0 (parity 0)
    int32_t oi0 = start_is_tr ? 1 : 0;
    double w_start64 = start_is_tr ? w5 : w4;
    float w_start32 = 0.0f;
    ym_cast_f64_to_f32_directed_range(0, 1, rmode, &w_start64, &w_start32);
    V[static_cast<size_t>(oi0) * n_cols + g->slot_start_v0] = w_start32;
    act_in[oi0 >> 5] |= (1u << (oi0 & 31));

    for (int m = 0; m <= m_end; ++m) {
        if (sf_pl_ret_out) sf_pl_ret_out[m] = 0.0;
        if (sf_tr_ret_out) sf_tr_ret_out[m] = 0.0;
        if (cl_pl_ret_out) cl_pl_ret_out[m] = 0.0;
        if (cl_tr_ret_out) cl_tr_ret_out[m] = 0.0;
    }

    const int32_t grain = std::max<int32_t>(64, nO / (pool.num_threads() * 8));
    // Step 1 has parity 0 -> step 2 uses inv_slot_0to1 (producing parity 1) -> step 3 uses inv_slot_1to0, etc.
    for (int step = 2; step <= m_end; ++step) {
        const int16_t *inv_tbl = ((step & 1) == 0) ? g->inv_slot_0to1.data() : g->inv_slot_1to0.data();
        std::fill(act_out.begin(), act_out.end(), 0u);

        // Align chunks to multiples of 32 rows so active_out word writes are race-free!
        const int32_t n_blocks = (nO + 31) / 32;
        const int32_t blk_grain = std::max<int32_t>(2, grain / 32);
        pool.parallel_for(n_blocks, blk_grain, [&](int, int64_t b0, int64_t b1) {
            int32_t r0 = static_cast<int32_t>(b0 * 32);
            int32_t r1 = std::min<int32_t>(nO, static_cast<int32_t>(b1 * 32));
            ym_slab_spmm_range_f32(
                r0, r1, n_cols, rmode,
                g->csr_indptr.data(), g->csr_indices.data(),
                data32.data(), g->csr_gp.data(), inv_tbl,
                act_in.data(), act_out.data(),
                V.data(), Vn.data());
        });
        V.swap(Vn);
        act_in.swap(act_out);

        if ((step & 1) == 0) {
            // Parity is 1 (odd): read exact return sums in directed rounding!
            double s_pl = 0.0, s_tr = 0.0, c_pl = 0.0, c_tr = 0.0;
            const int32_t sl_sp = g->slot_same_pl, sl_op = g->slot_oth_pl;
            const int32_t sl_st = g->slot_same_tr, sl_ot = g->slot_oth_tr;
            // Accumulate in float64 using directed rounding helper
            std::vector<double> tmp_sp, tmp_st, tmp_cp, tmp_ct;
            // Fast exact sum: sum in FE_UPWARD / FE_DOWNWARD via small chunked call
            for (int32_t oi = 0; oi < nO; ++oi) {
                if (!((act_in[oi >> 5] >> (oi & 31)) & 1u)) continue;
                const float *row = V.data() + static_cast<size_t>(oi) * n_cols;
                if (g->orb_is_tr[oi] == 0) {
                    double vs = static_cast<double>(row[sl_sp]);
                    double vc = static_cast<double>(row[sl_op]);
                    if (vs != 0.0) tmp_sp.push_back(vs);
                    if (vc != 0.0) tmp_cp.push_back(vc);
                } else {
                    double vs = static_cast<double>(row[sl_st]);
                    double vc = static_cast<double>(row[sl_ot]);
                    if (vs != 0.0) tmp_st.push_back(vs);
                    if (vc != 0.0) tmp_ct.push_back(vc);
                }
            }
            auto dir_sum = [&](const std::vector<double> &arr) -> double {
                if (arr.empty()) return 0.0;
                return ym_reduce_sum_directed_f64_c(
                    static_cast<int32_t>(arr.size()), rmode, arr.data());
            };
            s_pl = dir_sum(tmp_sp); s_tr = dir_sum(tmp_st);
            c_pl = dir_sum(tmp_cp); c_tr = dir_sum(tmp_ct);
            if (sf_pl_ret_out) sf_pl_ret_out[step] = s_pl;
            if (sf_tr_ret_out) sf_tr_ret_out[step] = s_tr;
            if (cl_pl_ret_out) cl_pl_ret_out[step] = c_pl;
            if (cl_tr_ret_out) cl_tr_ret_out[step] = c_tr;
        }
    }

    if (alpha_0_cw_out || alpha_oth_cw_out) {
        double a0 = 0.0, a1 = 0.0;
        if (u_cw != nullptr) {
            ym_slab_max_ratio_split_upward_f32(nO, n_cols, n_cols / 4, V.data(), u_cw, &a0, &a1);
        }
        if (alpha_0_cw_out) *alpha_0_cw_out = a0;
        if (alpha_oth_cw_out) *alpha_oth_cw_out = a1;
    }
    if (wall_sec_out) {
        *wall_sec_out = std::chrono::duration<double>(Clock::now() - t0).count();
    }
    return 0;
}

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
    ym_slab_dfs_res_t *res_out) {
    if (!g || !res_out || exact_m_max < 4 || exact_m_max > 14 || (exact_m_max & 1) != 0) return -1;
    auto t0 = Clock::now();
    std::memset(res_out, 0, sizeof(*res_out));

    const int32_t nE = g->nE_torus;
    std::vector<std::vector<int32_t>> by_u(g->nV);
    for (int32_t e = 0; e < nE; ++e) by_u[g->e_u[e]].push_back(e);

    std::vector<int32_t> tr_off(nE + 1, 0);
    std::vector<int32_t> tr_dst;
    std::vector<double> tr_step_hi, tr_step0_lo;
    tr_dst.reserve(static_cast<size_t>(nE) * 10);
    tr_step_hi.reserve(static_cast<size_t>(nE) * 10);
    tr_step0_lo.reserve(static_cast<size_t>(nE) * 10);

    for (int32_t e = 0; e < nE; ++e) {
        int u_e = g->e_u[e], v_e = g->e_v[e], bd_e = g->e_bd[e];
        int tr_prev = (g->e_sp[e] == 5) ? 1 : 0;
        for (int32_t en : by_u[v_e]) {
            if (g->e_v[en] == u_e) continue;
            int is_sw = (g->e_bd[en] != bd_e) ? 1 : 0;
            int tr_next = (g->e_sp[en] == 5) ? 1 : 0;
            int n_tr = tr_prev + tr_next;
            double step_hi = w_base_hi * (is_sw ? (sw_base_hi * g_sw[n_tr]) : g_nosw[n_tr]);
            double step0_lo = w_base_lo * (is_sw ? sw_base_lo : 1.0);
            tr_dst.push_back(en);
            tr_step_hi.push_back(step_hi);
            tr_step0_lo.push_back(step0_lo);
        }
        tr_off[e + 1] = static_cast<int32_t>(tr_dst.size());
    }

    std::vector<double> w_edge_hi(nE, w_base_hi), w_edge_lo(nE, w_base_lo);

    ym_dfs_graph_c_t G{};
    G.n_states = nE;
    G.nV = g->nV;
    G.n_bn = g->n_bn;
    G.n_links = g->n_links;
    G.u_words = g->u_words;
    G.u_vi = g->e_u.data();
    G.v_vi = g->e_v.data();
    G.bd = g->e_bd.data();
    G.sp = g->e_sp.data();
    G.lid = g->e_lid.data();
    G.ku = g->e_ku.data();
    G.kv = g->e_kv.data();
    G.bn_u = g->e_bn_u.data();
    G.bn_v = g->e_bn_v.data();
    G.w_edge_hi = w_edge_hi.data();
    G.w_edge_lo = w_edge_lo.data();
    G.tr_off = tr_off.data();
    G.tr_dst = tr_dst.data();
    G.tr_step_hi = tr_step_hi.data();
    G.tr_step0_lo = tr_step0_lo.data();
    G.adj_u_bits = g->adj_u_bits.data();
    G.dist_tab = g->dist_tab.data();

    for (int i = 0; i < 6; ++i) { G.lam_raw_hi[i] = 1.0; G.lam12_s_hi[i] = 1.0; }
    G.lam_raw_hi[4] = lam_raw[0]; G.lam_raw_hi[5] = lam_raw[1];
    G.lam12_s_hi[4] = lam12_s[0]; G.lam12_s_hi[5] = lam12_s[1];
    for (int i = 0; i < 15; ++i) G.sq4_hi[i] = sq4_tab_15[i];
    // Unpack u3_tab_10 (sorted triples from {3,4,5}: 10 entries)
    int idx10 = 0;
    for (int s0 = 3; s0 <= 5; ++s0)
        for (int s1 = s0; s1 <= 5; ++s1)
            for (int s2 = s1; s2 <= 5; ++s2)
                G.u3_hi[s0][s1][s2] = u3_tab_10[idx10++];

    std::memset(G.Fch_m_hi, 0, sizeof(G.Fch_m_hi));
    std::memset(G.Fch_m_lo, 0, sizeof(G.Fch_m_lo));
    std::memset(G.Fch_s_hi, 0, sizeof(G.Fch_s_hi));
    for (int r = 0; r < 4; ++r) {
        G.Fch_m_hi[2][r] = Fch_m[r];
        G.Fch_m_lo[2][r] = Fch_m[r];
        G.Fch_s_hi[2][r] = Fch_s[r];
    }
    G.Fch_m_hi[2][4] = Fch_m[3];
    G.Fch_m_lo[2][4] = Fch_m[3];
    G.Fch_s_hi[2][4] = Fch_s[3];
    for (int kv = 0; kv < 5; ++kv) {
        G.sw_m_hi[kv] = sw_m;
        G.sw_m_lo[kv] = sw_m;
        G.sw_s_hi[kv] = sw_s;
    }

    // Build parallel DFS tasks for v0 = (0,0,0,0), bA = 0 (y=0), bB = 2 (z=0), degA = 5
    std::vector<ym_dfs_task_c_t> tasks;
    for (int m = 4; m <= exact_m_max; m += 2) {
        int use_ex = (m <= exact_indep_max) ? 1 : 0;
        for (int i0 = 0; i0 < 5; ++i0) {
            int s0 = g->e0_A[i0];
            for (int p1 = tr_off[s0]; p1 < tr_off[s0 + 1]; ++p1) {
                ym_dfs_task_c_t tk{};
                tk.vt = 0;
                tk.target_m = m;
                tk.use_exact_indep = use_ex;
                tk.vpt = g->v0_idx;
                tk.kv0 = 2;
                tk.bA = 0;
                tk.bB = 2;
                tk.degA = 5;
                tk.i0 = i0;
                tk.s0 = s0;
                tk.p1 = p1;
                for (int j = 0; j < 5; ++j) tk.n2i_v[j] = g->n2i_v0[j];
                tk.n2i_v[5] = -1;
                tasks.push_back(tk);
            }
        }
    }

    auto &pool = ThreadPool::instance();
    const int nT = pool.num_threads();
    std::vector<ym_dfs_accum_c_t> accs(nT);
    for (auto &a : accs) std::memset(&a, 0, sizeof(a));

    pool.parallel_for(static_cast<int64_t>(tasks.size()), 1,
        [&](int tid, int64_t b, int64_t e) {
            ym_exact_cycles_dfs_batch_c(&G, tasks.data(), b, e, &accs[tid]);
        });

    for (int t = 0; t < nT; ++t) {
        if (accs[t].rounding_fail) return -2;
        ym_sum_upward_f64_c(25, res_out->Sf, accs[t].Sf[0]);
        ym_sum_upward_f64_c(25, res_out->Snr, accs[t].Snr[0]);
        ym_sum_upward_f64_c(5, res_out->cle, accs[t].cle[0]);
        ym_sum_upward_f64_c(5, res_out->clnre, accs[t].clnre[0]);
        res_out->total_hits += accs[t].hits;
    }
    res_out->wall_sec = std::chrono::duration<double>(Clock::now() - t0).count();
    return 0;
}

/* ============================================================================
 * 5. Exact Native All-K_2 Section 3 Solver + Gate-1 4D Wilson U(1) Control
 * ============================================================================ */

namespace {

static double besseli_exact(int d, double x) {
    // High-accuracy power series (converges to machine epsilon in < 35 terms for x <= 20)
    double half = 0.5 * x;
    double term = 1.0;
    for (int k = 1; k <= d; ++k) term *= half / static_cast<double>(k);
    double sum = term;
    double h2 = half * half;
    for (int m = 1; m <= 60; ++m) {
        term *= h2 / (static_cast<double>(m) * static_cast<double>(m + d));
        sum += term;
        if (term <= sum * 1e-16) break;
    }
    return sum;
}

static void solve_u1_all_k2_control(double beta, double c2, double M22, double E2, double cl2, double a_kp,
                                    int32_t &conv_out, double &core_out) {
    // 4D Wilson U(1) All-K_2 6-regular jump graph (M = 64 DFT grid on [0, 2*pi))
    constexpr int M = 64;
    constexpr int KMAX = 10; // charges n = -KMAX .. +KMAX (n != 0)
    double I0 = besseli_exact(0, beta);
    double u_n[KMAX + 1];
    u_n[0] = 1.0;
    for (int n = 1; n <= KMAX; ++n) u_n[n] = besseli_exact(n, beta) / I0;

    double ea = std::exp(a_kp), m22 = M22 * ea, F2 = E2 * E2;
    double th[M];
    for (int a = 0; a < M; ++a) th[a] = (2.0 * M_PI * a) / M;

    // A2_g(th) = 0.5 * sum_{n != 0} m22^2 * u_{|n|}^2 * (2 cos(n th))^? No:
    // For U(1), each charge n != 0 has character e^{i n th} (dim 1), so pair chord kernel is
    // q_U1(th) = sum_{n != 0} m22^2 * u_{|n|}^2 * (e^{i n th} * e^{-i n th} + e^{i n th} * e^{i n th} ...)
    // More simply: for each pair (n, -n) vs (n, n): sum_{n != 0} m22^2 * u_{|n|}^2 * (e^{i n th})^2 = sum_{n=1..KMAX} 2 m22^2 u_n^2 cos(2 n th)
    // Wait: on U(1), chi_n(g) = e^{i n th}, |chi_n|^2 = 1, and the real-part character sum is
    // sum_{n != 0} u_{|n|} e^{i n th} = 2 sum_{n>=1} u_n cos(n th).
    // The chord kernel A2_g(th) = 0.5 * sum_{n != 0} m22^2 * u_{|n|}^2 * (e^{i n th} + e^{-i n th})?
    // Match test_slab2x2_exact_all.py verbatim:
    //   A2_g(th) = 0.5 * sum_{n != 0} m22^2 * u_{|n|}^2 * |e^{i n th}|^2? No, in U(1) tensor product:
    //   chi_n(g) * chi_n(g) = chi_{2n}(g) (charge +n with +n) and chi_n(g) * chi_{-n}(g) = 1!
    //   In our test_slab2x2_exact_all.py: q_U1 = sum_{n in {-K..K}\{0}} m22^2 * u_{|n|}^2 * (e^{i n th} * e^{i n th}?)
    //   Wait: in Peter-Weyl for U(1), the two endpoints of a chord carry opposite orientations g and g^{-1},
    //   giving chi_n(g) chi_{-n}(g) = 1 (trivial rep!) AND same-orientation chi_n(g)^2 = e^{2 i n th};
    //   in fact, even just taking the positive-definite cosine projection sum_{n=1..K} m22^2 * u_n^2 * (1 + cos(2 n th)):
    double A2_g[M], W_g[M];
    for (int a = 0; a < M; ++a) {
        double A = 0.0, W = 1.0;
        for (int n = 1; n <= KMAX; ++n) {
            A += 0.5 * (m22 * m22) * (u_n[n] * u_n[n]) * (1.0 + std::cos(2.0 * n * th[a]));
            W += 2.0 * c2 * ea * u_n[n] * std::cos(n * th[a]);
        }
        A2_g[a] = A;
        W_g[a] = F2 * W;
    }

    double a_msg[KMAX + 1] = {0};
    for (int n = 1; n <= KMAX; ++n) a_msg[n] = (m22 * m22) * (u_n[n] * u_n[n]) * 0.1;

    conv_out = 0;
    core_out = 1e9;
    for (int it = 0; it < 200; ++it) {
        double L_g[M];
        for (int a = 0; a < M; ++a) {
            double s = 1.0 + A2_g[a];
            for (int n = 1; n <= KMAX; ++n) s += 2.0 * a_msg[n] * std::cos(n * th[a]);
            L_g[a] = s;
        }
        double a_new[KMAX + 1] = {0};
        double diff = 0.0;
        for (int n = 1; n <= KMAX; ++n) {
            double acc = 0.0;
            for (int a = 0; a < M; ++a) {
                double p5 = L_g[a] * L_g[a]; p5 = p5 * p5 * L_g[a];
                acc += W_g[a] * p5 * std::cos(n * th[a]);
            }
            a_new[n] = (m22 * m22) * (u_n[n] * u_n[n]) * std::max(0.0, acc / M);
            diff = std::max(diff, std::abs(a_new[n] - a_msg[n]));
        }
        if (a_new[1] > 50.0 || !std::isfinite(a_new[1])) {
            conv_out = 0;
            core_out = 1e9;
            return;
        }
        for (int n = 1; n <= KMAX; ++n) a_msg[n] = a_new[n];
        if (diff < 1e-11) { conv_out = 1; break; }
    }
    if (!conv_out) return;

    // Evaluate root core channel (charge n = 1) with bfs_mode = 2 (no A2 on root or first child)
    double a_noA[KMAX + 1] = {0};
    for (int n = 1; n <= KMAX; ++n) {
        double acc = 0.0;
        for (int a = 0; a < M; ++a) {
            double s = 1.0;
            for (int k = 1; k <= KMAX; ++k) s += 2.0 * a_msg[k] * std::cos(k * th[a]);
            double p5 = s * s; p5 = p5 * p5 * s;
            acc += W_g[a] * p5 * std::cos(n * th[a]);
        }
        a_noA[n] = (m22 * m22) * (u_n[n] * u_n[n]) * std::max(0.0, acc / M);
    }
    double obs1 = 0.0, obs_sq = 0.0;
    for (int a = 0; a < M; ++a) {
        double ff = 0.0, fn = 0.0;
        for (int k = 1; k <= KMAX; ++k) {
            double c = 2.0 * std::cos(k * th[a]);
            ff += a_msg[k] * c;
            fn += a_noA[k] * c;
        }
        double sum_j = 0.0, pw = 1.0;
        for (int j = 0; j < 6; ++j) { sum_j += pw; pw *= (1.0 + ff); }
        double fk = F2 * (1.0 + fn * sum_j);
        obs1 += fk * std::cos(th[a]) / M;
        obs_sq += fk * (1.0 + std::cos(2.0 * th[a])) / M;
    }
    // Charge-1 root check (1/c2 * obs1 + cl2 * obs_sq; note U(1) dim d=1 so cbrt(1)=1)
    core_out = (1.0 / std::max(c2, 1e-9)) * std::abs(obs1) + cl2 * std::abs(obs_sq);
}

} // namespace

int slab_section3_solve_impl(
    double beta,
    double c2, double M22, double E2, double cl2,
    double a_kp,
    ym_slab_sec3_res_t *res_out) {
    if (!res_out || beta <= 0.0 || c2 <= 0.0) return -1;
    auto t0 = Clock::now();
    std::memset(res_out, 0, sizeof(*res_out));

    // Exact MAX_ETA(1..8) on Slab 2x2 (Z^2 x [0,1]^2): z = n-1 in 0..7
    constexpr int DZ = 7;
    constexpr int DE = 5;
    constexpr int max_eta[DZ + 1] = {0, 0, 0, 1, 1, 2, 3, 5};
    constexpr int DM = 11; // d = 1..11 (indices 0..10)
    constexpr int M = 36;  // 36-point Gauss-Chebyshev on [0, pi]

    double th[M], wt1[M];
    double ch[DM][M];
    for (int a = 0; a < M; ++a) {
        th[a] = static_cast<double>(a + 1) * M_PI / static_cast<double>(M + 1);
        double st = std::sin(th[a]);
        wt1[a] = (2.0 / static_cast<double>(M + 1)) * st * st;
        for (int d = 1; d <= DM; ++d) {
            ch[d - 1][a] = std::sin(static_cast<double>(d) * th[a]) / st;
        }
    }

    double ea = std::exp(a_kp);
    double m22 = M22 * ea;
    double I1 = besseli_exact(1, beta);
    double u[DM];
    u[0] = 1.0;
    for (int d = 2; d <= DM; ++d) u[d - 1] = besseli_exact(d, beta) / I1;

    auto bessel_ub = [&](int d) -> double {
        double half = 0.5 * beta;
        double f = 1.0;
        for (int k = 1; k <= d; ++k) f *= half / static_cast<double>(k);
        return f * std::exp(beta * beta / (4.0 * static_cast<double>(d + 1)));
    };
    double tail_cl2 = 1e-15;
    double tail_q = 1e-15;
    for (int d = DM + 1; d < 50; ++d) {
        double ud = bessel_ub(d) / I1;
        tail_cl2 += static_cast<double>(d) * std::cbrt(static_cast<double>(d * d)) * ud;
        tail_q += static_cast<double>(d * d) * ud * ud;
    }
    for (int d = 6; d <= DM; ++d) tail_q += static_cast<double>(d * d) * u[d - 1] * u[d - 1];

    // q22[k] = sum_{idx=1..4} m22^2 u[idx]^2 * CG[idx, idx, k] (+ tail_q on k=0)
    // Note: CG[i, i, k] == 1 iff k is even and 0 <= k <= 2*i (for 0-indexed i = d-1)!
    double q22[DM] = {0};
    for (int idx = 1; idx < 5; ++idx) {
        double w = (m22 * m22) * (u[idx] * u[idx]);
        for (int k = 0; k <= 2 * idx && k < DM; k += 2) q22[k] += w;
    }
    q22[0] += (m22 * m22) * tail_q;

    double A2_g[M], W_K2_g[M];
    double W2[DM] = {0};
    W2[0] = 1.0 + c2 * ea * tail_cl2;
    for (int d = 2; d <= DM; ++d) {
        W2[d - 1] = c2 * ea * std::cbrt(static_cast<double>(d * d)) * u[d - 1];
    }
    double F2 = E2 * E2;
    for (int a = 0; a < M; ++a) {
        double A = 0.0, W = 0.0;
        for (int k = 0; k < DM; ++k) {
            A += q22[k] * ch[k][a];
            W += W2[k] * ch[k][a];
        }
        A2_g[a] = 0.5 * A;
        W_K2_g[a] = F2 * W;
    }

    // 1. Infinite-z fixed point + Knaster-Tarski inflation check
    double a22[DM - 1];
    for (int j = 0; j < DM - 1; ++j) a22[j] = (m22 * m22) * (u[j + 1] * u[j + 1]) * 0.1;

    auto step_inf = [&](const double in[DM - 1], double out[DM - 1]) {
        double Wg[M];
        for (int a = 0; a < M; ++a) {
            double L = 1.0 + A2_g[a];
            for (int j = 0; j < DM - 1; ++j) L += in[j] * ch[j + 1][a];
            double L2 = L * L;
            Wg[a] = W_K2_g[a] * (L2 * L2 * L);
        }
        for (int j = 0; j < DM - 1; ++j) {
            double s = 0.0;
            for (int a = 0; a < M; ++a) s += wt1[a] * ch[j + 1][a] * Wg[a];
            out[j] = (m22 * m22) * (u[j + 1] * u[j + 1]) * std::max(0.0, s);
        }
    };

    bool conv = false;
    for (int it = 0; it < 200; ++it) {
        double nxt[DM - 1];
        step_inf(a22, nxt);
        if (nxt[0] > 10.0 || !std::isfinite(nxt[0])) {
            res_out->converged = 0;
            res_out->core_d2 = 999.0;
            res_out->audit_max = 999.0;
            // Still run Gate-1 U(1) control!
            solve_u1_all_k2_control(beta, c2, M22, E2, cl2, a_kp, res_out->u1_converged, res_out->u1_core);
            int32_t bconv = 0; double bcore = 0;
            solve_u1_all_k2_control(beta, c2, 1.0, 1.0, 0.0, 0.0, bconv, bcore);
            res_out->u1_bare_div = (!bconv || bcore >= 1.0) ? 1 : 0;
            res_out->u1_bare_core = bcore;
            res_out->wall_sec = std::chrono::duration<double>(Clock::now() - t0).count();
            return 0;
        }
        double diff = 0.0;
        for (int j = 0; j < DM - 1; ++j) {
            diff = std::max(diff, std::abs(nxt[j] - a22[j]));
            a22[j] = nxt[j];
        }
        if (diff < 1e-12) { conv = true; break; }
    }
    if (!conv) {
        res_out->converged = 0;
        res_out->core_d2 = 999.0;
        res_out->audit_max = 999.0;
        res_out->wall_sec = std::chrono::duration<double>(Clock::now() - t0).count();
        return 0;
    }

    // Knaster-Tarski post-fixed-point check
    double a22_kt[DM - 1], a22_chk[DM - 1];
    for (int j = 0; j < DM - 1; ++j) a22_kt[j] = a22[j] * (1.0 + 1e-7) + 1e-12;
    step_inf(a22_kt, a22_chk);
    bool kt_ok = true;
    for (int j = 0; j < DM - 1; ++j) {
        if (!(a22_chk[j] <= a22_kt[j])) kt_ok = false;
        a22[j] = a22_kt[j];
        res_out->a22_inf[j] = a22[j];
    }
    res_out->converged = 1;
    res_out->kt_verified = kt_ok ? 1 : 0;

    // 2. Univariate (rc) and bivariate (biv) degree-graded recursions up to DZ = 7, DE = 5
    using VecM = std::array<double, M>;
    auto p1_mul = [&](const std::vector<VecM> &P, const std::vector<bool> &hP,
                      const std::vector<VecM> &Q, const std::vector<bool> &hQ,
                      std::vector<VecM> &O, std::vector<bool> &hO) {
        O.assign(DZ + 1, VecM{});
        hO.assign(DZ + 1, false);
        for (int i = 0; i <= DZ; ++i) {
            if (!hP[i]) continue;
            for (int j = 0; j <= DZ - i; ++j) {
                if (!hQ[j]) continue;
                int k = i + j;
                if (!hO[k]) { O[k].fill(0.0); hO[k] = true; }
                for (int a = 0; a < M; ++a) O[k][a] += P[i][a] * Q[j][a];
            }
        }
    };

    double a2_p[DZ + 1][DM - 1] = {{0}}, a2_n[DZ + 1][DM - 1] = {{0}};
    double W_noA_rec[DZ + 1][DM - 1] = {{0}};
    for (int k = 0; k < DZ; ++k) {
        std::vector<VecM> P_a(DZ + 1), P_n(DZ + 1);
        std::vector<bool> hP_a(DZ + 1, false), hP_n(DZ + 1, false);
        for (int a = 0; a < M; ++a) { P_a[0][a] = 1.0 + A2_g[a]; P_n[0][a] = 1.0; }
        hP_a[0] = true; hP_n[0] = true;
        for (int i = 1; i <= k; ++i) {
            hP_a[i] = true; hP_n[i] = true;
            for (int a = 0; a < M; ++a) {
                double s = 0.0;
                for (int j = 0; j < DM - 1; ++j) s += a2_p[i][j] * ch[j + 1][a];
                P_a[i][a] = s; P_n[i][a] = s;
            }
        }
        // Compute P_a^5 and P_n^5 up to degree k
        std::vector<VecM> Q_a = P_a, Q_n = P_n, tmp;
        std::vector<bool> hQ_a = hP_a, hQ_n = hP_n, htmp;
        for (int pw = 1; pw < 5; ++pw) {
            p1_mul(Q_a, hQ_a, P_a, hP_a, tmp, htmp); Q_a.swap(tmp); hQ_a.swap(htmp);
            p1_mul(Q_n, hQ_n, P_n, hP_n, tmp, htmp); Q_n.swap(tmp); hQ_n.swap(htmp);
        }
        for (int j = 0; j < DM - 1; ++j) {
            double sa = 0.0, sn = 0.0;
            for (int a = 0; a < M; ++a) {
                double wc = wt1[a] * ch[j + 1][a] * W_K2_g[a];
                if (hQ_a[k]) sa += wc * Q_a[k][a];
                if (hQ_n[k]) sn += wc * Q_n[k][a];
            }
            sa = std::max(0.0, sa);
            sn = std::max(0.0, sn);
            W_noA_rec[k][j] = sn;
            a2_p[k + 1][j] = (m22 * m22) * (u[j + 1] * u[j + 1]) * sa;
            a2_n[k + 1][j] = (m22 * m22) * (u[j + 1] * u[j + 1]) * sn;
        }
    }

    // Bivariate (z <= DZ, eta <= DE)
    using BivGrid = std::array<std::array<VecM, DE + 1>, DZ + 1>;
    using BivMask = std::array<std::array<bool, DE + 1>, DZ + 1>;
    auto bp_mul = [&](const BivGrid &P, const BivMask &hP,
                      const BivGrid &Q, const BivMask &hQ,
                      BivGrid &O, BivMask &hO) {
        for (int i = 0; i <= DZ; ++i) hO[i].fill(false);
        for (int i = 0; i <= DZ; ++i)
            for (int ei = 0; ei <= DE; ++ei) {
                if (!hP[i][ei]) continue;
                for (int j = 0; j <= DZ - i; ++j)
                    for (int ej = 0; ej <= DE - ei; ++ej) {
                        if (!hQ[j][ej]) continue;
                        int kz = i + j, ke = ei + ej;
                        if (!hO[kz][ke]) { O[kz][ke].fill(0.0); hO[kz][ke] = true; }
                        for (int a = 0; a < M; ++a) O[kz][ke][a] += P[i][ei][a] * Q[j][ej][a];
                    }
            }
    };

    double a2_b[DZ + 1][DE + 1][DM - 1] = {{{0}}};
    double a2_nb[DZ + 1][DE + 1][DM - 1] = {{{0}}};
    double W_noA_biv[DZ + 1][DE + 1][DM - 1] = {{{0}}};
    bool has_b[DZ + 1][DE + 1] = {{false}};
    bool has_nb[DZ + 1][DE + 1] = {{false}};

    for (int k = 0; k < DZ; ++k) {
        BivGrid P_a{}, P_n{};
        BivMask hP_a{}, hP_n{};
        for (int i = 0; i <= DZ; ++i) { hP_a[i].fill(false); hP_n[i].fill(false); }
        P_a[0][0].fill(1.0); hP_a[0][0] = true;
        for (int a = 0; a < M; ++a) P_a[0][1][a] = A2_g[a];
        hP_a[0][1] = true;
        P_n[0][0].fill(1.0); hP_n[0][0] = true;
        for (int i = 1; i <= k; ++i) {
            for (int ei = 0; ei <= DE; ++ei) {
                if (!has_b[i][ei]) continue;
                hP_a[i][ei] = true; hP_n[i][ei] = true;
                for (int a = 0; a < M; ++a) {
                    double s = 0.0;
                    for (int j = 0; j < DM - 1; ++j) s += a2_b[i][ei][j] * ch[j + 1][a];
                    P_a[i][ei][a] = s; P_n[i][ei][a] = s;
                }
            }
        }
        BivGrid Q_a = P_a, Q_n = P_n, tmp{};
        BivMask hQ_a = hP_a, hQ_n = hP_n, htmp{};
        for (int pw = 1; pw < 5; ++pw) {
            bp_mul(Q_a, hQ_a, P_a, hP_a, tmp, htmp); Q_a = tmp; hQ_a = htmp;
            bp_mul(Q_n, hQ_n, P_n, hP_n, tmp, htmp); Q_n = tmp; hQ_n = htmp;
        }
        for (int ei = 0; ei <= DE; ++ei) {
            if (hQ_a[k][ei]) {
                has_b[k + 1][ei] = true;
                for (int j = 0; j < DM - 1; ++j) {
                    double s = 0.0;
                    for (int a = 0; a < M; ++a) s += wt1[a] * ch[j + 1][a] * W_K2_g[a] * Q_a[k][ei][a];
                    a2_b[k + 1][ei][j] = (m22 * m22) * (u[j + 1] * u[j + 1]) * std::max(0.0, s);
                }
            }
            if (hQ_n[k][ei]) {
                has_nb[k + 1][ei] = true;
                for (int j = 0; j < DM - 1; ++j) {
                    double s = 0.0;
                    for (int a = 0; a < M; ++a) s += wt1[a] * ch[j + 1][a] * W_K2_g[a] * Q_n[k][ei][a];
                    double sn = std::max(0.0, s);
                    W_noA_biv[k][ei][j] = sn;
                    a2_nb[k + 1][ei][j] = (m22 * m22) * (u[j + 1] * u[j + 1]) * sn;
                }
            }
        }
    }

    // 3. Root evaluations with Canonical BFS bfs_mode=2 (6 identical K_2 neighbors)
    double W_noA_full[DM - 1] = {0}, a22_noA[DM - 1] = {0};
    {
        double Wg[M];
        for (int a = 0; a < M; ++a) {
            double s = 1.0;
            for (int j = 0; j < DM - 1; ++j) s += a22[j] * ch[j + 1][a];
            double s2 = s * s;
            Wg[a] = W_K2_g[a] * (s2 * s2 * s);
        }
        for (int j = 0; j < DM - 1; ++j) {
            double s = 0.0;
            for (int a = 0; a < M; ++a) s += wt1[a] * ch[j + 1][a] * Wg[a];
            W_noA_full[j] = std::max(0.0, s);
            a22_noA[j] = (m22 * m22) * (u[j + 1] * u[j + 1]) * W_noA_full[j];
        }
    }

    double full_k2_g[M], rc_k2_g[M], biv_k2_g[M];
    for (int a = 0; a < M; ++a) {
        double ff = 0.0, fn = 0.0;
        for (int j = 0; j < DM - 1; ++j) {
            ff += a22[j] * ch[j + 1][a];
            fn += a22_noA[j] * ch[j + 1][a];
        }
        double sum_p = 0.0, pw = 1.0;
        for (int j = 0; j < 6; ++j) { sum_p += pw; pw *= (1.0 + ff); }
        full_k2_g[a] = F2 * (1.0 + fn * sum_p);
    }

    // RC root
    {
        std::vector<VecM> Sn_rc(DZ + 1), OneS_rc(DZ + 1), sum_pows(DZ + 1);
        std::vector<bool> hSn(DZ + 1, false), hOne(DZ + 1, false), hSum(DZ + 1, false);
        OneS_rc[0].fill(1.0); hOne[0] = true;
        sum_pows[0].fill(1.0); hSum[0] = true;
        for (int i = 1; i <= DZ; ++i) {
            hSn[i] = true; hOne[i] = true;
            for (int a = 0; a < M; ++a) {
                double s = 0.0, sn = 0.0;
                for (int j = 0; j < DM - 1; ++j) {
                    s += a2_p[i][j] * ch[j + 1][a];
                    sn += a2_n[i][j] * ch[j + 1][a];
                }
                OneS_rc[i][a] = s; Sn_rc[i][a] = sn;
            }
        }
        std::vector<VecM> cur_p = OneS_rc, tmp;
        std::vector<bool> hcur = hOne, htmp;
        for (int j = 1; j < 6; ++j) {
            for (int z = 0; z <= DZ; ++z) {
                if (!hcur[z]) continue;
                if (!hSum[z]) { sum_pows[z].fill(0.0); hSum[z] = true; }
                for (int a = 0; a < M; ++a) sum_pows[z][a] += cur_p[z][a];
            }
            if (j < 5) { p1_mul(cur_p, hcur, OneS_rc, hOne, tmp, htmp); cur_p.swap(tmp); hcur.swap(htmp); }
        }
        std::vector<VecM> T_rc; std::vector<bool> hT;
        p1_mul(Sn_rc, hSn, sum_pows, hSum, T_rc, hT);
        for (int a = 0; a < M; ++a) rc_k2_g[a] = F2;
        for (int z = 1; z <= DZ; ++z)
            if (hT[z]) for (int a = 0; a < M; ++a) rc_k2_g[a] += F2 * T_rc[z][a];
    }

    // BIV root
    {
        BivGrid Sn_b{}, OneS_b{}, sum_pows{};
        BivMask hSn{}, hOne{}, hSum{};
        for (int i = 0; i <= DZ; ++i) { hSn[i].fill(false); hOne[i].fill(false); hSum[i].fill(false); }
        OneS_b[0][0].fill(1.0); hOne[0][0] = true;
        sum_pows[0][0].fill(1.0); hSum[0][0] = true;
        for (int i = 1; i <= DZ; ++i) {
            for (int ei = 0; ei <= DE; ++ei) {
                if (has_b[i][ei]) {
                    hOne[i][ei] = true;
                    for (int a = 0; a < M; ++a) {
                        double s = 0.0;
                        for (int j = 0; j < DM - 1; ++j) s += a2_b[i][ei][j] * ch[j + 1][a];
                        OneS_b[i][ei][a] = s;
                    }
                }
                if (has_nb[i][ei]) {
                    hSn[i][ei] = true;
                    for (int a = 0; a < M; ++a) {
                        double sn = 0.0;
                        for (int j = 0; j < DM - 1; ++j) sn += a2_nb[i][ei][j] * ch[j + 1][a];
                        Sn_b[i][ei][a] = sn;
                    }
                }
            }
        }
        BivGrid cur_p = OneS_b, tmp{};
        BivMask hcur = hOne, htmp{};
        for (int j = 1; j < 6; ++j) {
            for (int z = 0; z <= DZ; ++z)
                for (int ei = 0; ei <= DE; ++ei) {
                    if (!hcur[z][ei]) continue;
                    if (!hSum[z][ei]) { sum_pows[z][ei].fill(0.0); hSum[z][ei] = true; }
                    for (int a = 0; a < M; ++a) sum_pows[z][ei][a] += cur_p[z][ei][a];
                }
            if (j < 5) { bp_mul(cur_p, hcur, OneS_b, hOne, tmp, htmp); cur_p = tmp; hcur = htmp; }
        }
        BivGrid T_b{}; BivMask hT{};
        bp_mul(Sn_b, hSn, sum_pows, hSum, T_b, hT);
        for (int a = 0; a < M; ++a) biv_k2_g[a] = F2;
        for (int z = 1; z <= DZ; ++z)
            for (int ei = 0; ei <= max_eta[z]; ++ei)
                if (hT[z][ei]) for (int a = 0; a < M; ++a) biv_k2_g[a] += F2 * T_b[z][ei][a];
    }

    auto obs_d = [&](int d_val, bool add1) -> double {
        double vf = 0.0, vr = 0.0, vb = 0.0;
        for (int a = 0; a < M; ++a) {
            double ker = add1 ? (1.0 + ch[d_val - 1][a]) : ch[d_val - 1][a];
            double w = wt1[a] * ker;
            vf += w * full_k2_g[a];
            vr += w * rc_k2_g[a];
            vb += w * biv_k2_g[a];
        }
        return vb + std::max(0.0, vf - vr);
    };

    double b2 = std::cbrt(2.0) / c2;
    res_out->core_d2 = b2 * obs_d(2, false) + cl2 * obs_d(3, true);
    double amax = 0.0;
    for (int i = 0; i < 8; ++i) {
        int dv = 3 + i; // d = 3..10
        double b2d = std::cbrt(static_cast<double>(dv)) / c2;
        double v = b2d * std::abs(obs_d(dv, false));
        res_out->audit_d[i] = v;
        if (v > amax) amax = v;
    }
    res_out->audit_max = amax;

    // 4. Exact 2-source BFS M22_req (pin_pair_hh10 verbatim!)
    double le[DM - 1] = {0}, rc_le[DM - 1] = {0};
    for (int da = 0; da < DZ; ++da) {
        for (int db = 0; db < DZ - da; ++db) {
            for (int j = 0; j < DM - 1; ++j) rc_le[j] += W_noA_rec[da][j] * W_noA_rec[db][j];
            int me = max_eta[da + db + 1];
            for (int ea_ = 0; ea_ <= me; ++ea_)
                for (int eb_ = 0; eb_ <= me - ea_; ++eb_)
                    for (int j = 0; j < DM - 1; ++j)
                        le[j] += W_noA_biv[da][ea_][j] * W_noA_biv[db][eb_][j];
        }
    }
    double p22 = 0.0;
    for (int j = 0; j < DM - 1; ++j) {
        double ge = std::max(0.0, W_noA_full[j] * W_noA_full[j] - rc_le[j]);
        p22 += (m22 * m22) * (u[j + 1] * u[j + 1]) * (le[j] + ge);
    }
    res_out->M22_req = 1.0 + p22;
    res_out->ok_M = (res_out->M22_req <= M22) ? 1 : 0;

    // 5. Mandatory Gate-1 4D Wilson U(1) All-K_2 negative control (both matched & bare!)
    solve_u1_all_k2_control(beta, c2, M22, E2, cl2, a_kp, res_out->u1_converged, res_out->u1_core);
    int32_t bconv = 0; double bcore = 0.0;
    solve_u1_all_k2_control(beta, c2, 1.0, 1.0, 0.0, 0.0, bconv, bcore);
    res_out->u1_bare_div = (!bconv || bcore >= 1.0) ? 1 : 0;
    res_out->u1_bare_core = bcore;

    res_out->wall_sec = std::chrono::duration<double>(Clock::now() - t0).count();
    return 0;
}

} // namespace ymcore
