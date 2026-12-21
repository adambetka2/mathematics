#include "ymcore/ym_reptheory.hpp"
#include "ymcore/ym_pool.hpp"
#include "ymcore/ym_rigor.hpp"

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstring>
#include <map>
#include <numeric>
#include <vector>

#include <gmp.h>
#include <mpfr.h>

namespace ymcore {

/* ============================================================================
 * Exact GMP Rational Racah-Wigner 6j^2 Evaluator (zero cancellation for any dmax!)
 * ============================================================================ */
static inline bool tri_ok(int a, int b, int c) {
    return (((a + b + c) & 1) == 0) && (a + b >= c) && (a + c >= b) && (b + c >= a);
}

struct MpzBox { mpz_t z; };

static void eval_w6j2_gmp(int a, int b, int c, int d, int e, int f,
                          const std::vector<MpzBox> &fact_z,
                          double &w_lo, double &w_hi, bool need_iv) {
    if (!tri_ok(a, b, c) || !tri_ok(a, e, f) || !tri_ok(d, b, f) || !tri_ok(d, e, c)) {
        w_lo = w_hi = 0.0;
        return;
    }
    int t1 = (a + b + c) / 2, t2 = (a + e + f) / 2, t3 = (d + b + f) / 2, t4 = (d + e + c) / 2;
    int u1 = (a + b + d + e) / 2, u2 = (b + c + e + f) / 2, u3 = (c + a + f + d) / 2;
    int t_lo = std::max({t1, t2, t3, t4});
    int t_hi = std::min({u1, u2, u3});

    // Exact rational sum s = sum_t (-1)^t (t+1)! / prod(fact)
    mpq_t sum_q, term_q, pref_q, res_q;
    mpz_t den, num;
    mpq_init(sum_q); mpq_init(term_q); mpq_init(pref_q); mpq_init(res_q);
    mpz_init(den); mpz_init(num);
    mpq_set_ui(sum_q, 0, 1);

    for (int t = t_lo; t <= t_hi; ++t) {
        mpz_mul(den, fact_z[t - t1].z, fact_z[t - t2].z);
        mpz_mul(den, den, fact_z[t - t3].z);
        mpz_mul(den, den, fact_z[t - t4].z);
        mpz_mul(den, den, fact_z[u1 - t].z);
        mpz_mul(den, den, fact_z[u2 - t].z);
        mpz_mul(den, den, fact_z[u3 - t].z);
        mpz_set(mpq_numref(term_q), fact_z[t + 1].z);
        mpz_set(mpq_denref(term_q), den);
        mpq_canonicalize(term_q);
        if (t & 1) mpq_sub(sum_q, sum_q, term_q);
        else       mpq_add(sum_q, sum_q, term_q);
    }

    if (mpq_sgn(sum_q) == 0) {
        w_lo = w_hi = 0.0;
    } else {
        auto mul_dsq = [&](int x, int y, int z) {
            int s = (x + y + z) / 2;
            mpz_mul(num, fact_z[s - z].z, fact_z[s - y].z);
            mpz_mul(num, num, fact_z[s - x].z);
            mpz_set(mpq_numref(term_q), num);
            mpz_set(mpq_denref(term_q), fact_z[s + 1].z);
            mpq_canonicalize(term_q);
            mpq_mul(pref_q, pref_q, term_q);
        };
        mpq_set_ui(pref_q, 1, 1);
        mul_dsq(a, b, c);
        mul_dsq(a, e, f);
        mul_dsq(d, b, f);
        mul_dsq(d, e, c);

        mpq_mul(res_q, sum_q, sum_q);
        mpq_mul(res_q, res_q, pref_q);

        if (need_iv) {
            mpfr_t f;
            mpfr_init2(f, 53);
            mpfr_set_q(f, res_q, MPFR_RNDD);
            w_lo = mpfr_get_d(f, MPFR_RNDD);
            mpfr_set_q(f, res_q, MPFR_RNDU);
            w_hi = mpfr_get_d(f, MPFR_RNDU);
            mpfr_clear(f);
        } else {
            w_lo = w_hi = mpq_get_d(res_q);
        }
    }

    mpq_clear(sum_q); mpq_clear(term_q); mpq_clear(pref_q); mpq_clear(res_q);
    mpz_clear(den); mpz_clear(num);
}

static double eval_w6j2_f64(int a, int b, int c, int d, int e, int f, const double *fact) {
    if (!tri_ok(a, b, c) || !tri_ok(a, e, f) || !tri_ok(d, b, f) || !tri_ok(d, e, c)) return 0.0;
    auto dsq = [&](int x, int y, int z) {
        int s = (x + y + z) / 2;
        return (fact[s - z] * fact[s - y] * fact[s - x]) / fact[s + 1];
    };
    double pref = dsq(a, b, c) * dsq(a, e, f) * dsq(d, b, f) * dsq(d, e, c);
    int t1 = (a + b + c) / 2, t2 = (a + e + f) / 2, t3 = (d + b + f) / 2, t4 = (d + e + c) / 2;
    int u1 = (a + b + d + e) / 2, u2 = (b + c + e + f) / 2, u3 = (c + a + f + d) / 2;
    int t_lo = std::max({t1, t2, t3, t4});
    int t_hi = std::min({u1, u2, u3});
    double s = 0.0;
    for (int t = t_lo; t <= t_hi; ++t) {
        double den = fact[t - t1] * fact[t - t2] * fact[t - t3] * fact[t - t4] *
                     fact[u1 - t] * fact[u2 - t] * fact[u3 - t];
        double term = fact[t + 1] / den;
        s += (t & 1) ? -term : term;
    }
    return pref * s * s;
}

void Wigner6jTable::build(int dmax, bool exact_gmp, bool abelianize) {
    dm = dmax;
    cg.assign(static_cast<size_t>(dm) * dm * dm, 0.0);
    for (int i = 0; i < dm; ++i)
        for (int j = 0; j < dm; ++j)
            for (int k = std::abs(i - j); k <= std::min(i + j, dm - 1); k += 2)
                cg[(i * dm + j) * dm + k] = 1.0;

    int max_f = std::max(120, 4 * dm + 10);
    std::vector<MpzBox> fact_z;
    std::vector<double> fact_d(max_f, 1.0);
    for (int i = 1; i < max_f; ++i) fact_d[i] = fact_d[i - 1] * i;
    if (exact_gmp && !abelianize) {
        fact_z.resize(max_f);
        mpz_init_set_ui(fact_z[0].z, 1);
        for (int i = 1; i < max_f; ++i) {
            mpz_init(fact_z[i].z);
            mpz_mul_ui(fact_z[i].z, fact_z[i - 1].z, static_cast<unsigned long>(i));
        }
    }

    g012.clear(); g34.clear(); j5.clear(); w5.clear();
    n_nz = 0;

    for (int j0 = 0; j0 < dm; ++j0) {
        for (int j1 = 0; j1 < dm; ++j1) {
            for (int j2 = std::abs(j0 - j1); j2 <= std::min(j0 + j1, dm - 1); j2 += 2) {
                int beg34 = static_cast<int>(g34.size());
                for (int j3 = 0; j3 < dm; ++j3) {
                    for (int j4 = std::abs(j0 - j3); j4 <= std::min(j0 + j3, dm - 1); j4 += 2) {
                        int beg5 = static_cast<int>(w5.size());
                        int j5_lo = std::max(std::abs(j1 - j3), std::abs(j2 - j4));
                        int j5_hi = std::min({j1 + j3, j2 + j4, dm - 1});
                        for (int k5 = j5_lo; k5 <= j5_hi; k5 += 2) {
                            if ((j1 + j3 + k5) & 1) continue;
                            double wv = 1.0;
                            if (!abelianize) {
                                if (exact_gmp) {
                                    double wl, wh;
                                    eval_w6j2_gmp(j0, j1, j2, k5, j4, j3, fact_z, wl, wh, false);
                                    wv = wl;
                                } else {
                                    wv = eval_w6j2_f64(j0, j1, j2, k5, j4, j3, fact_d.data());
                                }
                            }
                            if (wv > 0.0) {
                                j5.push_back(static_cast<uint8_t>(k5));
                                w5.push_back(wv);
                                ++n_nz;
                            }
                        }
                        if (static_cast<int>(w5.size()) > beg5) {
                            g34.push_back({j3, j4, beg5, static_cast<int>(w5.size())});
                        }
                    }
                }
                if (static_cast<int>(g34.size()) > beg34) {
                    g012.push_back({j0, j1, j2, beg34, static_cast<int>(g34.size())});
                }
            }
        }
    }

    for (auto &z : fact_z) mpz_clear(z.z);
}

int64_t wigner6j_count_impl(int dmax) {
    Wigner6jTable tab;
    tab.build(dmax, true, false);
    return tab.n_nz;
}

int wigner6j_build_impl(int dmax, int exact_gmp, int32_t *idx_out_6, double *w_lo_out, double *w_hi_out) {
    if (dmax < 2 || dmax > 32) return -1;
    int max_f = std::max(120, 4 * dmax + 10);
    std::vector<MpzBox> fact_z;
    std::vector<double> fact_d(max_f, 1.0);
    for (int i = 1; i < max_f; ++i) fact_d[i] = fact_d[i - 1] * i;
    if (exact_gmp) {
        fact_z.resize(max_f);
        mpz_init_set_ui(fact_z[0].z, 1);
        for (int i = 1; i < max_f; ++i) {
            mpz_init(fact_z[i].z);
            mpz_mul_ui(fact_z[i].z, fact_z[i - 1].z, static_cast<unsigned long>(i));
        }
    }
    int64_t pos = 0;
    for (int j0 = 0; j0 < dmax; ++j0)
        for (int j1 = 0; j1 < dmax; ++j1)
            for (int j2 = std::abs(j0 - j1); j2 <= std::min(j0 + j1, dmax - 1); j2 += 2)
                for (int j3 = 0; j3 < dmax; ++j3)
                    for (int j4 = std::abs(j0 - j3); j4 <= std::min(j0 + j3, dmax - 1); j4 += 2) {
                        int j5_lo = std::max(std::abs(j1 - j3), std::abs(j2 - j4));
                        int j5_hi = std::min({j1 + j3, j2 + j4, dmax - 1});
                        for (int k5 = j5_lo; k5 <= j5_hi; k5 += 2) {
                            if ((j1 + j3 + k5) & 1) continue;
                            double wl = 0.0, wh = 0.0;
                            if (exact_gmp) {
                                eval_w6j2_gmp(j0, j1, j2, k5, j4, j3, fact_z, wl, wh, w_hi_out != nullptr);
                            } else {
                                wl = wh = eval_w6j2_f64(j0, j1, j2, k5, j4, j3, fact_d.data());
                            }
                            if (wh > 0.0) {
                                if (idx_out_6) {
                                    idx_out_6[pos * 6 + 0] = j0; idx_out_6[pos * 6 + 1] = j1;
                                    idx_out_6[pos * 6 + 2] = j2; idx_out_6[pos * 6 + 3] = j3;
                                    idx_out_6[pos * 6 + 4] = j4; idx_out_6[pos * 6 + 5] = k5;
                                }
                                if (w_lo_out) w_lo_out[pos] = wl;
                                if (w_hi_out) w_hi_out[pos] = wh;
                                ++pos;
                            }
                        }
                    }
    for (auto &z : fact_z) mpz_clear(z.z);
    return 0;
}

/* ============================================================================
 * Native C++20 Section 3 Certified Wigner-6j^2 Solver
 * Exact 1-to-1 mirror of push_l4.py & audit_certificate.py, ~250x faster!
 * ============================================================================ */

static constexpr int MAX_DM = 16;
static constexpr int DZ = 9;
static constexpr int DE = 5;
static constexpr int T_MU[4][3] = {{3, 4, 5}, {1, 2, 5}, {0, 2, 4}, {0, 1, 3}};

struct SpinVec {
    double v[MAX_DM];
    void zero(int dm) { for (int i = 0; i < dm; ++i) v[i] = 0.0; }
};

struct Edges6 {
    SpinVec e[6];
};

static inline void cg_mul_vec(int dm, const double *a, const double *b, double *out) {
    for (int k = 0; k < dm; ++k) out[k] = 0.0;
    for (int i = 0; i < dm; ++i) {
        double ai = a[i];
        if (ai == 0.0) continue;
        for (int j = 0; j < dm; ++j) {
            double prod = ai * b[j];
            if (prod == 0.0) continue;
            int klo = std::abs(i - j);
            int khi = std::min(i + j, dm - 1);
            for (int k = klo; k <= khi; k += 2) out[k] += prod;
        }
    }
}

static inline void cg_mul_basis(int dm, const double *a, int b_idx, double *out) {
    for (int k = 0; k < dm; ++k) out[k] = 0.0;
    for (int i = 0; i < dm; ++i) {
        double ai = a[i];
        if (ai == 0.0) continue;
        int klo = std::abs(i - b_idx);
        int khi = std::min(i + b_idx, dm - 1);
        for (int k = klo; k <= khi; k += 2) out[k] += ai;
    }
}

struct Term6 {
    double w;
    Edges6 g;
};

static void apply_op_6(int dm, const Edges6 &edges, const int *esm, int n_esm, bool tok, int op,
                       std::vector<Term6> &out) {
    out.clear();
    if (op == 0) {
        out.push_back({1.0, edges});
        return;
    }
    if (op >= 1 && op <= 3) {
        for (int i = 0; i < n_esm; ++i) {
            int ek = esm[i];
            Term6 t{1.0, edges};
            cg_mul_basis(dm, edges.e[ek].v, op, t.g.e[ek].v);
            out.push_back(t);
        }
        return;
    }
    if (op == 4) {
        if (!tok) return;
        const int pairs[3][2] = {{esm[0], esm[1]}, {esm[0], esm[2]}, {esm[1], esm[2]}};
        for (int p = 0; p < 3; ++p) {
            Term6 t{1.0 / 3.0, edges};
            cg_mul_basis(dm, edges.e[pairs[p][0]].v, 1, t.g.e[pairs[p][0]].v);
            cg_mul_basis(dm, edges.e[pairs[p][1]].v, 1, t.g.e[pairs[p][1]].v);
            out.push_back(t);
        }
        return;
    }
    if (op == 5) {
        if (!tok) return;
        const int pairs[3][2] = {{esm[0], esm[1]}, {esm[0], esm[2]}, {esm[1], esm[2]}};
        for (int p = 0; p < 3; ++p) {
            Term6 t{1.0 / 9.0, edges};
            cg_mul_basis(dm, edges.e[pairs[p][0]].v, 2, t.g.e[pairs[p][0]].v);
            cg_mul_basis(dm, edges.e[pairs[p][1]].v, 2, t.g.e[pairs[p][1]].v);
            out.push_back(t);
        }
        Term6 t{-1.0 / 3.0, edges};
        for (int i = 0; i < 3; ++i) cg_mul_basis(dm, edges.e[esm[i]].v, 1, t.g.e[esm[i]].v);
        out.push_back(t);
    }
}

struct K3Quad {
    int M;
    int dm;
    std::vector<double> wt1;      // [M]
    std::vector<double> ch;       // [dm * M]
    std::vector<double> K3_wt;    // [M^3]
    std::vector<double> psi1;     // [M^3]
    std::vector<double> psi_s;    // [M^3]
    std::vector<double> psi_sq;   // [M^3]
    // 1D pre-evaluated vectors
    std::vector<double> w3_1d, q43_1d, q33_1d, q32_1d;

    void init(int mq, int dmax, const double *W3, const double *q43, const double *q33, const double *q32) {
        M = mq; dm = dmax;
        wt1.resize(M);
        std::vector<double> th(M), sin_th(M);
        for (int i = 0; i < M; ++i) {
            th[i] = (i + 1) * M_PI / (M + 1.0);
            sin_th[i] = std::sin(th[i]);
            wt1[i] = (2.0 / (M + 1.0)) * sin_th[i] * sin_th[i];
        }
        std::vector<double> Cw(static_cast<size_t>(M) * M);
        ch.resize(static_cast<size_t>(dm) * M);
        for (int d = 0; d < M; ++d) {
            double ds = static_cast<double>(d + 1);
            for (int a = 0; a < M; ++a) {
                double cval = std::sin(ds * th[a]) / sin_th[a];
                Cw[d * M + a] = cval * wt1[a];
                if (d < dm) ch[d * M + a] = cval;
            }
        }
        size_t M3 = static_cast<size_t>(M) * M * M;
        K3_wt.assign(M3, 0.0);
        psi1.resize(M3); psi_s.resize(M3); psi_sq.resize(M3);
        for (int d = 0; d < M; ++d) {
            double inv_d = 1.0 / static_cast<double>(d + 1);
            const double *cwd = Cw.data() + d * M;
            for (int a = 0; a < M; ++a) {
                double fa = inv_d * cwd[a];
                for (int b = 0; b < M; ++b) {
                    double fab = fa * cwd[b];
                    double *dst = K3_wt.data() + (a * M + b) * M;
                    for (int c = 0; c < M; ++c) dst[c] += fab * cwd[c];
                }
            }
        }
        const double *chi1 = ch.data() + M; // d = 2
        for (int a = 0; a < M; ++a) {
            double c0 = 0.5 * chi1[a];
            for (int b = 0; b < M; ++b) {
                double c1 = 0.5 * chi1[b];
                for (int c = 0; c < M; ++c) {
                    double c2 = 0.5 * chi1[c];
                    size_t idx = (static_cast<size_t>(a) * M + b) * M + c;
                    double p0 = (4.0 / 3.0) * c1 * c2 - (1.0 / 3.0) * c0;
                    double p1 = (4.0 / 3.0) * c0 * c2 - (1.0 / 3.0) * c1;
                    double p2 = (4.0 / 3.0) * c0 * c1 - (1.0 / 3.0) * c2;
                    psi1[idx] = p0;
                    psi_s[idx] = (4.0 / 3.0) * (c0 * c1 + c0 * c2 + c1 * c2) - (1.0 / 3.0) * (c0 + c1 + c2);
                    psi_sq[idx] = p0 * p0 + p1 * p1 + p2 * p2;
                }
            }
        }
        auto eval1d = [&](const double *vec) {
            std::vector<double> out(M, 0.0);
            for (int j = 0; j < dm; ++j)
                for (int a = 0; a < M; ++a)
                    out[a] += vec[j] * ch[j * M + a];
            return out;
        };
        w3_1d = eval1d(W3);
        q43_1d = eval1d(q43);
        q33_1d = eval1d(q33);
        q32_1d = eval1d(q32);
    }

    void eval_1d_spin(const double *av, double *out_M) const {
        for (int a = 0; a < M; ++a) {
            double s = 0.0;
            for (int j = 0; j < dm - 1; ++j) s += av[j] * ch[(j + 1) * M + a];
            out_M[a] = s;
        }
    }

    void int_spins_e5(const double *W_grid, double *out_dm1) const {
        std::vector<double> sum_c(M, 0.0);
        for (int a = 0; a < M; ++a)
            for (int b = 0; b < M; ++b) {
                const double *kw = K3_wt.data() + (a * M + b) * M;
                const double *wg = W_grid + (a * M + b) * M;
                for (int c = 0; c < M; ++c) sum_c[c] += kw[c] * wg[c];
            }
        for (int j = 0; j < dm - 1; ++j) {
            double s = 0.0;
            const double *chj = ch.data() + (j + 1) * M;
            for (int c = 0; c < M; ++c) s += chj[c] * sum_c[c];
            out_dm1[j] = s;
        }
    }

    double int_psi1(const double *W_grid) const {
        size_t M3 = static_cast<size_t>(M) * M * M;
        double s = 0.0;
        for (size_t i = 0; i < M3; ++i) s += K3_wt[i] * psi1[i] * W_grid[i];
        return s;
    }

    double std_exact(const double *W_grid) const {
        size_t M3 = static_cast<size_t>(M) * M * M;
        double m1 = 0.0, m2 = 0.0;
        for (size_t i = 0; i < M3; ++i) {
            double v = W_grid[i];
            double kw = K3_wt[i] * v;
            m1 += kw;
            m2 += kw * v;
        }
        return std::sqrt(std::max(0.0, m2 - m1 * m1));
    }
};

struct K4Pack3 {
    uint8_t em_mask;
    uint8_t tm_mask;
    double coeff;
    std::vector<double> T_sp; // [(dm-1) * 6 * 6 * 6]
    double T_ps[6 * 6 * 6];
};

struct K4Pack4 {
    uint8_t em_mask;
    uint8_t tm_mask;
    double coeff;
    int n_obs;
    std::vector<double> T4; // [n_obs * 6 * 6 * 6 * 6]
};

static inline int count_esm(uint8_t em_mask, int m, int out_esm[3]) {
    int n = 0;
    for (int i = 0; i < 3; ++i) {
        int e = T_MU[m][i];
        if ((em_mask >> e) & 1) out_esm[n++] = e;
    }
    return n;
}

static void shift_3slot_inplace(int dm, double *T_sp, double *T_ps, uint8_t tm_mask) {
    // T_sp[s, o1, o2, o3] -> shift axes (1->triad 1, 2->triad 2, 3->triad 3)
    // T_ps[o1, o2, o3]    -> shift axes (0->triad 1, 1->triad 2, 2->triad 3)
    auto shift_3d = [&](double *A) {
        for (int ax = 0; ax < 3; ++ax) {
            int triad = ax + 1;
            if (!((tm_mask >> triad) & 1)) continue;
            for (int i0 = 0; i0 < 6; ++i0)
                for (int i1 = 0; i1 < 6; ++i1) {
                    int idx0, idx1, idx2, idx4, idx5;
                    if (ax == 0) {
                        idx0 = (0 * 6 + i0) * 6 + i1; idx1 = (1 * 6 + i0) * 6 + i1;
                        idx2 = (2 * 6 + i0) * 6 + i1; idx4 = (4 * 6 + i0) * 6 + i1;
                        idx5 = (5 * 6 + i0) * 6 + i1;
                    } else if (ax == 1) {
                        idx0 = (i0 * 6 + 0) * 6 + i1; idx1 = (i0 * 6 + 1) * 6 + i1;
                        idx2 = (i0 * 6 + 2) * 6 + i1; idx4 = (i0 * 6 + 4) * 6 + i1;
                        idx5 = (i0 * 6 + 5) * 6 + i1;
                    } else {
                        idx0 = (i0 * 6 + i1) * 6 + 0; idx1 = (i0 * 6 + i1) * 6 + 1;
                        idx2 = (i0 * 6 + i1) * 6 + 2; idx4 = (i0 * 6 + i1) * 6 + 4;
                        idx5 = (i0 * 6 + i1) * 6 + 5;
                    }
                    A[idx4] -= (1.0 / 6.0) * A[idx1];
                    A[idx5] += (5.0 / 12.0) * A[idx0] + (1.0 / 4.0) * A[idx2];
                }
        }
    };
    for (int s = 0; s < dm - 1; ++s) shift_3d(T_sp + s * 216);
    shift_3d(T_ps);
}

static void shift_4slot_inplace(int n_obs, double *T4, uint8_t tm_mask) {
    for (int oid = 0; oid < n_obs; ++oid) {
        double *A = T4 + static_cast<size_t>(oid) * 1296;
        for (int ax = 0; ax < 4; ++ax) {
            if (!((tm_mask >> ax) & 1)) continue;
            for (int a = 0; a < 6; ++a)
                for (int b = 0; b < 6; ++b)
                    for (int c = 0; c < 6; ++c) {
                        auto at = [&](int v) -> double & {
                            int idx[4];
                            int pos = 0;
                            for (int d = 0; d < 4; ++d) idx[d] = (d == ax) ? v : (pos == 0 ? (pos++, a) : (pos == 1 ? (pos++, b) : c));
                            return A[((idx[0] * 6 + idx[1]) * 6 + idx[2]) * 6 + idx[3]];
                        };
                        at(4) -= (1.0 / 6.0) * at(1);
                        at(5) += (5.0 / 12.0) * at(0) + (1.0 / 4.0) * at(2);
                    }
        }
    }
}

static void build_k4_3slot_mask(
    const Wigner6jTable &tab, const double *W4,
    uint8_t em_mask, uint8_t tm_mask, bool sym12,
    std::vector<double> &T_sp_out, double T_ps_out[216]) {

    const int dm = tab.dm;
    T_sp_out.assign(static_cast<size_t>(dm - 1) * 216, 0.0);
    std::memset(T_ps_out, 0, 216 * sizeof(double));

    Edges6 base{};
    for (int e = 0; e < 6; ++e) {
        base.e[e].zero(dm);
        if ((em_mask >> e) & 1) {
            for (int j = 0; j < dm; ++j) base.e[e].v[j] = W4[j];
        } else {
            base.e[e].v[0] = 1.0;
        }
    }
    int esm1[3], esm2[3], esm3[3];
    int n1 = count_esm(em_mask, 1, esm1); bool tok1 = (tm_mask >> 1) & 1;
    int n2 = count_esm(em_mask, 2, esm2); bool tok2 = (tm_mask >> 2) & 1;
    int n3 = count_esm(em_mask, 3, esm3); bool tok3 = (tm_mask >> 3) & 1;

    struct Pair12 { int o1, o2; };
    std::vector<Pair12> pairs;
    for (int o1 = 0; o1 < 6; ++o1)
        for (int o2 = sym12 ? o1 : 0; o2 < 6; ++o2)
            pairs.push_back({o1, o2});

    auto &pool = ThreadPool::instance();
    pool.parallel_for(static_cast<int64_t>(pairs.size()), 1, [&](int, int64_t b0, int64_t b1) {
        std::vector<Term6> t1, t2, t2_sub, t3;
        double M3[MAX_DM], G3o[MAX_DM], G3c[MAX_DM], G4c[MAX_DM], G5c[MAX_DM];
        for (int64_t pi = b0; pi < b1; ++pi) {
            int o1 = pairs[pi].o1, o2 = pairs[pi].o2;
            apply_op_6(dm, base, esm1, n1, tok1, o1, t1);
            if (t1.empty()) continue;
            t2.clear();
            for (const auto &x1 : t1) {
                apply_op_6(dm, x1.g, esm2, n2, tok2, o2, t2_sub);
                for (auto &x2 : t2_sub) { x2.w *= x1.w; t2.push_back(x2); }
            }
            if (t2.empty()) continue;
            for (int o3 = 0; o3 < 6; ++o3) {
                double sp_acc[MAX_DM] = {0.0};
                double ps_acc = 0.0;
                for (const auto &x2 : t2) {
                    apply_op_6(dm, x2.g, esm3, n3, tok3, o3, t3);
                    for (const auto &x3 : t3) {
                        double w = x2.w * x3.w;
                        const auto &G = x3.g;
                        // Single-pass M3 marginal gives ALL j_obs = 1..dm-1 AND second term of v_psi!
                        tab.margin_e3(G.e[0].v, G.e[1].v, G.e[2].v, G.e[4].v, G.e[5].v, M3);
                        for (int jo = 1; jo < dm; ++jo) {
                            cg_mul_basis(dm, G.e[3].v, jo, G3o);
                            double dot = 0.0;
                            for (int j = 0; j < dm; ++j) dot += M3[j] * G3o[j];
                            sp_acc[jo - 1] += w * dot;
                        }
                        cg_mul_basis(dm, G.e[3].v, 1, G3c);
                        double term2 = 0.0;
                        for (int j = 0; j < dm; ++j) term2 += M3[j] * G3c[j];
                        cg_mul_basis(dm, G.e[4].v, 1, G4c);
                        cg_mul_basis(dm, G.e[5].v, 1, G5c);
                        double term1 = tab.contract6(G.e[0].v, G.e[1].v, G.e[2].v, G.e[3].v, G4c, G5c);
                        ps_acc += w * ((1.0 / 3.0) * term1 - (1.0 / 6.0) * term2);
                    }
                }
                int cell = (o1 * 6 + o2) * 6 + o3;
                for (int s = 0; s < dm - 1; ++s) T_sp_out[s * 216 + cell] = sp_acc[s];
                T_ps_out[cell] = ps_acc;
            }
        }
    });

    if (sym12) {
        for (int o1 = 0; o1 < 6; ++o1)
            for (int o2 = o1 + 1; o2 < 6; ++o2)
                for (int o3 = 0; o3 < 6; ++o3) {
                    int src = (o1 * 6 + o2) * 6 + o3;
                    int dst = (o2 * 6 + o1) * 6 + o3;
                    for (int s = 0; s < dm - 1; ++s) T_sp_out[s * 216 + dst] = T_sp_out[s * 216 + src];
                    T_ps_out[dst] = T_ps_out[src];
                }
    }
    shift_3slot_inplace(dm, T_sp_out.data(), T_ps_out, tm_mask);
}

struct ObsEdit { int ek; SpinVec ev; };

// sym_mode: 0=none, 1=pair01_23, 2=tri012, 3=D4
static void build_k4_4slot_mask(
    const Wigner6jTable &tab, const double *W4,
    uint8_t em_mask, uint8_t tm_mask, uint8_t inc_mask,
    const std::vector<std::vector<ObsEdit>> &obs_list,
    int sym_mode,
    std::vector<double> &T4_out) {

    const int dm = tab.dm;
    const int n_obs = static_cast<int>(obs_list.size());
    T4_out.assign(static_cast<size_t>(n_obs) * 1296, 0.0);

    int esms[4][3], n_esm[4];
    bool toks[4];
    for (int m = 0; m < 4; ++m) {
        n_esm[m] = count_esm(em_mask, m, esms[m]);
        toks[m] = (tm_mask >> m) & 1;
    }

    Edges6 base0{};
    for (int e = 0; e < 6; ++e) {
        base0.e[e].zero(dm);
        if (((em_mask >> e) & 1) && !((inc_mask >> e) & 1)) {
            for (int j = 0; j < dm; ++j) base0.e[e].v[j] = W4[j];
        } else {
            base0.e[e].v[0] = 1.0;
        }
    }

    bool only_e0 = true;
    for (const auto &obs : obs_list)
        for (const auto &ed : obs) if (ed.ek != 0) only_e0 = false;

    struct Triple012 { int o0, o1, o2, o3_lo; };
    std::vector<Triple012> triples;
    for (int o0 = 0; o0 < 6; ++o0) {
        int o1_lo = (sym_mode == 1 || sym_mode == 2 || sym_mode == 3) ? o0 : 0;
        for (int o1 = o1_lo; o1 < 6; ++o1) {
            int o2_lo = (sym_mode == 2) ? o1 : ((sym_mode == 3) ? o0 : 0);
            for (int o2 = o2_lo; o2 < 6; ++o2) {
                int o3_lo = (sym_mode == 1) ? o2 : ((sym_mode == 3) ? o1 : 0);
                triples.push_back({o0, o1, o2, o3_lo});
            }
        }
    }

    auto &pool = ThreadPool::instance();
    pool.parallel_for(static_cast<int64_t>(triples.size()), 1, [&](int, int64_t b0, int64_t b1) {
        std::vector<Term6> t0, t1, t2, t3, tmp;
        double M0[MAX_DM];
        double tmp_v[MAX_DM], tmp_v2[MAX_DM];
        for (int64_t ti = b0; ti < b1; ++ti) {
            auto tr = triples[ti];
            apply_op_6(dm, base0, esms[0], n_esm[0], toks[0], tr.o0, t0);
            if (t0.empty()) continue;
            t1.clear();
            for (const auto &x0 : t0) {
                apply_op_6(dm, x0.g, esms[1], n_esm[1], toks[1], tr.o1, tmp);
                for (auto &x1 : tmp) { x1.w *= x0.w; t1.push_back(x1); }
            }
            if (t1.empty()) continue;
            t2.clear();
            for (const auto &x1 : t1) {
                apply_op_6(dm, x1.g, esms[2], n_esm[2], toks[2], tr.o2, tmp);
                for (auto &x2 : tmp) { x2.w *= x1.w; t2.push_back(x2); }
            }
            if (t2.empty()) continue;

            for (int o3 = tr.o3_lo; o3 < 6; ++o3) {
                double acc_obs[16] = {0.0};
                for (const auto &x2 : t2) {
                    apply_op_6(dm, x2.g, esms[3], n_esm[3], toks[3], o3, t3);
                    for (const auto &x3 : t3) {
                        double w = x2.w * x3.w;
                        const auto &G = x3.g;
                        if (only_e0) {
                            tab.margin_e0(G.e[1].v, G.e[2].v, G.e[3].v, G.e[4].v, G.e[5].v, M0);
                            for (int oid = 0; oid < n_obs; ++oid) {
                                std::memcpy(tmp_v, G.e[0].v, dm * sizeof(double));
                                for (const auto &ed : obs_list[oid]) {
                                    cg_mul_vec(dm, tmp_v, ed.ev.v, tmp_v2);
                                    std::memcpy(tmp_v, tmp_v2, dm * sizeof(double));
                                }
                                double dot = 0.0;
                                for (int j = 0; j < dm; ++j) dot += M0[j] * tmp_v[j];
                                acc_obs[oid] += w * dot;
                            }
                        } else {
                            for (int oid = 0; oid < n_obs; ++oid) {
                                Edges6 Go = G;
                                for (const auto &ed : obs_list[oid]) {
                                    cg_mul_vec(dm, Go.e[ed.ek].v, ed.ev.v, tmp_v);
                                    std::memcpy(Go.e[ed.ek].v, tmp_v, dm * sizeof(double));
                                }
                                acc_obs[oid] += w * tab.contract6(
                                    Go.e[0].v, Go.e[1].v, Go.e[2].v, Go.e[3].v, Go.e[4].v, Go.e[5].v);
                            }
                        }
                    }
                }
                int cell = ((tr.o0 * 6 + tr.o1) * 6 + tr.o2) * 6 + o3;
                for (int oid = 0; oid < n_obs; ++oid) {
                    T4_out[static_cast<size_t>(oid) * 1296 + cell] = acc_obs[oid];
                }
            }
        }
    });

    // Symmetrize
    auto idx4 = [](int a, int b, int c, int d) { return ((a * 6 + b) * 6 + c) * 6 + d; };
    if (sym_mode == 1) {
        for (int o0 = 0; o0 < 6; ++o0)
            for (int o1 = o0; o1 < 6; ++o1)
                for (int o2 = 0; o2 < 6; ++o2)
                    for (int o3 = o2; o3 < 6; ++o3)
                        for (int oid = 0; oid < n_obs; ++oid) {
                            double *A = T4_out.data() + static_cast<size_t>(oid) * 1296;
                            double v = A[idx4(o0, o1, o2, o3)];
                            A[idx4(o1, o0, o2, o3)] = v;
                            A[idx4(o0, o1, o3, o2)] = v;
                            A[idx4(o1, o0, o3, o2)] = v;
                        }
    } else if (sym_mode == 2) {
        for (int o0 = 0; o0 < 6; ++o0)
            for (int o1 = o0; o1 < 6; ++o1)
                for (int o2 = o1; o2 < 6; ++o2)
                    for (int o3 = 0; o3 < 6; ++o3)
                        for (int oid = 0; oid < n_obs; ++oid) {
                            double *A = T4_out.data() + static_cast<size_t>(oid) * 1296;
                            double v = A[idx4(o0, o1, o2, o3)];
                            A[idx4(o0, o2, o1, o3)] = v; A[idx4(o1, o0, o2, o3)] = v;
                            A[idx4(o1, o2, o0, o3)] = v; A[idx4(o2, o0, o1, o3)] = v;
                            A[idx4(o2, o1, o0, o3)] = v;
                        }
    } else if (sym_mode == 3) {
        for (int o0 = 0; o0 < 6; ++o0)
            for (int o1 = o0; o1 < 6; ++o1)
                for (int o2 = o0; o2 < 6; ++o2)
                    for (int o3 = o1; o3 < 6; ++o3)
                        for (int oid = 0; oid < n_obs; ++oid) {
                            double *A = T4_out.data() + static_cast<size_t>(oid) * 1296;
                            double v = A[idx4(o0, o1, o2, o3)];
                            if (v == 0.0) continue;
                            const int perms[8][4] = {
                                {o0, o1, o2, o3}, {o1, o2, o3, o0}, {o2, o3, o0, o1}, {o3, o0, o1, o2},
                                {o0, o3, o2, o1}, {o3, o2, o1, o0}, {o2, o1, o0, o3}, {o1, o0, o3, o2}
                            };
                            for (int p = 0; p < 8; ++p) A[idx4(perms[p][0], perms[p][1], perms[p][2], perms[p][3])] = v;
                        }
    }
    shift_4slot_inplace(n_obs, T4_out.data(), tm_mask);
}

int section3_solve_impl(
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
    ym_section3_res_t *res_out,
    int32_t bfs_mode) {

    if (!res_out || dmax < 5 || dmax > MAX_DM || (full_audit && dmax < 8) || bfs_mode < 0 || bfs_mode > 2) return -1;
    if (dmax_v < dmax || dmax_v > MAX_DM) dmax_v = std::max(dmax, 13);
    std::memset(res_out, 0, sizeof(ym_section3_res_t));
    auto t0 = std::chrono::steady_clock::now();

    const double M43 = M_tup[0], M33 = M_tup[1], M32 = M_tup[2], M22 = M_tup[3];
    const double c4 = c_tup[0], c3 = c_tup[1], c2 = c_tup[2];
    const double E4 = E_tup[0], E3 = E_tup[1], E2 = E_tup[2];
    const double cl4 = cl_tup[0], cl3 = cl_tup[1], cl2 = cl_tup[2];
    const int dm = dmax;
    const int dm1 = dm - 1;

    // 1. Build Wigner 6j^2 tables (exact GMP rational -> float64)
    Wigner6jTable tab, tab_v;
    tab.build(dm, exact_gmp_6j != 0, false);
    if (use_exact_k4_std) tab_v.build(dmax_v, exact_gmp_6j != 0, false);

    // 2. Bessel ratios & tails
    double u[MAX_DM] = {0.0};
    double I1 = besseli_f64(1, beta);
    for (int d = 2; d <= dm; ++d) u[d - 1] = besseli_f64(d, beta) / I1;
    double tail_cl2 = 0.0, tail_q_hi = 0.0;
    double fact_55[60]; fact_55[0] = 1.0;
    for (int i = 1; i < 60; ++i) fact_55[i] = fact_55[i - 1] * i;
    for (int d = dm + 1; d < 55; ++d) {
        double u_ub = (std::pow(0.5 * beta, d) / (fact_55[d] * I1)) * std::exp((beta * beta) / (4.0 * (d + 1.0)));
        tail_cl2 += d * std::pow(static_cast<double>(d), 2.0 / 3.0) * u_ub;
        tail_q_hi += (d * d) * (u_ub * u_ub);
    }
    tail_cl2 += 1e-15;
    tail_q_hi += 1e-15;
    for (int d = 6; d <= dm; ++d) tail_q_hi += (d * d) * (u[d - 1] * u[d - 1]);

    double b11_ub = (std::pow(0.5 * beta, 11) / fact_55[11]) * std::exp((beta * beta) / 48.0);
    double ea = std::exp(a_kp);
    res_out->w4_d11_ub = std::max({c4, c3, c2}) * ea * std::pow(11.0, 2.0 / 3.0) * (b11_ub / I1);

    const double m43 = M43 * ea, m33 = M33 * ea, m32 = M32 * ea, m22 = M22 * ea;
    double W4[MAX_DM] = {0}, W3[MAX_DM] = {0}, W2[MAX_DM] = {0};
    W4[0] = 1.0 + c4 * ea * tail_cl2;
    W3[0] = 1.0 + c3 * ea * tail_cl2;
    W2[0] = 1.0 + c2 * ea * tail_cl2;
    for (int j = 1; j < dm; ++j) {
        double fac = std::pow(static_cast<double>(j + 1), 2.0 / 3.0) * u[j] * ea;
        W4[j] = c4 * fac;
        W3[j] = c3 * fac;
        W2[j] = c2 * fac;
    }
    const double F2 = E2 * E2;

    auto make_q_vec = [&](double m_val, double qv[MAX_DM]) {
        for (int j = 0; j < dm; ++j) qv[j] = 0.0;
        double e_idx[MAX_DM], sq[MAX_DM];
        for (int idx = 1; idx < 5; ++idx) {
            for (int j = 0; j < dm; ++j) e_idx[j] = (j == idx) ? 1.0 : 0.0;
            cg_mul_vec(dm, e_idx, e_idx, sq);
            double c = (m_val * m_val) * (u[idx] * u[idx]);
            for (int j = 0; j < dm; ++j) qv[j] += c * sq[j];
        }
        qv[0] += (m_val * m_val) * tail_q_hi;
    };
    double q43[MAX_DM], q33[MAX_DM], q32[MAX_DM], q22[MAX_DM];
    make_q_vec(m43, q43); make_q_vec(m33, q33); make_q_vec(m32, q32); make_q_vec(m22, q22);

    auto triad_sums = [&](double m_val, double &t112, double &thigh) {
        double w1[24];
        for (int d = 2; d < 24; ++d) w1[d] = m_val * d * (besseli_f64(d, beta) / I1);
        t112 = 0.0; thigh = 0.0;
        for (int d1 = 2; d1 < 24; ++d1)
            for (int d2 = 2; d2 < 24; ++d2)
                for (int d3 = 2; d3 < 24; ++d3) {
                    if (((d1 + d2 + d3) & 1) == 0) continue;
                    if (d1 + d2 - 1 < d3 || d1 + d3 - 1 < d2 || d2 + d3 - 1 < d1) continue;
                    double val = w1[d1] * w1[d2] * w1[d3];
                    int s[3] = {d1, d2, d3};
                    std::sort(s, s + 3);
                    if (s[0] == 2 && s[1] == 2 && s[2] == 3) t112 += val;
                    else thigh += val;
                }
        thigh += 1e-12;
    };
    double t112_43, thigh_43, t112_33, thigh_33;
    triad_sums(m43, t112_43, thigh_43);
    triad_sums(m33, t112_33, thigh_33);
    const double w112_43 = t112_43 / 3.0;
    const double w112_33 = t112_33 / 3.0;

    // 3. K3 quadrature tables (M=32 and M=48)
    K3Quad H28, H42;
    H28.init(32, dm, W3, q43, q33, q32);
    H42.init(48, dm, W3, q43, q33, q32);

    std::vector<double> W_K2_g(32, 0.0), A2_32_g(32, 0.0), A2_22_g(32, 0.0);
    for (int a = 0; a < 32; ++a) {
        double w2 = 0.0, q32v = 0.0, q22v = 0.0;
        for (int j = 0; j < dm; ++j) {
            double c = H28.ch[j * 32 + a];
            w2 += W2[j] * c; q32v += q32[j] * c; q22v += q22[j] * c;
        }
        W_K2_g[a] = F2 * w2;
        A2_32_g[a] = (0.5 / th32) * q32v;
        A2_22_g[a] = 0.5 * q22v;
    }

    // 4. Build K4 3-slot masks
    std::vector<double> T3_11_sp, T3_10_sp, T3_01_sp, T3_00_sp;
    double T3_11_ps[216], T3_10_ps[216], T3_01_ps[216], T3_00_ps[216];
    const uint8_t EM_ALL = 0x3F, EM_013 = (1 << 0) | (1 << 1) | (1 << 3);
    const uint8_t EM_345 = (1 << 3) | (1 << 4) | (1 << 5), EM_3 = (1 << 3);
    const uint8_t EM_024 = (1 << 0) | (1 << 2) | (1 << 4), EM_0 = (1 << 0);
    build_k4_3slot_mask(tab, W4, EM_ALL, 0x0F, true,  T3_11_sp, T3_11_ps);
    build_k4_3slot_mask(tab, W4, EM_013, 1 << 3, false, T3_10_sp, T3_10_ps);
    build_k4_3slot_mask(tab, W4, EM_345, 1 << 0, false, T3_01_sp, T3_01_ps);
    build_k4_3slot_mask(tab, W4, EM_3,   0,      false, T3_00_sp, T3_00_ps);

    double E4_4 = E4 * E4 * E4 * E4;
    double E4_m = -(E4 * E4 * E4) * (E4 - 1.0);
    double E4_p = (E4 * E4) * (E4 - 1.0) * (E4 - 1.0);
    std::vector<K4Pack3> K4_3_IE2 = {
        {EM_ALL, 0x0F, E4_4, T3_11_sp, {}},
        {EM_013, 1 << 3, E4_m, T3_10_sp, {}},
        {EM_345, 1 << 0, E4_m, T3_01_sp, {}},
        {EM_3, 0, E4_p, T3_00_sp, {}}
    };
    std::memcpy(K4_3_IE2[0].T_ps, T3_11_ps, sizeof(T3_11_ps));
    std::memcpy(K4_3_IE2[1].T_ps, T3_10_ps, sizeof(T3_10_ps));
    std::memcpy(K4_3_IE2[2].T_ps, T3_01_ps, sizeof(T3_01_ps));
    std::memcpy(K4_3_IE2[3].T_ps, T3_00_ps, sizeof(T3_00_ps));
    std::vector<K4Pack3> K4_3_IE3 = {K4_3_IE2[0], K4_3_IE2[2]};

    auto K4_W_L2_norm = [&](uint8_t em_mask) {
        double wsq[MAX_DM], e0v[MAX_DM] = {0};
        e0v[0] = 1.0;
        cg_mul_vec(dm, W4, W4, wsq);
        const double *es[6];
        for (int e = 0; e < 6; ++e) es[e] = ((em_mask >> e) & 1) ? wsq : e0v;
        return std::sqrt(std::max(0.0, tab.contract6(es[0], es[1], es[2], es[3], es[4], es[5])));
    };
    const double W4_L2_all = K4_W_L2_norm(EM_ALL);
    const double W4_L2_345 = K4_W_L2_norm(EM_345);

    // 5. Precompute exact DMAX_V K4 std structures if enabled
    double W4_vlo[MAX_DM] = {0}, W4_vlo_sq[MAX_DM] = {0};
    double dW_L2_tot = 0.0, W4_vlo_L2 = 0.0;
    struct P1Entry { std::array<uint8_t, 6> pt; std::vector<int> nvs; };
    struct P2Entry { std::array<uint8_t, 6> pt; std::vector<std::pair<int, double>> terms; };
    std::vector<P1Entry> pts1;
    std::vector<P2Entry> pts2;

    // General 3-slot exact DMAX_V K4 std structures for use_exact_k4_std >= 2 (rec & biv!)
    struct P1GenTerm { uint8_t e0, e1, e2, e3, e4, e5; uint8_t v0mask; };
    struct P2GenTerm { uint8_t e0, e1, e2, e3, e4, e5; uint8_t p0, p1, p2; double f2; };
    std::vector<P1GenTerm> pts1_gen;
    std::vector<P2GenTerm> pts2_gen;

    if (use_exact_k4_std) {
        double W4_vtr[MAX_DM] = {0}, W4_vtr_sq[MAX_DM] = {0}, W4_vcr[MAX_DM] = {0};
        for (int i = 0; i < 3; ++i) W4_vlo[i] = W4[i];
        for (int i = 0; i < std::min(6, dm); ++i) W4_vtr[i] = W4[i];
        cg_mul_vec(dmax_v, W4_vlo, W4_vlo, W4_vlo_sq);
        cg_mul_vec(dmax_v, W4_vtr, W4_vtr, W4_vtr_sq);
        cg_mul_vec(dmax_v, W4_vtr, W4_vlo, W4_vcr);
        double sT = tab_v.contract6(W4_vtr_sq, W4_vtr_sq, W4_vtr_sq, W4_vtr_sq, W4_vtr_sq, W4_vtr_sq);
        double sL = tab_v.contract6(W4_vlo_sq, W4_vlo_sq, W4_vlo_sq, W4_vlo_sq, W4_vlo_sq, W4_vlo_sq);
        double sC = tab_v.contract6(W4_vcr, W4_vcr, W4_vcr, W4_vcr, W4_vcr, W4_vcr);
        double dW_L2_v = std::sqrt(std::max(0.0, sT - 2.0 * sC + sL));
        W4_vlo_L2 = std::sqrt(std::max(0.0, sL));
        double eps_tail = c4 * ea * tail_cl2;
        for (int j = 6; j < dm; ++j) eps_tail += (j + 1) * std::abs(W4[j]);
        double W4_inf = c4 * ea * tail_cl2;
        for (int j = 0; j < dm; ++j) W4_inf += (j + 1) * std::abs(W4[j]);
        dW_L2_tot = dW_L2_v + 6.0 * eps_tail * std::pow(W4_inf, 5);

        struct SqItem { int t; int n; int e[2]; };
        auto mk_sq = [](int a, int b, int c) {
            return std::array<SqItem, 10>{{
                {0, 0, {0, 0}}, {1, 1, {a, 0}}, {1, 1, {b, 0}}, {1, 1, {c, 0}},
                {2, 2, {a, a}}, {2, 2, {b, b}}, {2, 2, {c, c}},
                {3, 2, {a, b}}, {3, 2, {a, c}}, {3, 2, {b, c}}
            }};
        };
        auto L0 = mk_sq(T_MU[1][0], T_MU[1][1], T_MU[1][2]);
        auto L1 = mk_sq(T_MU[2][0], T_MU[2][1], T_MU[2][2]);
        auto L2 = mk_sq(T_MU[3][0], T_MU[3][1], T_MU[3][2]);
        std::map<std::array<uint8_t, 6>, std::vector<std::pair<int, double>>> p2m;
        for (const auto &a : L0)
            for (const auto &b : L1)
                for (const auto &c : L2) {
                    std::array<uint8_t, 6> p = {0, 0, 0, 0, 0, 0};
                    for (int i = 0; i < a.n; ++i) p[a.e[i]]++;
                    for (int i = 0; i < b.n; ++i) p[b.e[i]]++;
                    for (int i = 0; i < c.n; ++i) p[c.e[i]]++;
                    int nv0 = (a.t == 0 ? 2 : (a.t == 1 ? 1 : 0)) +
                              (b.t == 0 ? 2 : (b.t == 1 ? 1 : 0)) +
                              (c.t == 0 ? 2 : (c.t == 1 ? 1 : 0));
                    double f2 = ((a.t == 1 || a.t == 3) ? 2.0 : 1.0) *
                                ((b.t == 1 || b.t == 3) ? 2.0 : 1.0) *
                                ((c.t == 1 || c.t == 3) ? 2.0 : 1.0);
                    p2m[p].push_back({nv0, f2});
                }
        for (auto &kv : p2m) pts2.push_back({kv.first, std::move(kv.second)});

        const int m1_arr[4] = {-1, 1, 2, 5}, m2_arr[4] = {-1, 0, 2, 4}, m3_arr[4] = {-1, 0, 1, 3};
        std::map<std::array<uint8_t, 6>, std::vector<int>> p1m;
        for (int a : m1_arr)
            for (int b : m2_arr)
                for (int c : m3_arr) {
                    std::array<uint8_t, 6> p = {0, 0, 0, 0, 0, 0};
                    int nv0 = 0;
                    for (int x : {a, b, c}) { if (x < 0) nv0++; else p[x]++; }
                    p1m[p].push_back(nv0);
                }
        for (auto &kv : p1m) pts1.push_back({kv.first, std::move(kv.second)});

        if (use_exact_k4_std >= 2) {
            // T_1={1,2,5}, T_2={0,2,4}, T_3={0,1,3}:
            // e0 in T2 n T3 -> (p2,p3), e1 in T1 n T3 -> (p1,p3), e2 in T1 n T2 -> (p1,p2)
            // e3 in T3 -> p3, e4 in T2 -> p2, e5 in T1 -> p1
            for (int a : m1_arr)
                for (int b : m2_arr)
                    for (int c : m3_arr) {
                        uint8_t p1[6] = {0}, p2[6] = {0}, p3[6] = {0};
                        uint8_t vm = 0;
                        if (a < 0) vm |= 1; else p1[a]++;
                        if (b < 0) vm |= 2; else p2[b]++;
                        if (c < 0) vm |= 4; else p3[c]++;
                        pts1_gen.push_back({
                            static_cast<uint8_t>(p2[0] * 2 + p3[0]),
                            static_cast<uint8_t>(p1[1] * 2 + p3[1]),
                            static_cast<uint8_t>(p1[2] * 2 + p2[2]),
                            p3[3], p2[4], p1[5], vm
                        });
                    }
            for (const auto &a : L0)
                for (const auto &b : L1)
                    for (const auto &c : L2) {
                        uint8_t p1[6] = {0}, p2[6] = {0}, p3[6] = {0};
                        for (int i = 0; i < a.n; ++i) p1[a.e[i]]++;
                        for (int i = 0; i < b.n; ++i) p2[b.e[i]]++;
                        for (int i = 0; i < c.n; ++i) p3[c.e[i]]++;
                        uint8_t q0 = (a.t == 0 ? 2 : (a.t == 1 ? 1 : 0));
                        uint8_t q1 = (b.t == 0 ? 2 : (b.t == 1 ? 1 : 0));
                        uint8_t q2 = (c.t == 0 ? 2 : (c.t == 1 ? 1 : 0));
                        double f2 = ((a.t == 1 || a.t == 3) ? 2.0 : 1.0) *
                                    ((b.t == 1 || b.t == 3) ? 2.0 : 1.0) *
                                    ((c.t == 1 || c.t == 3) ? 2.0 : 1.0);
                        pts2_gen.push_back({
                            static_cast<uint8_t>(p2[0] * 3 + p3[0]),
                            static_cast<uint8_t>(p1[1] * 3 + p3[1]),
                            static_cast<uint8_t>(p1[2] * 3 + p2[2]),
                            p3[3], p2[4], p1[5], q0, q1, q2, f2
                        });
                    }
        }
    }

    // Slot helpers
    auto slot_v7 = [&](uint8_t em_mask, uint8_t tm_mask, int m, double c_always,
                       const double *a_vec, double g_val, double h_val, bool add_A, double v[6]) {
        int esm[3]; int esm_n = count_esm(em_mask, m, esm); bool tok = (tm_mask >> m) & 1;
        for (int i = 0; i < 6; ++i) v[i] = 0.0;
        v[0] = c_always;
        if (add_A) {
            double cA = 0.5 * th43;
            v[0] += cA * esm_n * q43[0];
            v[1] += cA * q43[1]; v[2] += cA * q43[2]; v[3] += cA * q43[3];
            double tail = 0.0;
            for (int j = 4; j < dm; ++j) tail += (j + 1) * std::abs(q43[j]);
            v[0] += cA * esm_n * tail;
            if (tok) { v[0] += cA * thigh_43; v[5] += cA * w112_43; }
        }
        if (a_vec) {
            v[1] += a_vec[0]; v[2] += a_vec[1]; v[3] += a_vec[2];
            double tail = 0.0;
            for (int j = 3; j < dm1; ++j) tail += (j + 2) * std::abs(a_vec[j]);
            v[0] += esm_n * tail;
        }
        if (tok) { v[0] += h_val; v[4] += g_val; }
    };

    auto slot_linf = [](const double v[6], int esm_n, bool tok) {
        double val = std::abs(v[0]) + esm_n * (2.0 * std::abs(v[1]) + 3.0 * std::abs(v[2]) + 4.0 * std::abs(v[3]));
        if (tok) val += 3.0 * std::abs(v[4]) + 3.0 * std::abs(v[5]);
        return val;
    };

    auto eval_k4_3slot = [&](const std::vector<K4Pack3> &packs, const double *a34, double g34, double h34,
                             double *sp_out, double &ps_out, bool add_A = true) {
        for (int s = 0; s < dm1; ++s) sp_out[s] = 0.0;
        ps_out = 0.0;
        for (const auto &pk : packs) {
            double v1[6], v2[6], v3[6];
            slot_v7(pk.em_mask, pk.tm_mask, 1, 1.0, a34, g34, h34, add_A, v1);
            slot_v7(pk.em_mask, pk.tm_mask, 2, 1.0, a34, g34, h34, add_A, v2);
            slot_v7(pk.em_mask, pk.tm_mask, 3, 1.0, a34, g34, h34, add_A, v3);
            double w123[216];
            for (int i = 0; i < 6; ++i)
                for (int j = 0; j < 6; ++j) {
                    double pij = v1[i] * v2[j];
                    for (int k = 0; k < 6; ++k) w123[(i * 6 + j) * 6 + k] = pij * v3[k];
                }
            for (int s = 0; s < dm1; ++s) {
                const double *T = pk.T_sp.data() + s * 216;
                double acc = 0.0;
                for (int c = 0; c < 216; ++c) acc += T[c] * w123[c];
                sp_out[s] += pk.coeff * acc;
            }
            double pacc = 0.0;
            for (int c = 0; c < 216; ++c) pacc += pk.T_ps[c] * w123[c];
            ps_out += pk.coeff * pacc;
        }
    };

    auto eval_k4_std = [&](const double *a34, double g34, double h34, bool add_A = true) -> double {
        double v_all[6];
        slot_v7(EM_ALL, 0x0F, 1, 1.0, a34, g34, h34, add_A, v_all);
        double v_sub[3][6];
        for (int idx = 0; idx < 3; ++idx) slot_v7(EM_345, 1 << 0, idx + 1, 1.0, a34, g34, h34, add_A, v_sub[idx]);
        if (!use_exact_k4_std) {
            double l_all = slot_linf(v_all, 3, true);
            double p1 = std::abs(E4_4) * W4_L2_all * (l_all * l_all * l_all);
            double p2 = std::abs(E4_m) * W4_L2_345;
            for (int idx = 0; idx < 3; ++idx) {
                int esm[3]; int n = count_esm(EM_345, idx + 1, esm);
                p2 *= slot_linf(v_sub[idx], n, false);
            }
            return p1 + p2;
        }
        // Exact DMAX_V Wigner 6j^2 std!
        double v0 = v_all[0];
        double f_lin[MAX_DM] = {0};
        f_lin[1] = v_all[1]; f_lin[2] = v_all[2];
        double eps_L = 3.0 * (4.0 * std::abs(v_all[3])) + 3.0 * std::abs(v_all[4]) + 3.0 * std::abs(v_all[5]);
        double L_lin_inf = std::abs(v0) + 3.0 * (2.0 * std::abs(f_lin[1]) + 3.0 * std::abs(f_lin[2]));

        double f_p[5][MAX_DM] = {{0}};
        f_p[0][0] = 1.0;
        for (int p = 1; p <= 4; ++p) cg_mul_vec(dmax_v, f_p[p - 1], f_lin, f_p[p]);
        double W_p[5][MAX_DM], W1_p[3][MAX_DM];
        for (int p = 0; p <= 4; ++p) cg_mul_vec(dmax_v, W4_vlo_sq, f_p[p], W_p[p]);
        for (int p = 0; p < 3; ++p) cg_mul_vec(dmax_v, W4_vlo, f_p[p], W1_p[p]);

        double EW = 0.0;
        for (const auto &pe : pts1) {
            double ws = 0.0;
            for (int nv : pe.nvs) ws += std::pow(v0, nv);
            EW += ws * tab_v.contract6(W1_p[pe.pt[0]], W1_p[pe.pt[1]], W1_p[pe.pt[2]],
                                       W1_p[pe.pt[3]], W1_p[pe.pt[4]], W1_p[pe.pt[5]]);
        }
        auto &pool = ThreadPool::instance();
        int nt = pool.num_threads();
        std::vector<double> t_ew2(nt, 0.0);
        pool.parallel_for(static_cast<int64_t>(pts2.size()), 16, [&](int tid, int64_t b0, int64_t b1) {
            double s = 0.0;
            for (int64_t i = b0; i < b1; ++i) {
                const auto &pe = pts2[i];
                double ws = 0.0;
                for (auto [nv, f2] : pe.terms) ws += f2 * std::pow(v0, nv);
                s += ws * tab_v.contract6(W_p[pe.pt[0]], W_p[pe.pt[1]], W_p[pe.pt[2]],
                                          W_p[pe.pt[3]], W_p[pe.pt[4]], W_p[pe.pt[5]]);
            }
            t_ew2[tid] += s;
        });
        double EW2 = 0.0;
        for (double v : t_ew2) EW2 += v;
        double std_main = std::sqrt(std::max(0.0, EW2 - EW * EW));
        double L_tot = L_lin_inf + eps_L;
        double rem_L2 = dW_L2_tot * (L_tot * L_tot * L_tot) + W4_vlo_L2 * (L_tot * L_tot * L_tot - L_lin_inf * L_lin_inf * L_lin_inf);
        double sub_maj = (E4 * E4 * E4) * (E4 - 1.0) * W4_L2_345;
        for (int idx = 0; idx < 3; ++idx) {
            int esm[3]; int n = count_esm(EM_345, idx + 1, esm);
            sub_maj *= slot_linf(v_sub[idx], n, false);
        }
        return E4_4 * (std_main + rem_L2) + sub_maj;
    };

    // Exact DMAX_V Wigner 6j^2 std for EM_ALL with arbitrary 3 slot vectors (va, vb, vc)
    auto eval_k4_std_emall_3 = [&](const double va[6], const double vb[6], const double vc[6]) -> double {
        double l1 = slot_linf(va, 3, true), l2 = slot_linf(vb, 3, true), l3 = slot_linf(vc, 3, true);
        double crude = W4_L2_all * l1 * l2 * l3;
        if (crude == 0.0 || use_exact_k4_std < 2) return crude;
        const double *vs3[3] = {va, vb, vc};
        double v0[3], eps_L[3], L_lin[3], L_tot[3];
        double fp[3][3][MAX_DM] = {{{0}}};
        for (int m = 0; m < 3; ++m) {
            v0[m] = vs3[m][0];
            double fl[MAX_DM] = {0};
            fl[1] = vs3[m][1]; fl[2] = vs3[m][2];
            eps_L[m] = 3.0 * (4.0 * std::abs(vs3[m][3])) + 3.0 * std::abs(vs3[m][4]) + 3.0 * std::abs(vs3[m][5]);
            L_lin[m] = std::abs(v0[m]) + 3.0 * (2.0 * std::abs(fl[1]) + 3.0 * std::abs(fl[2]));
            L_tot[m] = L_lin[m] + eps_L[m];
            fp[m][0][0] = 1.0;
            cg_mul_vec(dmax_v, fp[m][0], fl, fp[m][1]);
            cg_mul_vec(dmax_v, fp[m][1], fl, fp[m][2]);
        }
        // Build edge vectors for EW (4/2) and EW2 (9/3)
        double W1_e0[4][MAX_DM], W1_e1[4][MAX_DM], W1_e2[4][MAX_DM];
        double W1_e3[2][MAX_DM], W1_e4[2][MAX_DM], W1_e5[2][MAX_DM];
        double tmp[MAX_DM];
        for (int a = 0; a < 2; ++a) {
            cg_mul_vec(dmax_v, W4_vlo, fp[2][a], W1_e3[a]);
            cg_mul_vec(dmax_v, W4_vlo, fp[1][a], W1_e4[a]);
            cg_mul_vec(dmax_v, W4_vlo, fp[0][a], W1_e5[a]);
            for (int b = 0; b < 2; ++b) {
                cg_mul_vec(dmax_v, fp[1][a], fp[2][b], tmp); cg_mul_vec(dmax_v, W4_vlo, tmp, W1_e0[a * 2 + b]);
                cg_mul_vec(dmax_v, fp[0][a], fp[2][b], tmp); cg_mul_vec(dmax_v, W4_vlo, tmp, W1_e1[a * 2 + b]);
                cg_mul_vec(dmax_v, fp[0][a], fp[1][b], tmp); cg_mul_vec(dmax_v, W4_vlo, tmp, W1_e2[a * 2 + b]);
            }
        }
        double EW = 0.0;
        for (const auto &t : pts1_gen) {
            double ws = ((t.v0mask & 1) ? v0[0] : 1.0) *
                        ((t.v0mask & 2) ? v0[1] : 1.0) *
                        ((t.v0mask & 4) ? v0[2] : 1.0);
            if (ws == 0.0) continue;
            EW += ws * tab_v.contract6(W1_e0[t.e0], W1_e1[t.e1], W1_e2[t.e2],
                                       W1_e3[t.e3], W1_e4[t.e4], W1_e5[t.e5]);
        }
        double W2_e0[9][MAX_DM], W2_e1[9][MAX_DM], W2_e2[9][MAX_DM];
        double W2_e3[3][MAX_DM], W2_e4[3][MAX_DM], W2_e5[3][MAX_DM];
        for (int a = 0; a < 3; ++a) {
            cg_mul_vec(dmax_v, W4_vlo_sq, fp[2][a], W2_e3[a]);
            cg_mul_vec(dmax_v, W4_vlo_sq, fp[1][a], W2_e4[a]);
            cg_mul_vec(dmax_v, W4_vlo_sq, fp[0][a], W2_e5[a]);
            for (int b = 0; b < 3; ++b) {
                cg_mul_vec(dmax_v, fp[1][a], fp[2][b], tmp); cg_mul_vec(dmax_v, W4_vlo_sq, tmp, W2_e0[a * 3 + b]);
                cg_mul_vec(dmax_v, fp[0][a], fp[2][b], tmp); cg_mul_vec(dmax_v, W4_vlo_sq, tmp, W2_e1[a * 3 + b]);
                cg_mul_vec(dmax_v, fp[0][a], fp[1][b], tmp); cg_mul_vec(dmax_v, W4_vlo_sq, tmp, W2_e2[a * 3 + b]);
            }
        }
        double v0p[3][3];
        for (int m = 0; m < 3; ++m) { v0p[m][0] = 1.0; v0p[m][1] = v0[m]; v0p[m][2] = v0[m] * v0[m]; }
        auto &pool = ThreadPool::instance();
        int nt = pool.num_threads();
        std::vector<double> t_ew2(nt, 0.0);
        pool.parallel_for(static_cast<int64_t>(pts2_gen.size()), 32, [&](int tid, int64_t b0, int64_t b1) {
            double s = 0.0;
            for (int64_t i = b0; i < b1; ++i) {
                const auto &t = pts2_gen[i];
                double ws = t.f2 * v0p[0][t.p0] * v0p[1][t.p1] * v0p[2][t.p2];
                if (ws == 0.0) continue;
                s += ws * tab_v.contract6(W2_e0[t.e0], W2_e1[t.e1], W2_e2[t.e2],
                                          W2_e3[t.e3], W2_e4[t.e4], W2_e5[t.e5]);
            }
            t_ew2[tid] += s;
        });
        double EW2 = 0.0;
        for (double v : t_ew2) EW2 += v;
        double std_main = std::sqrt(std::max(0.0, EW2 - EW * EW));
        double L_tot_prod = L_tot[0] * L_tot[1] * L_tot[2];
        double L_lin_prod = L_lin[0] * L_lin[1] * L_lin[2];
        double rem_L2 = dW_L2_tot * L_tot_prod + W4_vlo_L2 * std::max(0.0, L_tot_prod - L_lin_prod);
        return std::min(crude, std_main + rem_L2);
    };

    // K3 IE specs: em_mask (3 bits for edges 0,1,2), tok, coeff
    struct K3Spec { uint8_t em; bool tok; double c; };
    const double E3_3 = E3 * E3 * E3, E3_d = -(E3 * E3 * E3 - E3 * E3);
    const std::vector<K3Spec> K3_IE_2 = {{7, true, E3_3}, {4, false, E3_d}};
    const std::vector<K3Spec> K3_IE_3 = {{7, true, E3_3}};
    const std::vector<K3Spec> K3_RD1_IE = {{7, true, E3_3}, {1, false, E3_d}};
    const std::vector<K3Spec> K3_RD3_IE = {{7, true, E3_3}};

    // mode: 0="34", 1="33", 2="32", 3="root"
    auto eval_K3_full = [&](const K3Quad &H, const std::vector<K3Spec> &specs,
                            const double *a4_v, const double *a33_v, const double *a23_v,
                            double g4_v, double g33_v, double h4_v, double h33_v,
                            int mode, uint8_t inc_mask, std::vector<double> &out_g, bool add_A = true) {
        const int M = H.M;
        const size_t M3 = static_cast<size_t>(M) * M * M;
        out_g.assign(M3, 0.0);
        double fa4[48], f33[48], f23[48];
        H.eval_1d_spin(a4_v, fa4);
        H.eval_1d_spin(a33_v, f33);
        H.eval_1d_spin(a23_v, f23);
        const double a_mul = add_A ? 1.0 : 0.0;

        for (const auto &sp : specs) {
            const uint8_t em = sp.em;
            const bool tok = sp.tok;
            const double c_ie = sp.c;
            const bool e0 = (em & 1) != 0, e1 = (em & 2) != 0, e2 = (em & 4) != 0;
            const bool w0 = e0 && !(inc_mask & 1), w1 = e1 && !(inc_mask & 2), w2 = e2 && !(inc_mask & 4);
            const bool l2_0 = e0, l2_1 = e1, l2_2 = e2 && (mode != 2);
            double l20_1d[48], l21_1d[48], l22_1d[48];
            for (int x = 0; x < M; ++x) {
                l20_1d[x] = l2_0 ? (1.0 + a_mul * (0.5 * th32) * H.q32_1d[x] + f23[x]) : 1.0;
                l21_1d[x] = l2_1 ? (1.0 + a_mul * (0.5 * th32) * H.q32_1d[x] + f23[x]) : 1.0;
                l22_1d[x] = l2_2 ? (1.0 + a_mul * (0.5 * th32) * H.q32_1d[x] + f23[x]) : 1.0;
            }
            for (int a = 0; a < M; ++a) {
                double wb_a = w0 ? H.w3_1d[a] : 1.0;
                double q43_a = e0 ? H.q43_1d[a] : 0.0;
                double q33_a = e0 ? H.q33_1d[a] : 0.0;
                double fa4_a = e0 ? fa4[a] : 0.0;
                double f33_a = e0 ? f33[a] : 0.0;
                double l2_a = l20_1d[a];
                for (int b = 0; b < M; ++b) {
                    double wb_ab = wb_a * (w1 ? H.w3_1d[b] : 1.0);
                    double q43_ab = q43_a + (e1 ? H.q43_1d[b] : 0.0);
                    double q33_ab = q33_a + (e1 ? H.q33_1d[b] : 0.0);
                    double fa4_ab = fa4_a + (e1 ? fa4[b] : 0.0);
                    double f33_ab = f33_a + (e1 ? f33[b] : 0.0);
                    double l2_ab = l2_a * l21_1d[b];
                    size_t row_off = (static_cast<size_t>(a) * M + b) * M;
                    double *dst = out_g.data() + row_off;
                    const double *ps_sq = H.psi_sq.data() + row_off;
                    const double *ps_s = H.psi_s.data() + row_off;
                    for (int cc = 0; cc < M; ++cc) {
                        double wb = wb_ab * (w2 ? H.w3_1d[cc] : 1.0);
                        double l2 = l2_ab * l22_1d[cc];
                        double A4 = a_mul * (0.5 / th43) * (q43_ab + (e2 ? H.q43_1d[cc] : 0.0) + (tok ? (w112_43 * ps_sq[cc] + thigh_43) : 0.0));
                        double A3 = a_mul * 0.5 * (q33_ab + (e2 ? H.q33_1d[cc] : 0.0) + (tok ? (w112_33 * ps_sq[cc] + thigh_33) : 0.0));
                        double Lt4 = 1.0 + A4 + fa4_ab + (e2 ? fa4[cc] : 0.0) + (tok ? (g4_v * ps_s[cc] + h4_v) : 0.0);
                        double Lt3 = 1.0 + A3 + f33_ab + (e2 ? f33[cc] : 0.0) + (tok ? (g33_v * ps_s[cc] + h33_v) : 0.0);
                        double val = (mode == 0) ? (wb * Lt3 * l2) : ((mode == 1) ? (wb * Lt4 * l2) : (wb * Lt4 * Lt3 * l2));
                        dst[cc] += c_ie * val;
                    }
                }
            }
        }
    };

    // 6. Fixed point iteration (100 iters)
    double a4[MAX_DM], a34[MAX_DM], a33[MAX_DM], a32[MAX_DM], a23[MAX_DM], a22[MAX_DM];
    for (int j = 0; j < dm1; ++j) {
        double u2 = u[j + 1] * u[j + 1];
        a4[j]  = m43 * m43 * u2 * 0.4; a34[j] = m43 * m43 * u2 * 0.3;
        a33[j] = m33 * m33 * u2 * 0.3; a32[j] = m32 * m32 * u2 * 0.3;
        a23[j] = m32 * m32 * u2 * 0.2; a22[j] = m22 * m22 * u2 * 0.2;
    }
    double g4 = w112_43 * 0.1, g34 = w112_43 * 0.1, g33 = w112_33 * 0.1;
    double h4 = thigh_43 * 0.2, h34 = thigh_43 * 0.2, h33 = thigh_33 * 0.2;

    std::vector<double> W34_2, W33_2, W32_2, W34_3, W33_3, W34_42, W33_42;
    bool converged = true;
    const double inv_sqrt24 = 1.0 / std::sqrt(24.0);

    for (int it = 0; it < 100; ++it) {
        double f32_g[32], f22_g[32], a23_n[MAX_DM], a22_n[MAX_DM];
        H28.eval_1d_spin(a32, f32_g); H28.eval_1d_spin(a22, f22_g);
        double w23[32], w22[32];
        for (int a = 0; a < 32; ++a) {
            double s32 = 1.0 + A2_32_g[a] + f32_g[a];
            double s22 = 1.0 + A2_22_g[a] + f22_g[a];
            w23[a] = H28.wt1[a] * W_K2_g[a] * s32 * s22 * s22;
            w22[a] = H28.wt1[a] * W_K2_g[a] * s32 * s32 * s22;
        }
        for (int j = 0; j < dm1; ++j) {
            double s23 = 0.0, s22 = 0.0;
            for (int a = 0; a < 32; ++a) {
                double c = H28.ch[(j + 1) * 32 + a];
                s23 += c * w23[a]; s22 += c * w22[a];
            }
            double u2 = u[j + 1] * u[j + 1];
            a23_n[j] = m32 * m32 * u2 * std::max(0.0, s23);
            a22_n[j] = m22 * m22 * u2 * std::max(0.0, s22);
        }

        eval_K3_full(H28, K3_IE_2, a4, a33, a23, g4, g33, h4, h33, 0, 0, W34_2);
        eval_K3_full(H28, K3_IE_2, a4, a33, a23, g4, g33, h4, h33, 1, 0, W33_2);
        eval_K3_full(H28, K3_IE_2, a4, a33, a23, g4, g33, h4, h33, 2, 0, W32_2);
        eval_K3_full(H28, K3_IE_3, a4, a33, a23, g4, g33, h4, h33, 0, 0, W34_3);
        eval_K3_full(H28, K3_IE_3, a4, a33, a23, g4, g33, h4, h33, 1, 0, W33_3);

        double s34[MAX_DM], s33[MAX_DM], s32[MAX_DM], a34_n[MAX_DM], a33_n[MAX_DM], a32_n[MAX_DM];
        H28.int_spins_e5(W34_2.data(), s34); H28.int_spins_e5(W33_2.data(), s33); H28.int_spins_e5(W32_2.data(), s32);
        for (int j = 0; j < dm1; ++j) {
            double u2 = u[j + 1] * u[j + 1];
            a34_n[j] = m43 * m43 * u2 * std::max(0.0, s34[j]);
            a33_n[j] = m33 * m33 * u2 * std::max(0.0, s33[j]);
            a32_n[j] = m32 * m32 * u2 * std::max(0.0, s32[j]);
        }
        double g34_n = w112_43 * std::max(0.0, H28.int_psi1(W34_3.data()));
        double g33_n = w112_33 * std::max(0.0, H28.int_psi1(W33_3.data()));
        double h34_n = h34, h33_n = h33;
        if (it % 4 == 0 || it >= 25) {
            eval_K3_full(H42, K3_IE_3, a4, a33, a23, g4, g33, h4, h33, 0, 0, W34_42);
            eval_K3_full(H42, K3_IE_3, a4, a33, a23, g4, g33, h4, h33, 1, 0, W33_42);
            h34_n = thigh_43 * inv_sqrt24 * H42.std_exact(W34_42.data());
            h33_n = thigh_33 * inv_sqrt24 * H42.std_exact(W33_42.data());
        }

        double sp4[MAX_DM], dummy_sp[MAX_DM], ps4 = 0.0, dummy_ps = 0.0;
        eval_k4_3slot(K4_3_IE2, a34, g34, h34, sp4, dummy_ps);
        eval_k4_3slot(K4_3_IE3, a34, g34, h34, dummy_sp, ps4);
        double a4_n[MAX_DM];
        for (int j = 0; j < dm1; ++j) a4_n[j] = m43 * m43 * u[j + 1] * u[j + 1] * std::max(0.0, sp4[j]);
        double g4_n = w112_43 * std::max(0.0, ps4);
        double h4_n = (it % 4 == 0 || it >= 25) ? (thigh_43 * inv_sqrt24 * eval_k4_std(a34, g34, h34)) : h4;

        if (std::max({a4_n[0], a34_n[0], a33_n[0]}) > 10.0) { converged = false; break; }
        double diff = std::max({std::abs(h4_n - h4), std::abs(h34_n - h34), std::abs(h33_n - h33)});
        for (int j = 0; j < dm1; ++j) {
            diff = std::max({diff, std::abs(a4_n[j] - a4[j]), std::abs(a34_n[j] - a34[j]),
                             std::abs(a33_n[j] - a33[j]), std::abs(a32_n[j] - a32[j]),
                             std::abs(a23_n[j] - a23[j]), std::abs(a22_n[j] - a22[j])});
            a4[j] = a4_n[j]; a34[j] = a34_n[j]; a33[j] = a33_n[j];
            a32[j] = a32_n[j]; a23[j] = a23_n[j]; a22[j] = a22_n[j];
        }
        g4 = g4_n; g34 = g34_n; g33 = g33_n; h4 = h4_n; h34 = h34_n; h33 = h33_n;
        if (it >= 28 && diff < 1e-10) break;
    }

    if (!converged) {
        res_out->converged = 0;
        res_out->core_max = 999.0;
        for (int i = 0; i < 4; ++i) res_out->M_req[i] = 999.0;
        return 0;
    }
    res_out->converged = 1;

    // 7. Build K4 4-slot root masks
    auto mk_basis_sv = [&](int idx) { SpinVec s{}; s.zero(dm); s.v[idx] = 1.0; return s; };
    SpinVec sv_chi12 = mk_basis_sv(1), sv_chi1 = mk_basis_sv(2);
    SpinVec sv_1pchi1 = mk_basis_sv(0); sv_1pchi1.v[2] = 1.0;
    SpinVec sv_W4{}; sv_W4.zero(dm); for (int j = 0; j < dm; ++j) sv_W4.v[j] = W4[j];

    std::vector<std::vector<ObsEdit>> rd1_obs = {{{0, sv_chi12}}, {{0, sv_1pchi1}}};
    std::vector<std::vector<ObsEdit>> rd3_obs_all = {
        {{0, sv_chi12}, {1, sv_chi12}, {3, sv_chi12}},
        {{0, mk_basis_sv(2)}, {1, mk_basis_sv(2)}, {3, mk_basis_sv(2)}},
        {{0, mk_basis_sv(3)}, {1, mk_basis_sv(3)}, {3, mk_basis_sv(3)}},
        {{0, mk_basis_sv(4)}, {1, mk_basis_sv(4)}, {3, mk_basis_sv(4)}},
        {{0, mk_basis_sv(5)}, {1, mk_basis_sv(5)}, {3, mk_basis_sv(5)}},
        {{0, mk_basis_sv(7)}, {1, mk_basis_sv(7)}, {3, mk_basis_sv(7)}},
        {{0, sv_chi12}, {1, sv_chi12}, {3, sv_chi1}},
        {{0, sv_chi12}, {1, sv_chi1}, {3, mk_basis_sv(3)}},
        {{0, sv_chi12}, {1, sv_chi12}, {3, sv_W4}},
    };
    if (!full_audit) rd3_obs_all.resize(1);

    std::vector<K4Pack4> K4_RD1(4), K4_RD3(2), K4_D2O, K4_D4C;
    const uint8_t rd1_em[4] = {EM_ALL, EM_013, EM_024, EM_0};
    const uint8_t rd1_tm[4] = {0x0F, 1 << 3, 1 << 2, 0};
    const double rd1_c[4] = {E4_4, E4_m, E4_m, E4_p};
    for (int i = 0; i < 4; ++i) {
        K4_RD1[i] = {rd1_em[i], rd1_tm[i], rd1_c[i], 2, {}};
        build_k4_4slot_mask(tab, W4, rd1_em[i], rd1_tm[i], 1 << 0, rd1_obs, i == 0 ? 1 : 0, K4_RD1[i].T4);
    }
    const uint8_t rd3_em[2] = {EM_ALL, EM_013};
    const uint8_t rd3_tm[2] = {0x0F, 1 << 3};
    const double rd3_c[2] = {E4_4, E4_m};
    for (int i = 0; i < 2; ++i) {
        K4_RD3[i] = {rd3_em[i], rd3_tm[i], rd3_c[i], static_cast<int>(rd3_obs_all.size()), {}};
        build_k4_4slot_mask(tab, W4, rd3_em[i], rd3_tm[i], EM_013, rd3_obs_all, i == 0 ? 2 : 0, K4_RD3[i].T4);
    }
    if (full_audit) {
        K4_D2O.resize(1);
        K4_D2O[0] = {EM_ALL, 0x0F, E4_4, 1, {}};
        build_k4_4slot_mask(tab, W4, EM_ALL, 0x0F, (1 << 0) | (1 << 5), {{{0, sv_chi12}, {5, sv_chi12}}}, 1, K4_D2O[0].T4);
        K4_D4C.resize(1);
        K4_D4C[0] = {EM_ALL, 0x0F, E4_4, 1, {}};
        build_k4_4slot_mask(tab, W4, EM_ALL, 0x0F, (1 << 0) | (1 << 2) | (1 << 3) | (1 << 5),
                            {{{0, sv_chi12}, {2, sv_chi12}, {3, sv_chi12}, {5, sv_chi12}}}, 3, K4_D4C[0].T4);
    }

    // 8. Degree-graded univariate (rc, z <= DZ) and bivariate (biv, z <= DZ, eta <= DE) recursions
    // Helper: 1D grid polynomial multiply of vectors of length N
    auto poly1_mul = [](const std::vector<std::vector<double>> &P,
                        const std::vector<std::vector<double>> &Q, int dz) {
        size_t N = 0;
        for (const auto &v : P) if (!v.empty()) { N = v.size(); break; }
        std::vector<std::vector<double>> out(dz + 1);
        if (N == 0) return out;
        for (int i = 0; i <= dz; ++i) {
            if (P[i].empty()) continue;
            for (int j = 0; j <= dz - i; ++j) {
                if (Q[j].empty()) continue;
                auto &dst = out[i + j];
                if (dst.empty()) dst.assign(N, 0.0);
                for (size_t x = 0; x < N; ++x) dst[x] += P[i][x] * Q[j][x];
            }
        }
        return out;
    };

    auto bpoly_mul = [](const std::vector<std::vector<std::vector<double>>> &P,
                        const std::vector<std::vector<std::vector<double>>> &Q, int dz) {
        size_t N = 0;
        for (const auto &row : P) {
            for (const auto &v : row) if (!v.empty()) { N = v.size(); break; }
            if (N > 0) break;
        }
        std::vector<std::vector<std::vector<double>>> out(dz + 1, std::vector<std::vector<double>>(DE + 1));
        if (N == 0) return out;
        for (int i = 0; i <= dz; ++i)
            for (int e1 = 0; e1 <= DE; ++e1) {
                if (P[i][e1].empty()) continue;
                for (int j = 0; j <= dz - i; ++j)
                    for (int e2 = 0; e2 <= DE - e1; ++e2) {
                        if (Q[j][e2].empty()) continue;
                        auto &dst = out[i + j][e1 + e2];
                        if (dst.empty()) dst.assign(N, 0.0);
                        const double *pa = P[i][e1].data(), *pb = Q[j][e2].data();
                        for (size_t x = 0; x < N; ++x) dst[x] += pa[x] * pb[x];
                    }
            }
        return out;
    };

    // Univariate (rc) arrays
    double a2_3[DZ + 1][MAX_DM] = {{0}}, a2_2[DZ + 1][MAX_DM] = {{0}};
    double a3_4[DZ + 1][MAX_DM] = {{0}}, a3_3[DZ + 1][MAX_DM] = {{0}}, a3_2[DZ + 1][MAX_DM] = {{0}};
    double a4_p[DZ + 1][MAX_DM] = {{0}};
    double g4_p[DZ + 1] = {0}, g34_p[DZ + 1] = {0}, g33_p[DZ + 1] = {0};
    double h4_p[DZ + 1] = {0}, h34_p[DZ + 1] = {0}, h33_p[DZ + 1] = {0};
    // 6 types: 0="4", 1="34", 2="33", 3="32", 4="23", 5="22"
    double W_rec_spins[6][DZ + 1][MAX_DM] = {{{0}}};
    std::vector<double> W34_rc_42(48u * 48u * 48u, 0.0), W33_rc_42(48u * 48u * 48u, 0.0);

    auto k3_rc_mode = [&](const K3Quad &H, const std::vector<K3Spec> &specs, int mode, int k_max,
                          bool sum_all_z, uint8_t inc_mask, std::vector<double> &out_g, bool add_A = true) {
        const int M = H.M;
        const size_t M3 = static_cast<size_t>(M) * M * M;
        out_g.assign(M3, 0.0);
        for (const auto &sp : specs) {
            const uint8_t em = sp.em;
            const bool tok = sp.tok;
            const bool e0 = (em & 1) != 0, e1 = (em & 2) != 0, e2 = (em & 4) != 0;
            std::vector<double> Wb(M3, 1.0), A4(M3, 0.0), A3(M3, 0.0);
            for (int a = 0; a < M; ++a)
                for (int b = 0; b < M; ++b) {
                    size_t off = (static_cast<size_t>(a) * M + b) * M;
                    for (int cc = 0; cc < M; ++cc) {
                        double wv = 1.0;
                        if (e0 && !(inc_mask & 1)) wv *= H.w3_1d[a];
                        if (e1 && !(inc_mask & 2)) wv *= H.w3_1d[b];
                        if (e2 && !(inc_mask & 4)) wv *= H.w3_1d[cc];
                        Wb[off + cc] = wv;
                        if (add_A) {
                            double q4 = (e0 ? H.q43_1d[a] : 0.0) + (e1 ? H.q43_1d[b] : 0.0) + (e2 ? H.q43_1d[cc] : 0.0);
                            double q3 = (e0 ? H.q33_1d[a] : 0.0) + (e1 ? H.q33_1d[b] : 0.0) + (e2 ? H.q33_1d[cc] : 0.0);
                            A4[off + cc] = (0.5 / th43) * (q4 + (tok ? (w112_43 * H.psi_sq[off + cc] + thigh_43) : 0.0));
                            A3[off + cc] = 0.5 * (q3 + (tok ? (w112_33 * H.psi_sq[off + cc] + thigh_33) : 0.0));
                        }
                    }
                }
            auto mk_p = [&](const std::vector<double> &A, const double av[][MAX_DM], const double *gv, const double *hv) {
                std::vector<std::vector<double>> P(k_max + 1);
                P[0].resize(M3);
                for (size_t i = 0; i < M3; ++i) P[0][i] = 1.0 + A[i];
                double f1d[48];
                for (int d = 1; d <= k_max; ++d) {
                    H.eval_1d_spin(av[d], f1d);
                    P[d].resize(M3);
                    for (int a = 0; a < M; ++a)
                        for (int b = 0; b < M; ++b) {
                            double fab = (e0 ? f1d[a] : 0.0) + (e1 ? f1d[b] : 0.0);
                            size_t off = (static_cast<size_t>(a) * M + b) * M;
                            for (int cc = 0; cc < M; ++cc) {
                                P[d][off + cc] = fab + (e2 ? f1d[cc] : 0.0) + (tok ? (gv[d] * H.psi_s[off + cc] + hv[d]) : 0.0);
                            }
                        }
                }
                return P;
            };
            std::vector<std::vector<std::vector<double>>> factors;
            if (mode != 0) factors.push_back(mk_p(A4, a4_p, g4_p, h4_p));
            if (mode != 1) factors.push_back(mk_p(A3, a3_3, g33_p, h33_p));
            for (int e = 0; e < 3; ++e) {
                if (!((em >> e) & 1)) continue;
                if (mode == 2 && e == 2) continue;
                std::vector<std::vector<double>> Pe(k_max + 1);
                Pe[0].resize(M3);
                for (int a = 0; a < M; ++a)
                    for (int b = 0; b < M; ++b) {
                        size_t off = (static_cast<size_t>(a) * M + b) * M;
                        for (int cc = 0; cc < M; ++cc) {
                            int idx = (e == 0) ? a : (e == 1 ? b : cc);
                            Pe[0][off + cc] = add_A ? (1.0 + (0.5 * th32) * H.q32_1d[idx]) : 1.0;
                        }
                    }
                double f1d[48];
                for (int d = 1; d <= k_max; ++d) {
                    H.eval_1d_spin(a2_3[d], f1d);
                    Pe[d].resize(M3);
                    for (int a = 0; a < M; ++a)
                        for (int b = 0; b < M; ++b) {
                            size_t off = (static_cast<size_t>(a) * M + b) * M;
                            for (int cc = 0; cc < M; ++cc) {
                                int idx = (e == 0) ? a : (e == 1 ? b : cc);
                                Pe[d][off + cc] = f1d[idx];
                            }
                        }
                }
                factors.push_back(std::move(Pe));
            }
            auto cur = std::move(factors[0]);
            for (size_t fi = 1; fi < factors.size(); ++fi) cur = poly1_mul(cur, factors[fi], k_max);
            if (sum_all_z) {
                for (int d = 0; d <= k_max; ++d)
                    if (!cur[d].empty())
                        for (size_t i = 0; i < M3; ++i) out_g[i] += sp.c * Wb[i] * cur[d][i];
            } else if (!cur[k_max].empty()) {
                for (size_t i = 0; i < M3; ++i) out_g[i] += sp.c * Wb[i] * cur[k_max][i];
            }
        }
    };

    for (int k = 0; k <= DZ; ++k) {
        auto mk_s1 = [&](const std::vector<double> &A, const double av[][MAX_DM]) {
            std::vector<std::vector<double>> P(k + 1, std::vector<double>(32, 0.0));
            for (int a = 0; a < 32; ++a) P[0][a] = 1.0 + A[a];
            for (int i = 1; i <= k; ++i) H28.eval_1d_spin(av[i], P[i].data());
            return P;
        };
        auto s32 = mk_s1(A2_32_g, a3_2), s22 = mk_s1(A2_22_g, a2_2);
        auto p23 = poly1_mul(poly1_mul(s32, s22, k), s22, k)[k];
        auto p22 = poly1_mul(poly1_mul(s32, s32, k), s22, k)[k];
        for (int j = 0; j < dm1; ++j) {
            double v23 = 0.0, v22 = 0.0;
            for (int a = 0; a < 32; ++a) {
                double cw = H28.ch[(j + 1) * 32 + a] * H28.wt1[a] * W_K2_g[a];
                v23 += cw * p23[a]; v22 += cw * p22[a];
            }
            W_rec_spins[4][k][j] = v23;
            W_rec_spins[5][k][j] = v22;
        }

        k3_rc_mode(H28, K3_IE_2, 0, k, false, 0, W34_2);
        k3_rc_mode(H28, K3_IE_2, 1, k, false, 0, W33_2);
        k3_rc_mode(H28, K3_IE_2, 2, k, false, 0, W32_2);
        k3_rc_mode(H28, K3_IE_3, 0, k, false, 0, W34_3);
        k3_rc_mode(H28, K3_IE_3, 1, k, false, 0, W33_3);
        H28.int_spins_e5(W34_2.data(), W_rec_spins[1][k]);
        H28.int_spins_e5(W33_2.data(), W_rec_spins[2][k]);
        H28.int_spins_e5(W32_2.data(), W_rec_spins[3][k]);

        auto k4_rc_eval = [&](const std::vector<K4Pack3> &packs, double *sp_out, double &ps_out) {
            for (int s = 0; s < dm1; ++s) sp_out[s] = 0.0;
            ps_out = 0.0;
            for (const auto &pk : packs) {
                double vs[3][DZ + 1][6];
                for (int m = 1; m <= 3; ++m)
                    for (int i = 0; i <= k; ++i)
                        slot_v7(pk.em_mask, pk.tm_mask, m, i == 0 ? 1.0 : 0.0,
                                i == 0 ? nullptr : a3_4[i], i == 0 ? 0.0 : g34_p[i],
                                i == 0 ? 0.0 : h34_p[i], i == 0, vs[m - 1][i]);
                for (int i1 = 0; i1 <= k; ++i1)
                    for (int i2 = 0; i2 <= k - i1; ++i2) {
                        int i3 = k - i1 - i2;
                        double w123[216];
                        for (int a = 0; a < 6; ++a)
                            for (int b = 0; b < 6; ++b) {
                                double pab = vs[0][i1][a] * vs[1][i2][b];
                                for (int c = 0; c < 6; ++c) w123[(a * 6 + b) * 6 + c] = pab * vs[2][i3][c];
                            }
                        for (int s = 0; s < dm1; ++s) {
                            const double *T = pk.T_sp.data() + s * 216;
                            double acc = 0.0;
                            for (int c = 0; c < 216; ++c) acc += T[c] * w123[c];
                            sp_out[s] += pk.coeff * acc;
                        }
                        double pacc = 0.0;
                        for (int c = 0; c < 216; ++c) pacc += pk.T_ps[c] * w123[c];
                        ps_out += pk.coeff * pacc;
                    }
            }
        };
        double sp4_2k[MAX_DM], dummy_sp[MAX_DM], ps4_3k = 0.0, dummy_ps = 0.0;
        k4_rc_eval(K4_3_IE2, sp4_2k, dummy_ps);
        k4_rc_eval(K4_3_IE3, dummy_sp, ps4_3k);
        for (int j = 0; j < dm1; ++j) W_rec_spins[0][k][j] = sp4_2k[j];

        if (k < DZ) {
            for (int j = 0; j < dm1; ++j) {
                double u2 = u[j + 1] * u[j + 1];
                a2_3[k + 1][j] = m32 * m32 * u2 * std::max(0.0, W_rec_spins[4][k][j]);
                a2_2[k + 1][j] = m22 * m22 * u2 * std::max(0.0, W_rec_spins[5][k][j]);
                a3_4[k + 1][j] = m43 * m43 * u2 * std::max(0.0, W_rec_spins[1][k][j]);
                a3_3[k + 1][j] = m33 * m33 * u2 * std::max(0.0, W_rec_spins[2][k][j]);
                a3_2[k + 1][j] = m32 * m32 * u2 * std::max(0.0, W_rec_spins[3][k][j]);
                a4_p[k + 1][j] = m43 * m43 * u2 * std::max(0.0, sp4_2k[j]);
            }
            g34_p[k + 1] = w112_43 * std::max(0.0, H28.int_psi1(W34_3.data()));
            g33_p[k + 1] = w112_33 * std::max(0.0, H28.int_psi1(W33_3.data()));
            k3_rc_mode(H42, K3_IE_3, 0, k, false, 0, W34_42);
            k3_rc_mode(H42, K3_IE_3, 1, k, false, 0, W33_42);
            for (size_t i = 0; i < W34_42.size(); ++i) { W34_rc_42[i] += W34_42[i]; W33_rc_42[i] += W33_42[i]; }
            h34_p[k + 1] = thigh_43 * inv_sqrt24 * H42.std_exact(W34_42.data());
            h33_p[k + 1] = thigh_33 * inv_sqrt24 * H42.std_exact(W33_42.data());
            g4_p[k + 1] = w112_43 * std::max(0.0, ps4_3k);
            double l2_4k = 0.0;
            for (const auto &pk : K4_3_IE3) {
                if (use_exact_k4_std >= 2 && pk.em_mask == EM_ALL) {
                    double vlist[DZ + 1][6];
                    for (int i = 0; i <= k; ++i) {
                        slot_v7(pk.em_mask, pk.tm_mask, 1, i == 0 ? 1.0 : 0.0,
                                i == 0 ? nullptr : a3_4[i], i == 0 ? 0.0 : g34_p[i],
                                i == 0 ? 0.0 : h34_p[i], i == 0, vlist[i]);
                    }
                    double sk_ex = 0.0;
                    for (int i1 = 0; i1 <= k; ++i1)
                        for (int i2 = i1; i2 <= k - i1; ++i2) {
                            int i3 = k - i1 - i2;
                            if (i3 < i2) continue;
                            double mult = (i1 == i2 && i2 == i3) ? 1.0 : ((i1 == i2 || i2 == i3) ? 3.0 : 6.0);
                            sk_ex += mult * eval_k4_std_emall_3(vlist[i1], vlist[i2], vlist[i3]);
                        }
                    l2_4k += std::abs(pk.coeff) * sk_ex;
                    continue;
                }
                double lm[3][DZ + 1];
                for (int m = 1; m <= 3; ++m) {
                    int esm[3]; int n = count_esm(pk.em_mask, m, esm); bool tok = (pk.tm_mask >> m) & 1;
                    for (int i = 0; i <= k; ++i) {
                        double v[6];
                        slot_v7(pk.em_mask, pk.tm_mask, m, i == 0 ? 1.0 : 0.0,
                                i == 0 ? nullptr : a3_4[i], i == 0 ? 0.0 : g34_p[i],
                                i == 0 ? 0.0 : h34_p[i], i == 0, v);
                        lm[m - 1][i] = slot_linf(v, n, tok);
                    }
                }
                double sk = 0.0;
                for (int i1 = 0; i1 <= k; ++i1)
                    for (int i2 = 0; i2 <= k - i1; ++i2)
                        sk += lm[0][i1] * lm[1][i2] * lm[2][k - i1 - i2];
                double wn = (pk.em_mask == EM_ALL) ? W4_L2_all : W4_L2_345;
                l2_4k += std::abs(pk.coeff) * wn * sk;
            }
            h4_p[k + 1] = thigh_43 * inv_sqrt24 * l2_4k;
        }
    }

    auto eval_k4_root_rc = [&](const std::vector<K4Pack4> &packs, std::vector<double> &tot) {
        if (packs.empty()) { tot.assign(1, 0.0); return; }
        int n_obs = packs[0].n_obs;
        tot.assign(n_obs, 0.0);
        for (const auto &pk : packs) {
            double vs[4][DZ + 1][6];
            for (int m = 0; m < 4; ++m)
                for (int i = 0; i <= DZ; ++i)
                    slot_v7(pk.em_mask, pk.tm_mask, m, i == 0 ? 1.0 : 0.0,
                            i == 0 ? nullptr : a3_4[i], i == 0 ? 0.0 : g34_p[i],
                            i == 0 ? 0.0 : h34_p[i], i == 0, vs[m][i]);
            double P01[DZ + 1][36] = {{0}}, P23[DZ + 1][36] = {{0}};
            for (int i = 0; i <= DZ; ++i)
                for (int j = 0; j <= DZ - i; ++j)
                    for (int a = 0; a < 6; ++a)
                        for (int b = 0; b < 6; ++b) {
                            P01[i + j][a * 6 + b] += vs[0][i][a] * vs[1][j][b];
                            P23[i + j][a * 6 + b] += vs[2][i][a] * vs[3][j][b];
                        }
            for (int s01 = 0; s01 <= DZ; ++s01) {
                double m23[36] = {0};
                for (int s23 = 0; s23 <= DZ - s01; ++s23)
                    for (int c = 0; c < 36; ++c) m23[c] += P23[s23][c];
                for (int oid = 0; oid < n_obs; ++oid) {
                    const double *T = pk.T4.data() + static_cast<size_t>(oid) * 1296;
                    double acc = 0.0;
                    for (int ab = 0; ab < 36; ++ab) {
                        double p = P01[s01][ab];
                        if (p == 0.0) continue;
                        const double *Tr = T + ab * 36;
                        double s = 0.0;
                        for (int cd = 0; cd < 36; ++cd) s += Tr[cd] * m23[cd];
                        acc += p * s;
                    }
                    tot[oid] += pk.coeff * acc;
                }
            }
        }
    };

    std::vector<double> rc_k4d1, rc_k4d3, rc_k4d2o, rc_k4d4c;
    eval_k4_root_rc(K4_RD1, rc_k4d1);
    eval_k4_root_rc(K4_RD3, rc_k4d3);
    eval_k4_root_rc(K4_D2O, rc_k4d2o);
    eval_k4_root_rc(K4_D4C, rc_k4d4c);

    std::vector<double> rc_k3d1_g, rc_k3d2_g, rc_k3d3_g;
    k3_rc_mode(H28, K3_RD1_IE, 3, DZ, true, 1 << 0, rc_k3d1_g);
    k3_rc_mode(H28, K3_RD3_IE, 3, DZ, true, (1 << 0) | (1 << 1), rc_k3d2_g);
    k3_rc_mode(H28, K3_RD3_IE, 3, DZ, true, 7, rc_k3d3_g);

    std::vector<double> rc_k2_g(32, 0.0);
    {
        auto mk_s = [&](const std::vector<double> &A, const double av[][MAX_DM]) {
            std::vector<std::vector<double>> P(DZ + 1, std::vector<double>(32, 0.0));
            for (int a = 0; a < 32; ++a) P[0][a] = 1.0 + A[a];
            for (int i = 1; i <= DZ; ++i) H28.eval_1d_spin(av[i], P[i].data());
            return P;
        };
        auto s32 = mk_s(A2_32_g, a3_2), s22 = mk_s(A2_22_g, a2_2);
        auto pr = poly1_mul(poly1_mul(s32, s32, DZ), poly1_mul(s22, s22, DZ), DZ);
        for (int z = 0; z <= DZ; ++z)
            if (!pr[z].empty())
                for (int a = 0; a < 32; ++a) rc_k2_g[a] += F2 * pr[z][a];
    }

    // 9. Bivariate (z, eta) recursion
    bool has_a23b[DZ + 1][DE + 1] = {{false}}, has_a22b[DZ + 1][DE + 1] = {{false}};
    bool has_a34b[DZ + 1][DE + 1] = {{false}}, has_a33b[DZ + 1][DE + 1] = {{false}};
    bool has_a32b[DZ + 1][DE + 1] = {{false}}, has_a4b[DZ + 1][DE + 1] = {{false}};
    double a2_3b[DZ + 1][DE + 1][MAX_DM] = {{{0}}}, a2_2b[DZ + 1][DE + 1][MAX_DM] = {{{0}}};
    double a3_4b[DZ + 1][DE + 1][MAX_DM] = {{{0}}}, a3_3b[DZ + 1][DE + 1][MAX_DM] = {{{0}}};
    double a3_2b[DZ + 1][DE + 1][MAX_DM] = {{{0}}}, a4_b[DZ + 1][DE + 1][MAX_DM] = {{{0}}};
    double g4_b[DZ + 1][DE + 1] = {{0}}, g34_b[DZ + 1][DE + 1] = {{0}}, g33_b[DZ + 1][DE + 1] = {{0}};
    double h4_b[DZ + 1][DE + 1] = {{0}}, h34_b[DZ + 1][DE + 1] = {{0}}, h33_b[DZ + 1][DE + 1] = {{0}};
    double W_biv_spins[6][DZ + 1][DE + 1][MAX_DM] = {{{{0}}}};

    auto slot_k2_biv = [&](const std::vector<double> &A, const bool has[][DE + 1],
                           const double ab[][DE + 1][MAX_DM], int k_max) {
        std::vector<std::vector<std::vector<double>>> P(k_max + 1, std::vector<std::vector<double>>(DE + 1));
        P[0][0].assign(32, 1.0);
        P[0][1] = A;
        for (int i = 1; i <= k_max; ++i)
            for (int ei = 0; ei <= DE; ++ei)
                if (has[i][ei]) {
                    P[i][ei].resize(32);
                    H28.eval_1d_spin(ab[i][ei], P[i][ei].data());
                }
        return P;
    };

    auto k3_biv_mode = [&](const K3Quad &H, const std::vector<K3Spec> &specs, int mode, int k_max,
                           bool root_sum, uint8_t inc_mask,
                           std::vector<std::vector<double>> &out_by_eta,
                           std::vector<double> *root_out_g, bool add_A = true) {
        const int M = H.M;
        const size_t M3 = static_cast<size_t>(M) * M * M;
        if (root_sum) root_out_g->assign(M3, 0.0);
        else out_by_eta.assign(DE + 1, {});

        for (const auto &sp : specs) {
            const uint8_t em = sp.em;
            const bool tok = sp.tok;
            const bool e0 = (em & 1) != 0, e1 = (em & 2) != 0, e2 = (em & 4) != 0;
            std::vector<double> Wb(M3, 1.0), A4(add_A ? M3 : 0, 0.0), A3(add_A ? M3 : 0, 0.0);
            for (int a = 0; a < M; ++a)
                for (int b = 0; b < M; ++b) {
                    size_t off = (static_cast<size_t>(a) * M + b) * M;
                    for (int cc = 0; cc < M; ++cc) {
                        double wv = 1.0;
                        if (e0 && !(inc_mask & 1)) wv *= H.w3_1d[a];
                        if (e1 && !(inc_mask & 2)) wv *= H.w3_1d[b];
                        if (e2 && !(inc_mask & 4)) wv *= H.w3_1d[cc];
                        Wb[off + cc] = wv;
                        if (add_A) {
                            double q4 = (e0 ? H.q43_1d[a] : 0.0) + (e1 ? H.q43_1d[b] : 0.0) + (e2 ? H.q43_1d[cc] : 0.0);
                            double q3 = (e0 ? H.q33_1d[a] : 0.0) + (e1 ? H.q33_1d[b] : 0.0) + (e2 ? H.q33_1d[cc] : 0.0);
                            A4[off + cc] = (0.5 / th43) * (q4 + (tok ? (w112_43 * H.psi_sq[off + cc] + thigh_43) : 0.0));
                            A3[off + cc] = 0.5 * (q3 + (tok ? (w112_33 * H.psi_sq[off + cc] + thigh_33) : 0.0));
                        }
                    }
                }
            auto mk_p = [&](const std::vector<double> &A, const bool has[][DE + 1],
                            const double ab[][DE + 1][MAX_DM],
                            const double gb[][DE + 1], const double hb[][DE + 1]) {
                std::vector<std::vector<std::vector<double>>> P(k_max + 1, std::vector<std::vector<double>>(DE + 1));
                P[0][0].assign(M3, 1.0);
                if (add_A) P[0][1] = A;
                double f1d[48];
                for (int i = 1; i <= k_max; ++i)
                    for (int ei = 0; ei <= DE; ++ei) {
                        bool ha = has[i][ei];
                        bool ht = tok && (gb[i][ei] != 0.0 || hb[i][ei] != 0.0);
                        if (!ha && !ht) continue;
                        if (ha) H.eval_1d_spin(ab[i][ei], f1d);
                        P[i][ei].resize(M3);
                        for (int a = 0; a < M; ++a)
                            for (int b = 0; b < M; ++b) {
                                double fab = ha ? ((e0 ? f1d[a] : 0.0) + (e1 ? f1d[b] : 0.0)) : 0.0;
                                size_t off = (static_cast<size_t>(a) * M + b) * M;
                                for (int cc = 0; cc < M; ++cc) {
                                    double v = ha ? (fab + (e2 ? f1d[cc] : 0.0)) : 0.0;
                                    if (ht) v += gb[i][ei] * H.psi_s[off + cc] + hb[i][ei];
                                    P[i][ei][off + cc] = v;
                                }
                            }
                    }
                return P;
            };

            std::vector<std::vector<std::vector<std::vector<double>>>> factors;
            if (mode != 0) factors.push_back(mk_p(A4, has_a4b, a4_b, g4_b, h4_b));
            if (mode != 1) factors.push_back(mk_p(A3, has_a33b, a3_3b, g33_b, h33_b));
            for (int e = 0; e < 3; ++e) {
                if (!((em >> e) & 1)) continue;
                if (mode == 2 && e == 2) continue;
                std::vector<std::vector<std::vector<double>>> Pe(k_max + 1, std::vector<std::vector<double>>(DE + 1));
                Pe[0][0].assign(M3, 1.0);
                if (add_A) {
                    Pe[0][1].resize(M3);
                    for (int a = 0; a < M; ++a)
                        for (int b = 0; b < M; ++b) {
                            size_t off = (static_cast<size_t>(a) * M + b) * M;
                            for (int cc = 0; cc < M; ++cc) {
                                int idx = (e == 0) ? a : (e == 1 ? b : cc);
                                Pe[0][1][off + cc] = (0.5 * th32) * H.q32_1d[idx];
                            }
                        }
                }
                double f1d[48];
                for (int i = 1; i <= k_max; ++i)
                    for (int ei = 0; ei <= DE; ++ei) {
                        if (!has_a23b[i][ei]) continue;
                        H.eval_1d_spin(a2_3b[i][ei], f1d);
                        Pe[i][ei].resize(M3);
                        for (int a = 0; a < M; ++a)
                            for (int b = 0; b < M; ++b) {
                                size_t off = (static_cast<size_t>(a) * M + b) * M;
                                for (int cc = 0; cc < M; ++cc) {
                                    int idx = (e == 0) ? a : (e == 1 ? b : cc);
                                    Pe[i][ei][off + cc] = f1d[idx];
                                }
                            }
                    }
                factors.push_back(std::move(Pe));
            }
            auto cur = std::move(factors[0]);
            for (size_t fi = 1; fi < factors.size(); ++fi) cur = bpoly_mul(cur, factors[fi], k_max);
            if (root_sum) {
                for (int z = 0; z <= k_max; ++z)
                    for (int ei = 0; ei <= max_eta[z]; ++ei)
                        if (!cur[z][ei].empty())
                            for (size_t i = 0; i < M3; ++i) (*root_out_g)[i] += sp.c * Wb[i] * cur[z][ei][i];
            } else {
                for (int ei = 0; ei <= DE; ++ei) {
                    if (cur[k_max][ei].empty()) continue;
                    if (out_by_eta[ei].empty()) out_by_eta[ei].assign(M3, 0.0);
                    for (size_t i = 0; i < M3; ++i) out_by_eta[ei][i] += sp.c * Wb[i] * cur[k_max][ei][i];
                }
            }
        }
    };

    for (int k = 0; k <= DZ; ++k) {
        auto s32b = slot_k2_biv(A2_32_g, has_a32b, a3_2b, k);
        auto s22b = slot_k2_biv(A2_22_g, has_a22b, a2_2b, k);
        auto p23 = bpoly_mul(bpoly_mul(s32b, s22b, k), s22b, k)[k];
        auto p22 = bpoly_mul(bpoly_mul(s32b, s32b, k), s22b, k)[k];

        std::vector<std::vector<double>> W34_2b, W33_2b, W32_2b, W34_3b, W33_3b;
        k3_biv_mode(H28, K3_IE_2, 0, k, false, 0, W34_2b, nullptr);
        k3_biv_mode(H28, K3_IE_2, 1, k, false, 0, W33_2b, nullptr);
        k3_biv_mode(H28, K3_IE_2, 2, k, false, 0, W32_2b, nullptr);
        k3_biv_mode(H28, K3_IE_3, 0, k, false, 0, W34_3b, nullptr);
        k3_biv_mode(H28, K3_IE_3, 1, k, false, 0, W33_3b, nullptr);

        auto k4_biv_eval = [&](const std::vector<K4Pack3> &packs,
                               double sp_out[DE + 1][MAX_DM], double ps_out[DE + 1]) {
            std::memset(sp_out, 0, (DE + 1) * MAX_DM * sizeof(double));
            std::memset(ps_out, 0, (DE + 1) * sizeof(double));
            for (const auto &pk : packs) {
                bool has_v[3][DZ + 1][DE + 1] = {{{false}}};
                double vs[3][DZ + 1][DE + 1][6];
                for (int m = 1; m <= 3; ++m) {
                    has_v[m - 1][0][0] = true; slot_v7(pk.em_mask, pk.tm_mask, m, 1.0, nullptr, 0.0, 0.0, false, vs[m - 1][0][0]);
                    has_v[m - 1][0][1] = true; slot_v7(pk.em_mask, pk.tm_mask, m, 0.0, nullptr, 0.0, 0.0, true, vs[m - 1][0][1]);
                    for (int i = 1; i <= k; ++i)
                        for (int ei = 0; ei <= DE; ++ei)
                            if (has_a34b[i][ei] || g34_b[i][ei] != 0.0 || h34_b[i][ei] != 0.0) {
                                has_v[m - 1][i][ei] = true;
                                slot_v7(pk.em_mask, pk.tm_mask, m, 0.0,
                                        has_a34b[i][ei] ? a3_4b[i][ei] : nullptr,
                                        g34_b[i][ei], h34_b[i][ei], false, vs[m - 1][i][ei]);
                            }
                }
                bool has_p12[DZ + 1][DE + 1] = {{false}};
                double P12[DZ + 1][DE + 1][36] = {{{0}}};
                for (int i1 = 0; i1 <= k; ++i1)
                    for (int e1 = 0; e1 <= DE; ++e1) {
                        if (!has_v[0][i1][e1]) continue;
                        for (int i2 = 0; i2 <= k - i1; ++i2)
                            for (int e2 = 0; e2 <= DE - e1; ++e2) {
                                if (!has_v[1][i2][e2]) continue;
                                has_p12[i1 + i2][e1 + e2] = true;
                                double *dst = P12[i1 + i2][e1 + e2];
                                for (int a = 0; a < 6; ++a)
                                    for (int b = 0; b < 6; ++b)
                                        dst[a * 6 + b] += vs[0][i1][e1][a] * vs[1][i2][e2][b];
                            }
                    }
                for (int s12 = 0; s12 <= k; ++s12) {
                    int i3 = k - s12;
                    for (int e12 = 0; e12 <= DE; ++e12) {
                        if (!has_p12[s12][e12]) continue;
                        const double *m12 = P12[s12][e12];
                        for (int e3 = 0; e3 <= DE - e12; ++e3) {
                            if (!has_v[2][i3][e3]) continue;
                            const double *v3 = vs[2][i3][e3];
                            double w123[216];
                            for (int ab = 0; ab < 36; ++ab)
                                for (int c = 0; c < 6; ++c) w123[ab * 6 + c] = m12[ab] * v3[c];
                            for (int s = 0; s < dm1; ++s) {
                                const double *T = pk.T_sp.data() + s * 216;
                                double acc = 0.0;
                                for (int c = 0; c < 216; ++c) acc += T[c] * w123[c];
                                sp_out[e12 + e3][s] += pk.coeff * acc;
                            }
                            double pacc = 0.0;
                            for (int c = 0; c < 216; ++c) pacc += pk.T_ps[c] * w123[c];
                            ps_out[e12 + e3] += pk.coeff * pacc;
                        }
                    }
                }
            }
        };

        double sp4_2b[DE + 1][MAX_DM], dummy_spb[DE + 1][MAX_DM], ps4_3b[DE + 1], dummy_psb[DE + 1];
        k4_biv_eval(K4_3_IE2, sp4_2b, dummy_psb);
        k4_biv_eval(K4_3_IE3, dummy_spb, ps4_3b);

        for (int ei = 0; ei <= DE; ++ei) {
            if (!p23[ei].empty()) {
                for (int j = 0; j < dm1; ++j) {
                    double s = 0.0;
                    for (int a = 0; a < 32; ++a) s += H28.ch[(j + 1) * 32 + a] * H28.wt1[a] * W_K2_g[a] * p23[ei][a];
                    W_biv_spins[4][k][ei][j] = s;
                }
            }
            if (!p22[ei].empty()) {
                for (int j = 0; j < dm1; ++j) {
                    double s = 0.0;
                    for (int a = 0; a < 32; ++a) s += H28.ch[(j + 1) * 32 + a] * H28.wt1[a] * W_K2_g[a] * p22[ei][a];
                    W_biv_spins[5][k][ei][j] = s;
                }
            }
            if (!W34_2b[ei].empty()) H28.int_spins_e5(W34_2b[ei].data(), W_biv_spins[1][k][ei]);
            if (!W33_2b[ei].empty()) H28.int_spins_e5(W33_2b[ei].data(), W_biv_spins[2][k][ei]);
            if (!W32_2b[ei].empty()) H28.int_spins_e5(W32_2b[ei].data(), W_biv_spins[3][k][ei]);
            for (int j = 0; j < dm1; ++j) W_biv_spins[0][k][ei][j] = sp4_2b[ei][j];
        }

        if (k < DZ) {
            std::vector<std::vector<double>> W34_3b_42, W33_3b_42;
            k3_biv_mode(H42, K3_IE_3, 0, k, false, 0, W34_3b_42, nullptr);
            k3_biv_mode(H42, K3_IE_3, 1, k, false, 0, W33_3b_42, nullptr);

            double l2_4b[DE + 1] = {0};
            for (const auto &pk : K4_3_IE3) {
                if (use_exact_k4_std >= 2 && pk.em_mask == EM_ALL) {
                    struct BivSlot { int i, e; double v[6]; };
                    std::vector<BivSlot> slots;
                    {
                        BivSlot s0{0, 0, {0}};
                        slot_v7(pk.em_mask, pk.tm_mask, 1, 1.0, nullptr, 0.0, 0.0, false, s0.v);
                        slots.push_back(s0);
                        BivSlot s1{0, 1, {0}};
                        slot_v7(pk.em_mask, pk.tm_mask, 1, 0.0, nullptr, 0.0, 0.0, true, s1.v);
                        slots.push_back(s1);
                        for (int i = 1; i <= k; ++i)
                            for (int ei = 0; ei <= DE; ++ei)
                                if (has_a34b[i][ei] || g34_b[i][ei] != 0.0 || h34_b[i][ei] != 0.0) {
                                    BivSlot sb{i, ei, {0}};
                                    slot_v7(pk.em_mask, pk.tm_mask, 1, 0.0,
                                            has_a34b[i][ei] ? a3_4b[i][ei] : nullptr,
                                            g34_b[i][ei], h34_b[i][ei], false, sb.v);
                                    slots.push_back(sb);
                                }
                    }
                    int ns = static_cast<int>(slots.size());
                    for (int a = 0; a < ns; ++a)
                        for (int b = a; b < ns; ++b) {
                            int i12 = slots[a].i + slots[b].i;
                            int e12 = slots[a].e + slots[b].e;
                            if (i12 > k || e12 > DE) continue;
                            for (int c = b; c < ns; ++c) {
                                if (i12 + slots[c].i != k) continue;
                                int et = e12 + slots[c].e;
                                if (et > DE) continue;
                                double mult = (a == b && b == c) ? 1.0 : ((a == b || b == c) ? 3.0 : 6.0);
                                l2_4b[et] += std::abs(pk.coeff) * mult *
                                             eval_k4_std_emall_3(slots[a].v, slots[b].v, slots[c].v);
                            }
                        }
                    continue;
                }
                double lm[3][DZ + 1][DE + 1] = {{{0}}};
                for (int m = 1; m <= 3; ++m) {
                    int esm[3]; int n = count_esm(pk.em_mask, m, esm); bool tok = (pk.tm_mask >> m) & 1;
                    double v[6];
                    slot_v7(pk.em_mask, pk.tm_mask, m, 1.0, nullptr, 0.0, 0.0, false, v); lm[m - 1][0][0] = slot_linf(v, n, tok);
                    slot_v7(pk.em_mask, pk.tm_mask, m, 0.0, nullptr, 0.0, 0.0, true, v);  lm[m - 1][0][1] = slot_linf(v, n, tok);
                    for (int i = 1; i <= k; ++i)
                        for (int ei = 0; ei <= DE; ++ei)
                            if (has_a34b[i][ei] || g34_b[i][ei] != 0.0 || h34_b[i][ei] != 0.0) {
                                slot_v7(pk.em_mask, pk.tm_mask, m, 0.0,
                                        has_a34b[i][ei] ? a3_4b[i][ei] : nullptr,
                                        g34_b[i][ei], h34_b[i][ei], false, v);
                                lm[m - 1][i][ei] = slot_linf(v, n, tok);
                            }
                }
                double P12l[DZ + 1][DE + 1] = {{0}};
                for (int i1 = 0; i1 <= k; ++i1)
                    for (int e1 = 0; e1 <= DE; ++e1) {
                        if (lm[0][i1][e1] == 0.0) continue;
                        for (int i2 = 0; i2 <= k - i1; ++i2)
                            for (int e2 = 0; e2 <= DE - e1; ++e2)
                                P12l[i1 + i2][e1 + e2] += lm[0][i1][e1] * lm[1][i2][e2];
                    }
                double wn = (pk.em_mask == EM_ALL) ? W4_L2_all : W4_L2_345;
                for (int s12 = 0; s12 <= k; ++s12) {
                    int i3 = k - s12;
                    for (int e12 = 0; e12 <= DE; ++e12) {
                        if (P12l[s12][e12] == 0.0) continue;
                        for (int e3 = 0; e3 <= DE - e12; ++e3)
                            if (lm[2][i3][e3] > 0.0) l2_4b[e12 + e3] += std::abs(pk.coeff) * wn * P12l[s12][e12] * lm[2][i3][e3];
                    }
                }
            }

            for (int ei = 0; ei <= DE; ++ei) {
                auto set_a = [&](bool cond, double *dst, const double *src, double mv) {
                    if (!cond) return false;
                    for (int j = 0; j < dm1; ++j) dst[j] = mv * mv * u[j + 1] * u[j + 1] * std::max(0.0, src[j]);
                    return true;
                };
                has_a23b[k + 1][ei] = set_a(!p23[ei].empty(), a2_3b[k + 1][ei], W_biv_spins[4][k][ei], m32);
                has_a22b[k + 1][ei] = set_a(!p22[ei].empty(), a2_2b[k + 1][ei], W_biv_spins[5][k][ei], m22);
                has_a34b[k + 1][ei] = set_a(!W34_2b[ei].empty(), a3_4b[k + 1][ei], W_biv_spins[1][k][ei], m43);
                has_a33b[k + 1][ei] = set_a(!W33_2b[ei].empty(), a3_3b[k + 1][ei], W_biv_spins[2][k][ei], m33);
                has_a32b[k + 1][ei] = set_a(!W32_2b[ei].empty(), a3_2b[k + 1][ei], W_biv_spins[3][k][ei], m32);
                if (!W34_3b[ei].empty()) g34_b[k + 1][ei] = w112_43 * std::max(0.0, H28.int_psi1(W34_3b[ei].data()));
                if (!W33_3b[ei].empty()) g33_b[k + 1][ei] = w112_33 * std::max(0.0, H28.int_psi1(W33_3b[ei].data()));
                if (!W34_3b_42[ei].empty()) h34_b[k + 1][ei] = thigh_43 * inv_sqrt24 * H42.std_exact(W34_3b_42[ei].data());
                if (!W33_3b_42[ei].empty()) h33_b[k + 1][ei] = thigh_33 * inv_sqrt24 * H42.std_exact(W33_3b_42[ei].data());
                bool any_sp4 = false;
                for (int j = 0; j < dm1; ++j) if (sp4_2b[ei][j] > 0.0) { any_sp4 = true; break; }
                has_a4b[k + 1][ei] = set_a(any_sp4, a4_b[k + 1][ei], sp4_2b[ei], m43);
                if (ps4_3b[ei] > 0.0) g4_b[k + 1][ei] = w112_43 * ps4_3b[ei];
                if (l2_4b[ei] > 0.0) h4_b[k + 1][ei] = thigh_43 * inv_sqrt24 * l2_4b[ei];
            }
        }
    }

    auto eval_k4_root_biv = [&](const std::vector<K4Pack4> &packs, std::vector<double> &tot) {
        if (packs.empty()) { tot.assign(1, 0.0); return; }
        int n_obs = packs[0].n_obs;
        tot.assign(n_obs, 0.0);
        for (const auto &pk : packs) {
            bool has_v[4][DZ + 1][DE + 1] = {{{false}}};
            double vs[4][DZ + 1][DE + 1][6];
            for (int m = 0; m < 4; ++m) {
                has_v[m][0][0] = true; slot_v7(pk.em_mask, pk.tm_mask, m, 1.0, nullptr, 0.0, 0.0, false, vs[m][0][0]);
                has_v[m][0][1] = true; slot_v7(pk.em_mask, pk.tm_mask, m, 0.0, nullptr, 0.0, 0.0, true, vs[m][0][1]);
                for (int i = 1; i <= DZ; ++i)
                    for (int ei = 0; ei <= DE; ++ei)
                        if (has_a34b[i][ei] || g34_b[i][ei] != 0.0 || h34_b[i][ei] != 0.0) {
                            has_v[m][i][ei] = true;
                            slot_v7(pk.em_mask, pk.tm_mask, m, 0.0,
                                    has_a34b[i][ei] ? a3_4b[i][ei] : nullptr,
                                    g34_b[i][ei], h34_b[i][ei], false, vs[m][i][ei]);
                        }
            }
            bool has01[DZ + 1][DE + 1] = {{false}}, has23[DZ + 1][DE + 1] = {{false}};
            double P01[DZ + 1][DE + 1][36] = {{{0}}}, P23[DZ + 1][DE + 1][36] = {{{0}}};
            for (int i = 0; i <= DZ; ++i)
                for (int e1 = 0; e1 <= DE; ++e1) {
                    if (!has_v[0][i][e1] && !has_v[2][i][e1]) continue;
                    for (int j = 0; j <= DZ - i; ++j)
                        for (int e2 = 0; e2 <= DE - e1; ++e2) {
                            if (has_v[0][i][e1] && has_v[1][j][e2]) {
                                has01[i + j][e1 + e2] = true;
                                double *dst = P01[i + j][e1 + e2];
                                for (int a = 0; a < 6; ++a)
                                    for (int b = 0; b < 6; ++b) dst[a * 6 + b] += vs[0][i][e1][a] * vs[1][j][e2][b];
                            }
                            if (has_v[2][i][e1] && has_v[3][j][e2]) {
                                has23[i + j][e1 + e2] = true;
                                double *dst = P23[i + j][e1 + e2];
                                for (int a = 0; a < 6; ++a)
                                    for (int b = 0; b < 6; ++b) dst[a * 6 + b] += vs[2][i][e1][a] * vs[3][j][e2][b];
                            }
                        }
                }
            for (int s01 = 0; s01 <= DZ; ++s01)
                for (int e01 = 0; e01 <= DE; ++e01) {
                    if (!has01[s01][e01]) continue;
                    double m23[36] = {0};
                    bool any23 = false;
                    for (int s23 = 0; s23 <= DZ - s01; ++s23) {
                        int me = max_eta[s01 + s23] - e01;
                        if (me < 0) continue;
                        for (int e23 = 0; e23 <= std::min(DE, me); ++e23)
                            if (has23[s23][e23]) {
                                for (int c = 0; c < 36; ++c) m23[c] += P23[s23][e23][c];
                                any23 = true;
                            }
                    }
                    if (!any23) continue;
                    for (int oid = 0; oid < n_obs; ++oid) {
                        const double *T = pk.T4.data() + static_cast<size_t>(oid) * 1296;
                        double acc = 0.0;
                        for (int ab = 0; ab < 36; ++ab) {
                            double p = P01[s01][e01][ab];
                            if (p == 0.0) continue;
                            const double *Tr = T + ab * 36;
                            double s = 0.0;
                            for (int cd = 0; cd < 36; ++cd) s += Tr[cd] * m23[cd];
                            acc += p * s;
                        }
                        tot[oid] += pk.coeff * acc;
                    }
                }
        }
    };

    std::vector<double> biv_k4d1, biv_k4d3, biv_k4d2o, biv_k4d4c;
    eval_k4_root_biv(K4_RD1, biv_k4d1);
    eval_k4_root_biv(K4_RD3, biv_k4d3);
    eval_k4_root_biv(K4_D2O, biv_k4d2o);
    eval_k4_root_biv(K4_D4C, biv_k4d4c);

    std::vector<double> biv_k3d1_g, biv_k3d2_g, biv_k3d3_g;
    std::vector<std::vector<double>> dummy_biv;
    k3_biv_mode(H28, K3_RD1_IE, 3, DZ, true, 1 << 0, dummy_biv, &biv_k3d1_g);
    k3_biv_mode(H28, K3_RD3_IE, 3, DZ, true, (1 << 0) | (1 << 1), dummy_biv, &biv_k3d2_g);
    k3_biv_mode(H28, K3_RD3_IE, 3, DZ, true, 7, dummy_biv, &biv_k3d3_g);

    std::vector<double> biv_k2_g(32, 0.0);
    {
        auto s32b = slot_k2_biv(A2_32_g, has_a32b, a3_2b, DZ);
        auto s22b = slot_k2_biv(A2_22_g, has_a22b, a2_2b, DZ);
        auto p2r = bpoly_mul(bpoly_mul(s32b, s32b, DZ), bpoly_mul(s22b, s22b, DZ), DZ);
        for (int z = 0; z <= DZ; ++z)
            for (int ei = 0; ei <= max_eta[z]; ++ei)
                if (!p2r[z][ei].empty())
                    for (int a = 0; a < 32; ++a) biv_k2_g[a] += F2 * p2r[z][ei][a];
    }

    // 10. Knaster-Tarski post-fixed-point operator T_w6(x*) <= x*
    double sum_h34_p = 0.0, sum_h33_p = 0.0, sum_h4_p = 0.0;
    for (int i = 0; i <= DZ; ++i) { sum_h34_p += h34_p[i]; sum_h33_p += h33_p[i]; sum_h4_p += h4_p[i]; }

    struct W6State {
        double a4[MAX_DM], a34[MAX_DM], a33[MAX_DM], a32[MAX_DM], a23[MAX_DM], a22[MAX_DM];
        double g4, g34, g33, h4, h34, h33;
    };
    W6State cur{};
    for (int j = 0; j < dm1; ++j) {
        cur.a4[j] = a4[j]; cur.a34[j] = a34[j]; cur.a33[j] = a33[j];
        cur.a32[j] = a32[j]; cur.a23[j] = a23[j]; cur.a22[j] = a22[j];
    }
    cur.g4 = g4; cur.g34 = g34; cur.g33 = g33; cur.h4 = h4; cur.h34 = h34; cur.h33 = h33;

    auto w6_step = [&](const W6State &in) -> W6State {
        W6State out{};
        double f32_g[32], f22_g[32], w23[32], w22[32];
        H28.eval_1d_spin(in.a32, f32_g); H28.eval_1d_spin(in.a22, f22_g);
        for (int a = 0; a < 32; ++a) {
            double s32 = 1.0 + A2_32_g[a] + f32_g[a], s22 = 1.0 + A2_22_g[a] + f22_g[a];
            w23[a] = H28.wt1[a] * W_K2_g[a] * s32 * s22 * s22;
            w22[a] = H28.wt1[a] * W_K2_g[a] * s32 * s32 * s22;
        }
        for (int j = 0; j < dm1; ++j) {
            double s23 = 0.0, s22 = 0.0;
            for (int a = 0; a < 32; ++a) {
                double c = H28.ch[(j + 1) * 32 + a];
                s23 += c * w23[a]; s22 += c * w22[a];
            }
            double u2 = u[j + 1] * u[j + 1];
            out.a23[j] = m32 * m32 * u2 * std::max(0.0, s23);
            out.a22[j] = m22 * m22 * u2 * std::max(0.0, s22);
        }
        eval_K3_full(H28, K3_IE_2, in.a4, in.a33, in.a23, in.g4, in.g33, in.h4, in.h33, 0, 0, W34_2);
        eval_K3_full(H28, K3_IE_2, in.a4, in.a33, in.a23, in.g4, in.g33, in.h4, in.h33, 1, 0, W33_2);
        eval_K3_full(H28, K3_IE_2, in.a4, in.a33, in.a23, in.g4, in.g33, in.h4, in.h33, 2, 0, W32_2);
        eval_K3_full(H28, K3_IE_3, in.a4, in.a33, in.a23, in.g4, in.g33, in.h4, in.h33, 0, 0, W34_3);
        eval_K3_full(H28, K3_IE_3, in.a4, in.a33, in.a23, in.g4, in.g33, in.h4, in.h33, 1, 0, W33_3);
        double s34[MAX_DM], s33[MAX_DM], s32[MAX_DM];
        H28.int_spins_e5(W34_2.data(), s34); H28.int_spins_e5(W33_2.data(), s33); H28.int_spins_e5(W32_2.data(), s32);
        for (int j = 0; j < dm1; ++j) {
            double u2 = u[j + 1] * u[j + 1];
            out.a34[j] = m43 * m43 * u2 * std::max(0.0, s34[j]);
            out.a33[j] = m33 * m33 * u2 * std::max(0.0, s33[j]);
            out.a32[j] = m32 * m32 * u2 * std::max(0.0, s32[j]);
        }
        out.g34 = w112_43 * std::max(0.0, H28.int_psi1(W34_3.data()));
        out.g33 = w112_33 * std::max(0.0, H28.int_psi1(W33_3.data()));
        eval_K3_full(H42, K3_IE_3, in.a4, in.a33, in.a23, in.g4, in.g33, in.h4, in.h33, 0, 0, W34_42);
        eval_K3_full(H42, K3_IE_3, in.a4, in.a33, in.a23, in.g4, in.g33, in.h4, in.h33, 1, 0, W33_42);
        std::vector<double> d34(W34_42.size()), d33(W33_42.size());
        for (size_t i = 0; i < W34_42.size(); ++i) { d34[i] = W34_42[i] - W34_rc_42[i]; d33[i] = W33_42[i] - W33_rc_42[i]; }
        double h34_rem = thigh_43 * inv_sqrt24 * H42.std_exact(d34.data());
        double h33_rem = thigh_33 * inv_sqrt24 * H42.std_exact(d33.data());
        out.h34 = std::max(sum_h34_p + h34_rem, thigh_43 * inv_sqrt24 * H42.std_exact(W34_42.data()));
        out.h33 = std::max(sum_h33_p + h33_rem, thigh_33 * inv_sqrt24 * H42.std_exact(W33_42.data()));

        double sp4[MAX_DM], dsp[MAX_DM], ps4 = 0.0, dps = 0.0;
        eval_k4_3slot(K4_3_IE2, in.a34, in.g34, in.h34, sp4, dps);
        eval_k4_3slot(K4_3_IE3, in.a34, in.g34, in.h34, dsp, ps4);
        for (int j = 0; j < dm1; ++j) out.a4[j] = m43 * m43 * u[j + 1] * u[j + 1] * std::max(0.0, sp4[j]);
        out.g4 = w112_43 * std::max(0.0, ps4);
        out.h4 = std::max(sum_h4_p, thigh_43 * inv_sqrt24 * eval_k4_std(in.a34, in.g34, in.h34));
        return out;
    };

    for (int it = 0; it < 50; ++it) {
        W6State nxt = w6_step(cur);
        double diff = std::max(std::abs(nxt.h4 - cur.h4), std::abs(nxt.h34 - cur.h34));
        for (int j = 0; j < dm1; ++j) diff = std::max({diff, std::abs(nxt.a4[j] - cur.a4[j]), std::abs(nxt.a34[j] - cur.a34[j])});
        cur = nxt;
        if (diff < 1e-11) break;
    }

    const double infl = 1.0 + 1e-7;
    for (int j = 0; j < dm1; ++j) {
        cur.a4[j] = cur.a4[j] * infl + 1e-12; cur.a34[j] = cur.a34[j] * infl + 1e-12;
        cur.a33[j] = cur.a33[j] * infl + 1e-12; cur.a32[j] = cur.a32[j] * infl + 1e-12;
        cur.a23[j] = cur.a23[j] * infl + 1e-12; cur.a22[j] = cur.a22[j] * infl + 1e-12;
    }
    cur.g4 = cur.g4 * infl + 1e-12; cur.g34 = cur.g34 * infl + 1e-12; cur.g33 = cur.g33 * infl + 1e-12;
    cur.h4 = cur.h4 * infl + 1e-12; cur.h34 = cur.h34 * infl + 1e-12; cur.h33 = cur.h33 * infl + 1e-12;

    W6State chk = w6_step(cur);
    bool kt_ok = (chk.g4 <= cur.g4) && (chk.g34 <= cur.g34) && (chk.g33 <= cur.g33) &&
                 (chk.h4 <= cur.h4) && (chk.h34 <= cur.h34) && (chk.h33 <= cur.h33);
    for (int j = 0; j < dm1 && kt_ok; ++j) {
        if (chk.a4[j] > cur.a4[j] || chk.a34[j] > cur.a34[j] || chk.a33[j] > cur.a33[j] ||
            chk.a32[j] > cur.a32[j] || chk.a23[j] > cur.a23[j] || chk.a22[j] > cur.a22[j]) kt_ok = false;
    }
    res_out->kt_verified = kt_ok ? 1 : 0;
    for (int j = 0; j < dm1; ++j) {
        res_out->kt_a4[j] = cur.a4[j]; res_out->kt_a34[j] = cur.a34[j]; res_out->kt_a33[j] = cur.a33[j];
        res_out->kt_a32[j] = cur.a32[j]; res_out->kt_a23[j] = cur.a23[j]; res_out->kt_a22[j] = cur.a22[j];
    }
    res_out->kt_g4 = cur.g4; res_out->kt_g34 = cur.g34; res_out->kt_g33 = cur.g33;
    res_out->kt_h4 = cur.h4; res_out->kt_h34 = cur.h34; res_out->kt_h33 = cur.h33;

    // 10B. Canonical BFS Zero-Root-Chord / Zero-First-Child-Chord / 2-Source Edge-Pin (bfs_mode >= 1)
    // Computes 1-step noA (add_A = false at top vertex, generic withA children) tables for full, rc, and biv!
    W6State cur_noA{};
    double W_noA_full_spins[6][MAX_DM] = {{0}};
    double W_noA_rec_spins[6][DZ + 1][MAX_DM] = {{{0}}};
    double W_noA_biv_spins[6][DZ + 1][DE + 1][MAX_DM] = {{{{0}}}};
    double a2_3_n[DZ + 1][MAX_DM] = {{0}}, a2_2_n[DZ + 1][MAX_DM] = {{0}};
    double a3_4_n[DZ + 1][MAX_DM] = {{0}}, a3_3_n[DZ + 1][MAX_DM] = {{0}}, a3_2_n[DZ + 1][MAX_DM] = {{0}};
    double a4_n_p[DZ + 1][MAX_DM] = {{0}};
    double g4_n_p[DZ + 1] = {0}, g34_n_p[DZ + 1] = {0}, g33_n_p[DZ + 1] = {0};
    double h4_n_p[DZ + 1] = {0}, h34_n_p[DZ + 1] = {0}, h33_n_p[DZ + 1] = {0};
    bool has_a23nb[DZ + 1][DE + 1] = {{false}}, has_a22nb[DZ + 1][DE + 1] = {{false}};
    bool has_a34nb[DZ + 1][DE + 1] = {{false}}, has_a33nb[DZ + 1][DE + 1] = {{false}};
    bool has_a32nb[DZ + 1][DE + 1] = {{false}}, has_a4nb[DZ + 1][DE + 1] = {{false}};
    double a2_3nb[DZ + 1][DE + 1][MAX_DM] = {{{0}}}, a2_2nb[DZ + 1][DE + 1][MAX_DM] = {{{0}}};
    double a3_4nb[DZ + 1][DE + 1][MAX_DM] = {{{0}}}, a3_3nb[DZ + 1][DE + 1][MAX_DM] = {{{0}}};
    double a3_2nb[DZ + 1][DE + 1][MAX_DM] = {{{0}}}, a4_nb[DZ + 1][DE + 1][MAX_DM] = {{{0}}};
    double g4_nb[DZ + 1][DE + 1] = {{0}}, g34_nb[DZ + 1][DE + 1] = {{0}}, g33_nb[DZ + 1][DE + 1] = {{0}};
    double h4_nb[DZ + 1][DE + 1] = {{0}}, h34_nb[DZ + 1][DE + 1] = {{0}}, h33_nb[DZ + 1][DE + 1] = {{0}};
    double ps4_3f_noA = 0.0, std4_noA_ub = 0.0, std34_noA_ex = 0.0, std33_noA_ex = 0.0;
    std::vector<double> W34_3_noA_28, W33_3_noA_28;

    if (bfs_mode >= 1) {
        // (i) 1-step noA rc (k = 0..DZ) using generic *_p children
        std::vector<double> W34_n_rc_42(48u * 48u * 48u, 0.0), W33_n_rc_42(48u * 48u * 48u, 0.0);
        for (int k = 0; k <= DZ; ++k) {
            auto mk_s1_noA = [&](const double av[][MAX_DM]) {
                std::vector<std::vector<double>> P(k + 1, std::vector<double>(32, 0.0));
                for (int a = 0; a < 32; ++a) P[0][a] = 1.0;
                for (int i = 1; i <= k; ++i) H28.eval_1d_spin(av[i], P[i].data());
                return P;
            };
            auto s32n = mk_s1_noA(a3_2), s22n = mk_s1_noA(a2_2);
            auto p23 = poly1_mul(poly1_mul(s32n, s22n, k), s22n, k)[k];
            auto p22 = poly1_mul(poly1_mul(s32n, s32n, k), s22n, k)[k];
            for (int j = 0; j < dm1; ++j) {
                double v23 = 0.0, v22 = 0.0;
                for (int a = 0; a < 32; ++a) {
                    double cw = H28.ch[(j + 1) * 32 + a] * H28.wt1[a] * W_K2_g[a];
                    v23 += cw * p23[a]; v22 += cw * p22[a];
                }
                W_noA_rec_spins[4][k][j] = v23;
                W_noA_rec_spins[5][k][j] = v22;
            }
            k3_rc_mode(H28, K3_IE_2, 0, k, false, 0, W34_2, false);
            k3_rc_mode(H28, K3_IE_2, 1, k, false, 0, W33_2, false);
            k3_rc_mode(H28, K3_IE_2, 2, k, false, 0, W32_2, false);
            k3_rc_mode(H28, K3_IE_3, 0, k, false, 0, W34_3, false);
            k3_rc_mode(H28, K3_IE_3, 1, k, false, 0, W33_3, false);
            H28.int_spins_e5(W34_2.data(), W_noA_rec_spins[1][k]);
            H28.int_spins_e5(W33_2.data(), W_noA_rec_spins[2][k]);
            H28.int_spins_e5(W32_2.data(), W_noA_rec_spins[3][k]);

            auto k4_rc_noA = [&](const std::vector<K4Pack3> &packs, double *sp_out, double &ps_out) {
                for (int s = 0; s < dm1; ++s) sp_out[s] = 0.0;
                ps_out = 0.0;
                for (const auto &pk : packs) {
                    double vs[3][DZ + 1][6];
                    for (int m = 1; m <= 3; ++m)
                        for (int i = 0; i <= k; ++i)
                            slot_v7(pk.em_mask, pk.tm_mask, m, i == 0 ? 1.0 : 0.0,
                                    i == 0 ? nullptr : a3_4[i], i == 0 ? 0.0 : g34_p[i],
                                    i == 0 ? 0.0 : h34_p[i], false, vs[m - 1][i]);
                    for (int i1 = 0; i1 <= k; ++i1)
                        for (int i2 = 0; i2 <= k - i1; ++i2) {
                            int i3 = k - i1 - i2;
                            double w123[216];
                            for (int a = 0; a < 6; ++a)
                                for (int b = 0; b < 6; ++b) {
                                    double pab = vs[0][i1][a] * vs[1][i2][b];
                                    for (int c = 0; c < 6; ++c) w123[(a * 6 + b) * 6 + c] = pab * vs[2][i3][c];
                                }
                            for (int s = 0; s < dm1; ++s) {
                                const double *T = pk.T_sp.data() + s * 216;
                                double acc = 0.0;
                                for (int c = 0; c < 216; ++c) acc += T[c] * w123[c];
                                sp_out[s] += pk.coeff * acc;
                            }
                            double pacc = 0.0;
                            for (int c = 0; c < 216; ++c) pacc += pk.T_ps[c] * w123[c];
                            ps_out += pk.coeff * pacc;
                        }
                }
            };
            double sp4_n[MAX_DM], dsp_n[MAX_DM], ps4_n = 0.0, dps_n = 0.0;
            k4_rc_noA(K4_3_IE2, sp4_n, dps_n);
            k4_rc_noA(K4_3_IE3, dsp_n, ps4_n);
            for (int j = 0; j < dm1; ++j) W_noA_rec_spins[0][k][j] = sp4_n[j];

            if (k < DZ && bfs_mode >= 2) {
                for (int j = 0; j < dm1; ++j) {
                    double u2 = u[j + 1] * u[j + 1];
                    a2_3_n[k + 1][j] = m32 * m32 * u2 * std::max(0.0, W_noA_rec_spins[4][k][j]);
                    a2_2_n[k + 1][j] = m22 * m22 * u2 * std::max(0.0, W_noA_rec_spins[5][k][j]);
                    a3_4_n[k + 1][j] = m43 * m43 * u2 * std::max(0.0, W_noA_rec_spins[1][k][j]);
                    a3_3_n[k + 1][j] = m33 * m33 * u2 * std::max(0.0, W_noA_rec_spins[2][k][j]);
                    a3_2_n[k + 1][j] = m32 * m32 * u2 * std::max(0.0, W_noA_rec_spins[3][k][j]);
                    a4_n_p[k + 1][j] = m43 * m43 * u2 * std::max(0.0, sp4_n[j]);
                }
                g34_n_p[k + 1] = w112_43 * std::max(0.0, H28.int_psi1(W34_3.data()));
                g33_n_p[k + 1] = w112_33 * std::max(0.0, H28.int_psi1(W33_3.data()));
                k3_rc_mode(H42, K3_IE_3, 0, k, false, 0, W34_42, false);
                k3_rc_mode(H42, K3_IE_3, 1, k, false, 0, W33_42, false);
                for (size_t i = 0; i < W34_42.size(); ++i) { W34_n_rc_42[i] += W34_42[i]; W33_n_rc_42[i] += W33_42[i]; }
                h34_n_p[k + 1] = thigh_43 * inv_sqrt24 * H42.std_exact(W34_42.data());
                h33_n_p[k + 1] = thigh_33 * inv_sqrt24 * H42.std_exact(W33_42.data());
                g4_n_p[k + 1] = w112_43 * std::max(0.0, ps4_n);
                double l2_4k = 0.0;
                for (const auto &pk : K4_3_IE3) {
                    if (use_exact_k4_std >= 2 && pk.em_mask == EM_ALL) {
                        double vlist[DZ + 1][6];
                        for (int i = 0; i <= k; ++i)
                            slot_v7(pk.em_mask, pk.tm_mask, 1, i == 0 ? 1.0 : 0.0,
                                    i == 0 ? nullptr : a3_4[i], i == 0 ? 0.0 : g34_p[i],
                                    i == 0 ? 0.0 : h34_p[i], false, vlist[i]);
                        double sk_ex = 0.0;
                        for (int i1 = 0; i1 <= k; ++i1)
                            for (int i2 = i1; i2 <= k - i1; ++i2) {
                                int i3 = k - i1 - i2;
                                if (i3 < i2) continue;
                                double mult = (i1 == i2 && i2 == i3) ? 1.0 : ((i1 == i2 || i2 == i3) ? 3.0 : 6.0);
                                sk_ex += mult * eval_k4_std_emall_3(vlist[i1], vlist[i2], vlist[i3]);
                            }
                        l2_4k += std::abs(pk.coeff) * sk_ex;
                        continue;
                    }
                    double lm[3][DZ + 1];
                    for (int m = 1; m <= 3; ++m) {
                        int esm[3]; int n = count_esm(pk.em_mask, m, esm); bool tok = (pk.tm_mask >> m) & 1;
                        for (int i = 0; i <= k; ++i) {
                            double v[6];
                            slot_v7(pk.em_mask, pk.tm_mask, m, i == 0 ? 1.0 : 0.0,
                                    i == 0 ? nullptr : a3_4[i], i == 0 ? 0.0 : g34_p[i],
                                    i == 0 ? 0.0 : h34_p[i], false, v);
                            lm[m - 1][i] = slot_linf(v, n, tok);
                        }
                    }
                    double sk = 0.0;
                    for (int i1 = 0; i1 <= k; ++i1)
                        for (int i2 = 0; i2 <= k - i1; ++i2)
                            sk += lm[0][i1] * lm[1][i2] * lm[2][k - i1 - i2];
                    double wn = (pk.em_mask == EM_ALL) ? W4_L2_all : W4_L2_345;
                    l2_4k += std::abs(pk.coeff) * wn * sk;
                }
                h4_n_p[k + 1] = thigh_43 * inv_sqrt24 * l2_4k;
            }
        }

        // (ii) 1-step noA biv (k = 0..DZ, ei = 0..DE) using generic *_b children
        auto slot_k2_biv_noA = [&](const bool has[][DE + 1], const double ab[][DE + 1][MAX_DM], int k_max) {
            std::vector<std::vector<std::vector<double>>> P(k_max + 1, std::vector<std::vector<double>>(DE + 1));
            P[0][0].assign(32, 1.0);
            for (int i = 1; i <= k_max; ++i)
                for (int ei = 0; ei <= DE; ++ei)
                    if (has[i][ei]) {
                        P[i][ei].resize(32);
                        H28.eval_1d_spin(ab[i][ei], P[i][ei].data());
                    }
            return P;
        };
        for (int k = 0; k <= DZ; ++k) {
            auto s32bn = slot_k2_biv_noA(has_a32b, a3_2b, k);
            auto s22bn = slot_k2_biv_noA(has_a22b, a2_2b, k);
            auto p23 = bpoly_mul(bpoly_mul(s32bn, s22bn, k), s22bn, k)[k];
            auto p22 = bpoly_mul(bpoly_mul(s32bn, s32bn, k), s22bn, k)[k];

            std::vector<std::vector<double>> W34_2b, W33_2b, W32_2b, W34_3b, W33_3b;
            k3_biv_mode(H28, K3_IE_2, 0, k, false, 0, W34_2b, nullptr, false);
            k3_biv_mode(H28, K3_IE_2, 1, k, false, 0, W33_2b, nullptr, false);
            k3_biv_mode(H28, K3_IE_2, 2, k, false, 0, W32_2b, nullptr, false);
            k3_biv_mode(H28, K3_IE_3, 0, k, false, 0, W34_3b, nullptr, false);
            k3_biv_mode(H28, K3_IE_3, 1, k, false, 0, W33_3b, nullptr, false);

            auto k4_biv_noA = [&](const std::vector<K4Pack3> &packs,
                                  double sp_out[DE + 1][MAX_DM], double ps_out[DE + 1]) {
                std::memset(sp_out, 0, (DE + 1) * MAX_DM * sizeof(double));
                std::memset(ps_out, 0, (DE + 1) * sizeof(double));
                for (const auto &pk : packs) {
                    bool has_v[3][DZ + 1][DE + 1] = {{{false}}};
                    double vs[3][DZ + 1][DE + 1][6];
                    for (int m = 1; m <= 3; ++m) {
                        has_v[m - 1][0][0] = true;
                        slot_v7(pk.em_mask, pk.tm_mask, m, 1.0, nullptr, 0.0, 0.0, false, vs[m - 1][0][0]);
                        for (int i = 1; i <= k; ++i)
                            for (int ei = 0; ei <= DE; ++ei)
                                if (has_a34b[i][ei] || g34_b[i][ei] != 0.0 || h34_b[i][ei] != 0.0) {
                                    has_v[m - 1][i][ei] = true;
                                    slot_v7(pk.em_mask, pk.tm_mask, m, 0.0,
                                            has_a34b[i][ei] ? a3_4b[i][ei] : nullptr,
                                            g34_b[i][ei], h34_b[i][ei], false, vs[m - 1][i][ei]);
                                }
                    }
                    bool has_p12[DZ + 1][DE + 1] = {{false}};
                    double P12[DZ + 1][DE + 1][36] = {{{0}}};
                    for (int i1 = 0; i1 <= k; ++i1)
                        for (int e1 = 0; e1 <= DE; ++e1) {
                            if (!has_v[0][i1][e1]) continue;
                            for (int i2 = 0; i2 <= k - i1; ++i2)
                                for (int e2 = 0; e2 <= DE - e1; ++e2) {
                                    if (!has_v[1][i2][e2]) continue;
                                    has_p12[i1 + i2][e1 + e2] = true;
                                    double *dst = P12[i1 + i2][e1 + e2];
                                    for (int a = 0; a < 6; ++a)
                                        for (int b = 0; b < 6; ++b)
                                            dst[a * 6 + b] += vs[0][i1][e1][a] * vs[1][i2][e2][b];
                                }
                        }
                    for (int s12 = 0; s12 <= k; ++s12) {
                        int i3 = k - s12;
                        for (int e12 = 0; e12 <= DE; ++e12) {
                            if (!has_p12[s12][e12]) continue;
                            const double *m12 = P12[s12][e12];
                            for (int e3 = 0; e3 <= DE - e12; ++e3) {
                                if (!has_v[2][i3][e3]) continue;
                                const double *v3 = vs[2][i3][e3];
                                double w123[216];
                                for (int ab = 0; ab < 36; ++ab)
                                    for (int c = 0; c < 6; ++c) w123[ab * 6 + c] = m12[ab] * v3[c];
                                for (int s = 0; s < dm1; ++s) {
                                    const double *T = pk.T_sp.data() + s * 216;
                                    double acc = 0.0;
                                    for (int c = 0; c < 216; ++c) acc += T[c] * w123[c];
                                    sp_out[e12 + e3][s] += pk.coeff * acc;
                                }
                                double pacc = 0.0;
                                for (int c = 0; c < 216; ++c) pacc += pk.T_ps[c] * w123[c];
                                ps_out[e12 + e3] += pk.coeff * pacc;
                            }
                        }
                    }
                }
            };
            double sp4_2bn[DE + 1][MAX_DM], dspbn[DE + 1][MAX_DM], ps4_3bn[DE + 1], dpsbn[DE + 1];
            k4_biv_noA(K4_3_IE2, sp4_2bn, dpsbn);
            k4_biv_noA(K4_3_IE3, dspbn, ps4_3bn);

            for (int ei = 0; ei <= DE; ++ei) {
                if (!p23[ei].empty()) {
                    for (int j = 0; j < dm1; ++j) {
                        double s = 0.0;
                        for (int a = 0; a < 32; ++a) s += H28.ch[(j + 1) * 32 + a] * H28.wt1[a] * W_K2_g[a] * p23[ei][a];
                        W_noA_biv_spins[4][k][ei][j] = s;
                    }
                }
                if (!p22[ei].empty()) {
                    for (int j = 0; j < dm1; ++j) {
                        double s = 0.0;
                        for (int a = 0; a < 32; ++a) s += H28.ch[(j + 1) * 32 + a] * H28.wt1[a] * W_K2_g[a] * p22[ei][a];
                        W_noA_biv_spins[5][k][ei][j] = s;
                    }
                }
                if (!W34_2b[ei].empty()) H28.int_spins_e5(W34_2b[ei].data(), W_noA_biv_spins[1][k][ei]);
                if (!W33_2b[ei].empty()) H28.int_spins_e5(W33_2b[ei].data(), W_noA_biv_spins[2][k][ei]);
                if (!W32_2b[ei].empty()) H28.int_spins_e5(W32_2b[ei].data(), W_noA_biv_spins[3][k][ei]);
                for (int j = 0; j < dm1; ++j) W_noA_biv_spins[0][k][ei][j] = sp4_2bn[ei][j];
            }

            if (k < DZ && bfs_mode >= 2) {
                std::vector<std::vector<double>> W34_3b_42, W33_3b_42;
                k3_biv_mode(H42, K3_IE_3, 0, k, false, 0, W34_3b_42, nullptr, false);
                k3_biv_mode(H42, K3_IE_3, 1, k, false, 0, W33_3b_42, nullptr, false);

                double l2_4b[DE + 1] = {0};
                for (const auto &pk : K4_3_IE3) {
                    if (use_exact_k4_std >= 2 && pk.em_mask == EM_ALL) {
                        struct BivSlot { int i, e; double v[6]; };
                        std::vector<BivSlot> slots;
                        BivSlot s0{0, 0, {0}};
                        slot_v7(pk.em_mask, pk.tm_mask, 1, 1.0, nullptr, 0.0, 0.0, false, s0.v);
                        slots.push_back(s0);
                        for (int i = 1; i <= k; ++i)
                            for (int ei = 0; ei <= DE; ++ei)
                                if (has_a34b[i][ei] || g34_b[i][ei] != 0.0 || h34_b[i][ei] != 0.0) {
                                    BivSlot sb{i, ei, {0}};
                                    slot_v7(pk.em_mask, pk.tm_mask, 1, 0.0,
                                            has_a34b[i][ei] ? a3_4b[i][ei] : nullptr,
                                            g34_b[i][ei], h34_b[i][ei], false, sb.v);
                                    slots.push_back(sb);
                                }
                        int ns = static_cast<int>(slots.size());
                        for (int a = 0; a < ns; ++a)
                            for (int b = a; b < ns; ++b) {
                                int i12 = slots[a].i + slots[b].i, e12 = slots[a].e + slots[b].e;
                                if (i12 > k || e12 > DE) continue;
                                for (int c = b; c < ns; ++c) {
                                    if (i12 + slots[c].i != k) continue;
                                    int et = e12 + slots[c].e;
                                    if (et > DE) continue;
                                    double mult = (a == b && b == c) ? 1.0 : ((a == b || b == c) ? 3.0 : 6.0);
                                    l2_4b[et] += std::abs(pk.coeff) * mult *
                                                 eval_k4_std_emall_3(slots[a].v, slots[b].v, slots[c].v);
                                }
                            }
                        continue;
                    }
                    double lm[3][DZ + 1][DE + 1] = {{{0}}};
                    for (int m = 1; m <= 3; ++m) {
                        int esm[3]; int n = count_esm(pk.em_mask, m, esm); bool tok = (pk.tm_mask >> m) & 1;
                        double v[6];
                        slot_v7(pk.em_mask, pk.tm_mask, m, 1.0, nullptr, 0.0, 0.0, false, v); lm[m - 1][0][0] = slot_linf(v, n, tok);
                        for (int i = 1; i <= k; ++i)
                            for (int ei = 0; ei <= DE; ++ei)
                                if (has_a34b[i][ei] || g34_b[i][ei] != 0.0 || h34_b[i][ei] != 0.0) {
                                    slot_v7(pk.em_mask, pk.tm_mask, m, 0.0,
                                            has_a34b[i][ei] ? a3_4b[i][ei] : nullptr,
                                            g34_b[i][ei], h34_b[i][ei], false, v);
                                    lm[m - 1][i][ei] = slot_linf(v, n, tok);
                                }
                    }
                    double P12l[DZ + 1][DE + 1] = {{0}};
                    for (int i1 = 0; i1 <= k; ++i1)
                        for (int e1 = 0; e1 <= DE; ++e1) {
                            if (lm[0][i1][e1] == 0.0) continue;
                            for (int i2 = 0; i2 <= k - i1; ++i2)
                                for (int e2 = 0; e2 <= DE - e1; ++e2)
                                    P12l[i1 + i2][e1 + e2] += lm[0][i1][e1] * lm[1][i2][e2];
                        }
                    double wn = (pk.em_mask == EM_ALL) ? W4_L2_all : W4_L2_345;
                    for (int s12 = 0; s12 <= k; ++s12) {
                        int i3 = k - s12;
                        for (int e12 = 0; e12 <= DE; ++e12) {
                            if (P12l[s12][e12] == 0.0) continue;
                            for (int e3 = 0; e3 <= DE - e12; ++e3)
                                if (lm[2][i3][e3] > 0.0) l2_4b[e12 + e3] += std::abs(pk.coeff) * wn * P12l[s12][e12] * lm[2][i3][e3];
                        }
                    }
                }
                for (int ei = 0; ei <= DE; ++ei) {
                    auto set_a = [&](bool cond, double *dst, const double *src, double mv) {
                        if (!cond) return false;
                        for (int j = 0; j < dm1; ++j) dst[j] = mv * mv * u[j + 1] * u[j + 1] * std::max(0.0, src[j]);
                        return true;
                    };
                    has_a23nb[k + 1][ei] = set_a(!p23[ei].empty(), a2_3nb[k + 1][ei], W_noA_biv_spins[4][k][ei], m32);
                    has_a22nb[k + 1][ei] = set_a(!p22[ei].empty(), a2_2nb[k + 1][ei], W_noA_biv_spins[5][k][ei], m22);
                    has_a34nb[k + 1][ei] = set_a(!W34_2b[ei].empty(), a3_4nb[k + 1][ei], W_noA_biv_spins[1][k][ei], m43);
                    has_a33nb[k + 1][ei] = set_a(!W33_2b[ei].empty(), a3_3nb[k + 1][ei], W_noA_biv_spins[2][k][ei], m33);
                    has_a32nb[k + 1][ei] = set_a(!W32_2b[ei].empty(), a3_2nb[k + 1][ei], W_noA_biv_spins[3][k][ei], m32);
                    if (!W34_3b[ei].empty()) g34_nb[k + 1][ei] = w112_43 * std::max(0.0, H28.int_psi1(W34_3b[ei].data()));
                    if (!W33_3b[ei].empty()) g33_nb[k + 1][ei] = w112_33 * std::max(0.0, H28.int_psi1(W33_3b[ei].data()));
                    if (!W34_3b_42[ei].empty()) h34_nb[k + 1][ei] = thigh_43 * inv_sqrt24 * H42.std_exact(W34_3b_42[ei].data());
                    if (!W33_3b_42[ei].empty()) h33_nb[k + 1][ei] = thigh_33 * inv_sqrt24 * H42.std_exact(W33_3b_42[ei].data());
                    bool any_sp4 = false;
                    for (int j = 0; j < dm1; ++j) if (sp4_2bn[ei][j] > 0.0) { any_sp4 = true; break; }
                    has_a4nb[k + 1][ei] = set_a(any_sp4, a4_nb[k + 1][ei], sp4_2bn[ei], m43);
                    if (ps4_3bn[ei] > 0.0) g4_nb[k + 1][ei] = w112_43 * ps4_3bn[ei];
                    if (l2_4b[ei] > 0.0) h4_nb[k + 1][ei] = thigh_43 * inv_sqrt24 * l2_4b[ei];
                }
            }
        }

        // (iii) 1-step noA full (from KT-verified cur)
        double dps_n = 0.0, dsp_n[MAX_DM];
        eval_k4_3slot(K4_3_IE2, cur.a34, cur.g34, cur.h34, W_noA_full_spins[0], dps_n, false);
        eval_k4_3slot(K4_3_IE3, cur.a34, cur.g34, cur.h34, dsp_n, ps4_3f_noA, false);
        eval_K3_full(H28, K3_IE_2, cur.a4, cur.a33, cur.a23, cur.g4, cur.g33, cur.h4, cur.h33, 0, 0, W34_2, false);
        eval_K3_full(H28, K3_IE_2, cur.a4, cur.a33, cur.a23, cur.g4, cur.g33, cur.h4, cur.h33, 1, 0, W33_2, false);
        eval_K3_full(H28, K3_IE_2, cur.a4, cur.a33, cur.a23, cur.g4, cur.g33, cur.h4, cur.h33, 2, 0, W32_2, false);
        H28.int_spins_e5(W34_2.data(), W_noA_full_spins[1]);
        H28.int_spins_e5(W33_2.data(), W_noA_full_spins[2]);
        H28.int_spins_e5(W32_2.data(), W_noA_full_spins[3]);
        double f32_tmp[32], f22_tmp[32];
        H28.eval_1d_spin(cur.a32, f32_tmp); H28.eval_1d_spin(cur.a22, f22_tmp);
        for (int j = 0; j < dm1; ++j) {
            double s23 = 0.0, s22 = 0.0;
            for (int a = 0; a < 32; ++a) {
                double s32 = 1.0 + f32_tmp[a], s22v = 1.0 + f22_tmp[a];
                double cw = H28.ch[(j + 1) * 32 + a] * H28.wt1[a] * W_K2_g[a];
                s23 += cw * s32 * s22v * s22v;
                s22 += cw * s32 * s32 * s22v;
            }
            W_noA_full_spins[4][j] = s23; W_noA_full_spins[5][j] = s22;
        }
        eval_K3_full(H28, K3_IE_3, cur.a4, cur.a33, cur.a23, cur.g4, cur.g33, cur.h4, cur.h33, 0, 0, W34_3_noA_28, false);
        eval_K3_full(H28, K3_IE_3, cur.a4, cur.a33, cur.a23, cur.g4, cur.g33, cur.h4, cur.h33, 1, 0, W33_3_noA_28, false);
        eval_K3_full(H42, K3_IE_3, cur.a4, cur.a33, cur.a23, cur.g4, cur.g33, cur.h4, cur.h33, 0, 0, W34_42, false);
        eval_K3_full(H42, K3_IE_3, cur.a4, cur.a33, cur.a23, cur.g4, cur.g33, cur.h4, cur.h33, 1, 0, W33_42, false);
        std4_noA_ub = eval_k4_std(cur.a34, cur.g34, cur.h34, false);
        std34_noA_ex = H42.std_exact(W34_42.data());
        std33_noA_ex = H42.std_exact(W33_42.data());

        if (bfs_mode >= 2) {
            for (int j = 0; j < dm1; ++j) {
                double u2 = u[j + 1] * u[j + 1];
                cur_noA.a4[j]  = m43 * m43 * u2 * std::max(0.0, W_noA_full_spins[0][j]);
                cur_noA.a34[j] = m43 * m43 * u2 * std::max(0.0, W_noA_full_spins[1][j]);
                cur_noA.a33[j] = m33 * m33 * u2 * std::max(0.0, W_noA_full_spins[2][j]);
                cur_noA.a32[j] = m32 * m32 * u2 * std::max(0.0, W_noA_full_spins[3][j]);
                cur_noA.a23[j] = m32 * m32 * u2 * std::max(0.0, W_noA_full_spins[4][j]);
                cur_noA.a22[j] = m22 * m22 * u2 * std::max(0.0, W_noA_full_spins[5][j]);
            }
            cur_noA.g4  = w112_43 * std::max(0.0, ps4_3f_noA);
            cur_noA.g34 = w112_43 * std::max(0.0, H28.int_psi1(W34_3_noA_28.data()));
            cur_noA.g33 = w112_33 * std::max(0.0, H28.int_psi1(W33_3_noA_28.data()));
            double sum_h4_n = 0.0, sum_h34_n = 0.0, sum_h33_n = 0.0;
            for (int i = 0; i <= DZ; ++i) { sum_h4_n += h4_n_p[i]; sum_h34_n += h34_n_p[i]; sum_h33_n += h33_n_p[i]; }
            std::vector<double> d34n(W34_42.size()), d33n(W33_42.size());
            for (size_t i = 0; i < W34_42.size(); ++i) { d34n[i] = W34_42[i] - W34_n_rc_42[i]; d33n[i] = W33_42[i] - W33_n_rc_42[i]; }
            cur_noA.h34 = std::max(sum_h34_n + thigh_43 * inv_sqrt24 * H42.std_exact(d34n.data()),
                                   thigh_43 * inv_sqrt24 * std34_noA_ex);
            cur_noA.h33 = std::max(sum_h33_n + thigh_33 * inv_sqrt24 * H42.std_exact(d33n.data()),
                                   thigh_33 * inv_sqrt24 * std33_noA_ex);
            cur_noA.h4  = std::max(sum_h4_n, thigh_43 * inv_sqrt24 * std4_noA_ub);
        }
    }

    // 11. CORE 5 & M_req
    auto eval_k4_root_full = [&](const std::vector<K4Pack4> &packs, std::vector<double> &tot) {
        if (packs.empty()) { tot.assign(1, 0.0); return; }
        int n_obs = packs[0].n_obs;
        tot.assign(n_obs, 0.0);
        auto add_case = [&](const K4Pack4 &pk, const double vs[4][6]) {
            double p01[36], p23[36];
            for (int a = 0; a < 6; ++a)
                for (int b = 0; b < 6; ++b) { p01[a * 6 + b] = vs[0][a] * vs[1][b]; p23[a * 6 + b] = vs[2][a] * vs[3][b]; }
            for (int oid = 0; oid < n_obs; ++oid) {
                const double *T = pk.T4.data() + static_cast<size_t>(oid) * 1296;
                double acc = 0.0;
                for (int ab = 0; ab < 36; ++ab) {
                    const double *Tr = T + ab * 36;
                    double s = 0.0;
                    for (int cd = 0; cd < 36; ++cd) s += Tr[cd] * p23[cd];
                    acc += p01[ab] * s;
                }
                tot[oid] += pk.coeff * acc;
            }
        };
        for (const auto &pk : packs) {
            if (bfs_mode < 2) {
                double vs[4][6];
                bool addA = (bfs_mode == 0);
                for (int m = 0; m < 4; ++m) slot_v7(pk.em_mask, pk.tm_mask, m, 1.0, cur.a34, cur.g34, cur.h34, addA, vs[m]);
                add_case(pk, vs);
            } else {
                // Canonical BFS partition by first active slot mstar in {-1, 0, 1, 2, 3}
                double vs[4][6];
                for (int mstar = -1; mstar < 4; ++mstar) {
                    for (int m = 0; m < 4; ++m) {
                        if (mstar < 0 || m < mstar) slot_v7(pk.em_mask, pk.tm_mask, m, 1.0, nullptr, 0.0, 0.0, false, vs[m]);
                        else if (m == mstar) slot_v7(pk.em_mask, pk.tm_mask, m, 0.0, cur_noA.a34, cur_noA.g34, cur_noA.h34, false, vs[m]);
                        else slot_v7(pk.em_mask, pk.tm_mask, m, 1.0, cur.a34, cur.g34, cur.h34, false, vs[m]);
                    }
                    add_case(pk, vs);
                }
            }
        }
    };

    // Re-evaluate rc and biv root observables when bfs_mode >= 1!
    if (bfs_mode >= 1) {
        auto eval_k4_root_rc_bfs = [&](const std::vector<K4Pack4> &packs, std::vector<double> &tot) {
            if (packs.empty()) { tot.assign(1, 0.0); return; }
            int n_obs = packs[0].n_obs;
            tot.assign(n_obs, 0.0);
            auto add_rc = [&](const K4Pack4 &pk, const double vs[4][DZ + 1][6]) {
                double P01[DZ + 1][36] = {{0}}, P23[DZ + 1][36] = {{0}};
                for (int i = 0; i <= DZ; ++i)
                    for (int j = 0; j <= DZ - i; ++j)
                        for (int a = 0; a < 6; ++a)
                            for (int b = 0; b < 6; ++b) {
                                P01[i + j][a * 6 + b] += vs[0][i][a] * vs[1][j][b];
                                P23[i + j][a * 6 + b] += vs[2][i][a] * vs[3][j][b];
                            }
                for (int s01 = 0; s01 <= DZ; ++s01) {
                    double m23[36] = {0};
                    for (int s23 = 0; s23 <= DZ - s01; ++s23)
                        for (int c = 0; c < 36; ++c) m23[c] += P23[s23][c];
                    for (int oid = 0; oid < n_obs; ++oid) {
                        const double *T = pk.T4.data() + static_cast<size_t>(oid) * 1296;
                        double acc = 0.0;
                        for (int ab = 0; ab < 36; ++ab) {
                            double p = P01[s01][ab];
                            if (p == 0.0) continue;
                            const double *Tr = T + ab * 36;
                            double s = 0.0;
                            for (int cd = 0; cd < 36; ++cd) s += Tr[cd] * m23[cd];
                            acc += p * s;
                        }
                        tot[oid] += pk.coeff * acc;
                    }
                }
            };
            for (const auto &pk : packs) {
                if (bfs_mode == 1) {
                    double vs[4][DZ + 1][6];
                    for (int m = 0; m < 4; ++m)
                        for (int i = 0; i <= DZ; ++i)
                            slot_v7(pk.em_mask, pk.tm_mask, m, i == 0 ? 1.0 : 0.0,
                                    i == 0 ? nullptr : a3_4[i], i == 0 ? 0.0 : g34_p[i],
                                    i == 0 ? 0.0 : h34_p[i], false, vs[m][i]);
                    add_rc(pk, vs);
                } else {
                    for (int mstar = -1; mstar < 4; ++mstar) {
                        double vs[4][DZ + 1][6] = {{{0}}};
                        for (int m = 0; m < 4; ++m) {
                            if (mstar < 0 || m < mstar) {
                                slot_v7(pk.em_mask, pk.tm_mask, m, 1.0, nullptr, 0.0, 0.0, false, vs[m][0]);
                            } else if (m == mstar) {
                                for (int i = 1; i <= DZ; ++i)
                                    slot_v7(pk.em_mask, pk.tm_mask, m, 0.0, a3_4_n[i], g34_n_p[i], h34_n_p[i], false, vs[m][i]);
                            } else {
                                slot_v7(pk.em_mask, pk.tm_mask, m, 1.0, nullptr, 0.0, 0.0, false, vs[m][0]);
                                for (int i = 1; i <= DZ; ++i)
                                    slot_v7(pk.em_mask, pk.tm_mask, m, 0.0, a3_4[i], g34_p[i], h34_p[i], false, vs[m][i]);
                            }
                        }
                        add_rc(pk, vs);
                    }
                }
            }
        };

        auto eval_k4_root_biv_bfs = [&](const std::vector<K4Pack4> &packs, std::vector<double> &tot) {
            if (packs.empty()) { tot.assign(1, 0.0); return; }
            int n_obs = packs[0].n_obs;
            tot.assign(n_obs, 0.0);
            auto add_biv = [&](const K4Pack4 &pk, const bool has_v[4][DZ + 1][DE + 1], const double vs[4][DZ + 1][DE + 1][6]) {
                bool has01[DZ + 1][DE + 1] = {{false}}, has23[DZ + 1][DE + 1] = {{false}};
                double P01[DZ + 1][DE + 1][36] = {{{0}}}, P23[DZ + 1][DE + 1][36] = {{{0}}};
                for (int i = 0; i <= DZ; ++i)
                    for (int e1 = 0; e1 <= DE; ++e1) {
                        if (!has_v[0][i][e1] && !has_v[2][i][e1]) continue;
                        for (int j = 0; j <= DZ - i; ++j)
                            for (int e2 = 0; e2 <= DE - e1; ++e2) {
                                if (has_v[0][i][e1] && has_v[1][j][e2]) {
                                    has01[i + j][e1 + e2] = true;
                                    double *dst = P01[i + j][e1 + e2];
                                    for (int a = 0; a < 6; ++a)
                                        for (int b = 0; b < 6; ++b) dst[a * 6 + b] += vs[0][i][e1][a] * vs[1][j][e2][b];
                                }
                                if (has_v[2][i][e1] && has_v[3][j][e2]) {
                                    has23[i + j][e1 + e2] = true;
                                    double *dst = P23[i + j][e1 + e2];
                                    for (int a = 0; a < 6; ++a)
                                        for (int b = 0; b < 6; ++b) dst[a * 6 + b] += vs[2][i][e1][a] * vs[3][j][e2][b];
                                }
                            }
                    }
                for (int s01 = 0; s01 <= DZ; ++s01)
                    for (int e01 = 0; e01 <= DE; ++e01) {
                        if (!has01[s01][e01]) continue;
                        double m23[36] = {0};
                        bool any23 = false;
                        for (int s23 = 0; s23 <= DZ - s01; ++s23) {
                            int me = max_eta[s01 + s23] - e01;
                            if (me < 0) continue;
                            for (int e23 = 0; e23 <= std::min(DE, me); ++e23)
                                if (has23[s23][e23]) {
                                    for (int c = 0; c < 36; ++c) m23[c] += P23[s23][e23][c];
                                    any23 = true;
                                }
                        }
                        if (!any23) continue;
                        for (int oid = 0; oid < n_obs; ++oid) {
                            const double *T = pk.T4.data() + static_cast<size_t>(oid) * 1296;
                            double acc = 0.0;
                            for (int ab = 0; ab < 36; ++ab) {
                                double p = P01[s01][e01][ab];
                                if (p == 0.0) continue;
                                const double *Tr = T + ab * 36;
                                double s = 0.0;
                                for (int cd = 0; cd < 36; ++cd) s += Tr[cd] * m23[cd];
                                acc += p * s;
                            }
                            tot[oid] += pk.coeff * acc;
                        }
                    }
            };
            for (const auto &pk : packs) {
                if (bfs_mode == 1) {
                    bool has_v[4][DZ + 1][DE + 1] = {{{false}}};
                    double vs[4][DZ + 1][DE + 1][6];
                    for (int m = 0; m < 4; ++m) {
                        has_v[m][0][0] = true; slot_v7(pk.em_mask, pk.tm_mask, m, 1.0, nullptr, 0.0, 0.0, false, vs[m][0][0]);
                        for (int i = 1; i <= DZ; ++i)
                            for (int ei = 0; ei <= DE; ++ei)
                                if (has_a34b[i][ei] || g34_b[i][ei] != 0.0 || h34_b[i][ei] != 0.0) {
                                    has_v[m][i][ei] = true;
                                    slot_v7(pk.em_mask, pk.tm_mask, m, 0.0,
                                            has_a34b[i][ei] ? a3_4b[i][ei] : nullptr,
                                            g34_b[i][ei], h34_b[i][ei], false, vs[m][i][ei]);
                                }
                    }
                    add_biv(pk, has_v, vs);
                } else {
                    for (int mstar = -1; mstar < 4; ++mstar) {
                        bool has_v[4][DZ + 1][DE + 1] = {{{false}}};
                        double vs[4][DZ + 1][DE + 1][6];
                        for (int m = 0; m < 4; ++m) {
                            if (mstar < 0 || m < mstar) {
                                has_v[m][0][0] = true; slot_v7(pk.em_mask, pk.tm_mask, m, 1.0, nullptr, 0.0, 0.0, false, vs[m][0][0]);
                            } else if (m == mstar) {
                                for (int i = 1; i <= DZ; ++i)
                                    for (int ei = 0; ei <= DE; ++ei)
                                        if (has_a34nb[i][ei] || g34_nb[i][ei] != 0.0 || h34_nb[i][ei] != 0.0) {
                                            has_v[m][i][ei] = true;
                                            slot_v7(pk.em_mask, pk.tm_mask, m, 0.0,
                                                    has_a34nb[i][ei] ? a3_4nb[i][ei] : nullptr,
                                                    g34_nb[i][ei], h34_nb[i][ei], false, vs[m][i][ei]);
                                        }
                            } else {
                                has_v[m][0][0] = true; slot_v7(pk.em_mask, pk.tm_mask, m, 1.0, nullptr, 0.0, 0.0, false, vs[m][0][0]);
                                for (int i = 1; i <= DZ; ++i)
                                    for (int ei = 0; ei <= DE; ++ei)
                                        if (has_a34b[i][ei] || g34_b[i][ei] != 0.0 || h34_b[i][ei] != 0.0) {
                                            has_v[m][i][ei] = true;
                                            slot_v7(pk.em_mask, pk.tm_mask, m, 0.0,
                                                    has_a34b[i][ei] ? a3_4b[i][ei] : nullptr,
                                                    g34_b[i][ei], h34_b[i][ei], false, vs[m][i][ei]);
                                        }
                            }
                        }
                        add_biv(pk, has_v, vs);
                    }
                }
            }
        };

        eval_k4_root_rc_bfs(K4_RD1, rc_k4d1);
        eval_k4_root_rc_bfs(K4_RD3, rc_k4d3);
        eval_k4_root_rc_bfs(K4_D2O, rc_k4d2o);
        eval_k4_root_rc_bfs(K4_D4C, rc_k4d4c);
        eval_k4_root_biv_bfs(K4_RD1, biv_k4d1);
        eval_k4_root_biv_bfs(K4_RD3, biv_k4d3);
        eval_k4_root_biv_bfs(K4_D2O, biv_k4d2o);
        eval_k4_root_biv_bfs(K4_D4C, biv_k4d4c);

        // K3 root rc & biv under bfs_mode 1 or 2
        auto k3_root_rc_bfs = [&](const std::vector<K3Spec> &specs, uint8_t inc_mask, std::vector<double> &out_g) {
            if (bfs_mode == 1) {
                k3_rc_mode(H28, specs, 3, DZ, true, inc_mask, out_g, false);
                return;
            }
            const int M = H28.M;
            const size_t M3 = static_cast<size_t>(M) * M * M;
            out_g.assign(M3, 0.0);
            for (const auto &sp : specs) {
                const uint8_t em = sp.em;
                const bool tok = sp.tok;
                const bool e0 = (em & 1) != 0, e1 = (em & 2) != 0, e2 = (em & 4) != 0;
                std::vector<double> Wb(M3, 1.0);
                for (int a = 0; a < M; ++a)
                    for (int b = 0; b < M; ++b) {
                        size_t off = (static_cast<size_t>(a) * M + b) * M;
                        for (int cc = 0; cc < M; ++cc) {
                            double wv = 1.0;
                            if (e0 && !(inc_mask & 1)) wv *= H28.w3_1d[a];
                            if (e1 && !(inc_mask & 2)) wv *= H28.w3_1d[b];
                            if (e2 && !(inc_mask & 4)) wv *= H28.w3_1d[cc];
                            Wb[off + cc] = wv;
                        }
                    }
                auto mk_p1 = [&](bool add1, const double av[][MAX_DM], const double *gv, const double *hv) {
                    std::vector<std::vector<double>> P(DZ + 1);
                    if (add1) P[0].assign(M3, 1.0);
                    double f1d[48];
                    for (int d = 1; d <= DZ; ++d) {
                        H28.eval_1d_spin(av[d], f1d);
                        P[d].resize(M3);
                        for (int a = 0; a < M; ++a)
                            for (int b = 0; b < M; ++b) {
                                double fab = (e0 ? f1d[a] : 0.0) + (e1 ? f1d[b] : 0.0);
                                size_t off = (static_cast<size_t>(a) * M + b) * M;
                                for (int cc = 0; cc < M; ++cc)
                                    P[d][off + cc] = fab + (e2 ? f1d[cc] : 0.0) + (tok ? (gv[d] * H28.psi_s[off + cc] + hv[d]) : 0.0);
                            }
                    }
                    return P;
                };
                auto mk_pe1 = [&](int e, bool add1, const double av[][MAX_DM]) {
                    std::vector<std::vector<double>> P(DZ + 1);
                    if (add1) P[0].assign(M3, 1.0);
                    double f1d[48];
                    for (int d = 1; d <= DZ; ++d) {
                        H28.eval_1d_spin(av[d], f1d);
                        P[d].resize(M3);
                        for (int a = 0; a < M; ++a)
                            for (int b = 0; b < M; ++b) {
                                size_t off = (static_cast<size_t>(a) * M + b) * M;
                                for (int cc = 0; cc < M; ++cc) {
                                    int idx = (e == 0) ? a : (e == 1 ? b : cc);
                                    P[d][off + cc] = f1d[idx];
                                }
                            }
                    }
                    return P;
                };
                auto F4_n = mk_p1(false, a4_n_p, g4_n_p, h4_n_p);
                auto One_F3 = mk_p1(true, a3_3, g33_p, h33_p);
                auto F3_n = mk_p1(false, a3_3_n, g33_n_p, h33_n_p);
                std::vector<int> e2s;
                for (int e = 0; e < 3; ++e) if ((em >> e) & 1) e2s.push_back(e);
                std::vector<std::vector<std::vector<double>>> One_F23(e2s.size()), F23_n(e2s.size());
                for (size_t i = 0; i < e2s.size(); ++i) {
                    One_F23[i] = mk_pe1(e2s[i], true, a2_3);
                    F23_n[i] = mk_pe1(e2s[i], false, a2_3_n);
                }
                auto P2_all = One_F23[0];
                for (size_t i = 1; i < e2s.size(); ++i) P2_all = poly1_mul(P2_all, One_F23[i], DZ);
                auto P2_m2 = std::vector<std::vector<double>>(DZ + 1);
                P2_m2[0].assign(M3, 1.0);
                for (size_t idx = 0; idx < e2s.size(); ++idx) {
                    auto term = F23_n[idx];
                    for (size_t j = idx + 1; j < e2s.size(); ++j) term = poly1_mul(term, One_F23[j], DZ);
                    for (int d = 0; d <= DZ; ++d) {
                        if (term[d].empty()) continue;
                        if (P2_m2[d].empty()) P2_m2[d].assign(M3, 0.0);
                        for (size_t i = 0; i < M3; ++i) P2_m2[d][i] += term[d][i];
                    }
                }
                auto T1 = poly1_mul(poly1_mul(F4_n, One_F3, DZ), P2_all, DZ);
                auto T2 = poly1_mul(F3_n, P2_all, DZ);
                for (int d = 0; d <= DZ; ++d) {
                    if (!T1[d].empty()) for (size_t i = 0; i < M3; ++i) out_g[i] += sp.c * Wb[i] * T1[d][i];
                    if (!T2[d].empty()) for (size_t i = 0; i < M3; ++i) out_g[i] += sp.c * Wb[i] * T2[d][i];
                    if (!P2_m2[d].empty()) for (size_t i = 0; i < M3; ++i) out_g[i] += sp.c * Wb[i] * P2_m2[d][i];
                }
            }
        };

        auto k3_root_biv_bfs = [&](const std::vector<K3Spec> &specs, uint8_t inc_mask, std::vector<double> &out_g) {
            if (bfs_mode == 1) {
                std::vector<std::vector<double>> dum;
                k3_biv_mode(H28, specs, 3, DZ, true, inc_mask, dum, &out_g, false);
                return;
            }
            const int M = H28.M;
            const size_t M3 = static_cast<size_t>(M) * M * M;
            out_g.assign(M3, 0.0);
            for (const auto &sp : specs) {
                const uint8_t em = sp.em;
                const bool tok = sp.tok;
                const bool e0 = (em & 1) != 0, e1 = (em & 2) != 0, e2 = (em & 4) != 0;
                std::vector<double> Wb(M3, 1.0);
                for (int a = 0; a < M; ++a)
                    for (int b = 0; b < M; ++b) {
                        size_t off = (static_cast<size_t>(a) * M + b) * M;
                        for (int cc = 0; cc < M; ++cc) {
                            double wv = 1.0;
                            if (e0 && !(inc_mask & 1)) wv *= H28.w3_1d[a];
                            if (e1 && !(inc_mask & 2)) wv *= H28.w3_1d[b];
                            if (e2 && !(inc_mask & 4)) wv *= H28.w3_1d[cc];
                            Wb[off + cc] = wv;
                        }
                    }
                auto mk_pb = [&](bool add1, const bool has[][DE + 1], const double ab[][DE + 1][MAX_DM],
                                 const double gb[][DE + 1], const double hb[][DE + 1]) {
                    std::vector<std::vector<std::vector<double>>> P(DZ + 1, std::vector<std::vector<double>>(DE + 1));
                    if (add1) P[0][0].assign(M3, 1.0);
                    double f1d[48];
                    for (int i = 1; i <= DZ; ++i)
                        for (int ei = 0; ei <= DE; ++ei) {
                            bool ha = has[i][ei], ht = tok && (gb[i][ei] != 0.0 || hb[i][ei] != 0.0);
                            if (!ha && !ht) continue;
                            if (ha) H28.eval_1d_spin(ab[i][ei], f1d);
                            P[i][ei].resize(M3);
                            for (int a = 0; a < M; ++a)
                                for (int b = 0; b < M; ++b) {
                                    double fab = ha ? ((e0 ? f1d[a] : 0.0) + (e1 ? f1d[b] : 0.0)) : 0.0;
                                    size_t off = (static_cast<size_t>(a) * M + b) * M;
                                    for (int cc = 0; cc < M; ++cc) {
                                        double v = ha ? (fab + (e2 ? f1d[cc] : 0.0)) : 0.0;
                                        if (ht) v += gb[i][ei] * H28.psi_s[off + cc] + hb[i][ei];
                                        P[i][ei][off + cc] = v;
                                    }
                                }
                        }
                    return P;
                };
                auto mk_peb = [&](int e, bool add1, const bool has[][DE + 1], const double ab[][DE + 1][MAX_DM]) {
                    std::vector<std::vector<std::vector<double>>> P(DZ + 1, std::vector<std::vector<double>>(DE + 1));
                    if (add1) P[0][0].assign(M3, 1.0);
                    double f1d[48];
                    for (int i = 1; i <= DZ; ++i)
                        for (int ei = 0; ei <= DE; ++ei) {
                            if (!has[i][ei]) continue;
                            H28.eval_1d_spin(ab[i][ei], f1d);
                            P[i][ei].resize(M3);
                            for (int a = 0; a < M; ++a)
                                for (int b = 0; b < M; ++b) {
                                    size_t off = (static_cast<size_t>(a) * M + b) * M;
                                    for (int cc = 0; cc < M; ++cc) {
                                        int idx = (e == 0) ? a : (e == 1 ? b : cc);
                                        P[i][ei][off + cc] = f1d[idx];
                                    }
                                }
                        }
                    return P;
                };
                auto F4_n = mk_pb(false, has_a4nb, a4_nb, g4_nb, h4_nb);
                auto One_F3 = mk_pb(true, has_a33b, a3_3b, g33_b, h33_b);
                auto F3_n = mk_pb(false, has_a33nb, a3_3nb, g33_nb, h33_nb);
                std::vector<int> e2s;
                for (int e = 0; e < 3; ++e) if ((em >> e) & 1) e2s.push_back(e);
                std::vector<std::vector<std::vector<std::vector<double>>>> One_F23(e2s.size()), F23_n(e2s.size());
                for (size_t i = 0; i < e2s.size(); ++i) {
                    One_F23[i] = mk_peb(e2s[i], true, has_a23b, a2_3b);
                    F23_n[i] = mk_peb(e2s[i], false, has_a23nb, a2_3nb);
                }
                auto P2_all = One_F23[0];
                for (size_t i = 1; i < e2s.size(); ++i) P2_all = bpoly_mul(P2_all, One_F23[i], DZ);
                std::vector<std::vector<std::vector<double>>> P2_m2(DZ + 1, std::vector<std::vector<double>>(DE + 1));
                P2_m2[0][0].assign(M3, 1.0);
                for (size_t idx = 0; idx < e2s.size(); ++idx) {
                    auto term = F23_n[idx];
                    for (size_t j = idx + 1; j < e2s.size(); ++j) term = bpoly_mul(term, One_F23[j], DZ);
                    for (int z = 0; z <= DZ; ++z)
                        for (int ei = 0; ei <= DE; ++ei) {
                            if (term[z][ei].empty()) continue;
                            if (P2_m2[z][ei].empty()) P2_m2[z][ei].assign(M3, 0.0);
                            for (size_t i = 0; i < M3; ++i) P2_m2[z][ei][i] += term[z][ei][i];
                        }
                }
                auto T1 = bpoly_mul(bpoly_mul(F4_n, One_F3, DZ), P2_all, DZ);
                auto T2 = bpoly_mul(F3_n, P2_all, DZ);
                for (int z = 0; z <= DZ; ++z)
                    for (int ei = 0; ei <= max_eta[z]; ++ei) {
                        if (!T1[z][ei].empty()) for (size_t i = 0; i < M3; ++i) out_g[i] += sp.c * Wb[i] * T1[z][ei][i];
                        if (!T2[z][ei].empty()) for (size_t i = 0; i < M3; ++i) out_g[i] += sp.c * Wb[i] * T2[z][ei][i];
                        if (!P2_m2[z][ei].empty()) for (size_t i = 0; i < M3; ++i) out_g[i] += sp.c * Wb[i] * P2_m2[z][ei][i];
                    }
            }
        };

        k3_root_rc_bfs(K3_RD1_IE, 1 << 0, rc_k3d1_g);
        k3_root_rc_bfs(K3_RD3_IE, (1 << 0) | (1 << 1), rc_k3d2_g);
        k3_root_rc_bfs(K3_RD3_IE, 7, rc_k3d3_g);
        k3_root_biv_bfs(K3_RD1_IE, 1 << 0, biv_k3d1_g);
        k3_root_biv_bfs(K3_RD3_IE, (1 << 0) | (1 << 1), biv_k3d2_g);
        k3_root_biv_bfs(K3_RD3_IE, 7, biv_k3d3_g);

        // K2 root rc & biv under bfs_mode 1 or 2
        rc_k2_g.assign(32, 0.0);
        biv_k2_g.assign(32, 0.0);
        if (bfs_mode == 1) {
            auto mk_s = [&](const double av[][MAX_DM]) {
                std::vector<std::vector<double>> P(DZ + 1, std::vector<double>(32, 0.0));
                for (int a = 0; a < 32; ++a) P[0][a] = 1.0;
                for (int i = 1; i <= DZ; ++i) H28.eval_1d_spin(av[i], P[i].data());
                return P;
            };
            auto s32 = mk_s(a3_2), s22 = mk_s(a2_2);
            auto pr = poly1_mul(poly1_mul(s32, s32, DZ), poly1_mul(s22, s22, DZ), DZ);
            for (int z = 0; z <= DZ; ++z)
                if (!pr[z].empty()) for (int a = 0; a < 32; ++a) rc_k2_g[a] += F2 * pr[z][a];
            auto mk_sb = [&](const bool has[][DE + 1], const double ab[][DE + 1][MAX_DM]) {
                std::vector<std::vector<std::vector<double>>> P(DZ + 1, std::vector<std::vector<double>>(DE + 1));
                P[0][0].assign(32, 1.0);
                for (int i = 1; i <= DZ; ++i)
                    for (int ei = 0; ei <= DE; ++ei)
                        if (has[i][ei]) { P[i][ei].resize(32); H28.eval_1d_spin(ab[i][ei], P[i][ei].data()); }
                return P;
            };
            auto s32b = mk_sb(has_a32b, a3_2b), s22b = mk_sb(has_a22b, a2_2b);
            auto p2r = bpoly_mul(bpoly_mul(s32b, s32b, DZ), bpoly_mul(s22b, s22b, DZ), DZ);
            for (int z = 0; z <= DZ; ++z)
                for (int ei = 0; ei <= max_eta[z]; ++ei)
                    if (!p2r[z][ei].empty()) for (int a = 0; a < 32; ++a) biv_k2_g[a] += F2 * p2r[z][ei][a];
        } else {
            // F2 * (S32_n * (2 + S32) * (1 + S22)^2 + 1 + S22_n * (2 + S22))
            auto mk_s = [&](double c0, const double av[][MAX_DM]) {
                std::vector<std::vector<double>> P(DZ + 1);
                if (c0 != 0.0) P[0].assign(32, c0);
                for (int i = 1; i <= DZ; ++i) { P[i].resize(32); H28.eval_1d_spin(av[i], P[i].data()); }
                return P;
            };
            auto S32n = mk_s(0.0, a3_2_n), TwoS32 = mk_s(2.0, a3_2), OneS22 = mk_s(1.0, a2_2);
            auto S22n = mk_s(0.0, a2_2_n), TwoS22 = mk_s(2.0, a2_2);
            auto T1 = poly1_mul(poly1_mul(S32n, TwoS32, DZ), poly1_mul(OneS22, OneS22, DZ), DZ);
            auto T2 = poly1_mul(S22n, TwoS22, DZ);
            for (int a = 0; a < 32; ++a) rc_k2_g[a] = F2;
            for (int z = 0; z <= DZ; ++z) {
                if (!T1[z].empty()) for (int a = 0; a < 32; ++a) rc_k2_g[a] += F2 * T1[z][a];
                if (!T2[z].empty()) for (int a = 0; a < 32; ++a) rc_k2_g[a] += F2 * T2[z][a];
            }
            auto mk_sb = [&](double c0, const bool has[][DE + 1], const double ab[][DE + 1][MAX_DM]) {
                std::vector<std::vector<std::vector<double>>> P(DZ + 1, std::vector<std::vector<double>>(DE + 1));
                if (c0 != 0.0) P[0][0].assign(32, c0);
                for (int i = 1; i <= DZ; ++i)
                    for (int ei = 0; ei <= DE; ++ei)
                        if (has[i][ei]) { P[i][ei].resize(32); H28.eval_1d_spin(ab[i][ei], P[i][ei].data()); }
                return P;
            };
            auto S32nb = mk_sb(0.0, has_a32nb, a3_2nb), TwoS32b = mk_sb(2.0, has_a32b, a3_2b);
            auto OneS22b = mk_sb(1.0, has_a22b, a2_2b), S22nb = mk_sb(0.0, has_a22nb, a2_2nb), TwoS22b = mk_sb(2.0, has_a22b, a2_2b);
            auto T1b = bpoly_mul(bpoly_mul(S32nb, TwoS32b, DZ), bpoly_mul(OneS22b, OneS22b, DZ), DZ);
            auto T2b = bpoly_mul(S22nb, TwoS22b, DZ);
            for (int a = 0; a < 32; ++a) biv_k2_g[a] = F2;
            for (int z = 0; z <= DZ; ++z)
                for (int ei = 0; ei <= max_eta[z]; ++ei) {
                    if (!T1b[z][ei].empty()) for (int a = 0; a < 32; ++a) biv_k2_g[a] += F2 * T1b[z][ei][a];
                    if (!T2b[z][ei].empty()) for (int a = 0; a < 32; ++a) biv_k2_g[a] += F2 * T2b[z][ei][a];
                }
        }
    }

    std::vector<double> full_k4d1, full_k4d3;
    eval_k4_root_full(K4_RD1, full_k4d1);
    eval_k4_root_full(K4_RD3, full_k4d3);

    auto eval_K3_root_full = [&](const std::vector<K3Spec> &specs, uint8_t inc_mask, std::vector<double> &out_g) {
        if (bfs_mode < 2) {
            eval_K3_full(H28, specs, cur.a4, cur.a33, cur.a23, cur.g4, cur.g33, cur.h4, cur.h33, 3, inc_mask, out_g, bfs_mode == 0);
            return;
        }
        const int M = H28.M;
        const size_t M3 = static_cast<size_t>(M) * M * M;
        out_g.assign(M3, 0.0);
        double fa4n[48], f33[48], f33n[48], f23[48], f23n[48];
        H28.eval_1d_spin(cur_noA.a4, fa4n);
        H28.eval_1d_spin(cur.a33, f33); H28.eval_1d_spin(cur_noA.a33, f33n);
        H28.eval_1d_spin(cur.a23, f23); H28.eval_1d_spin(cur_noA.a23, f23n);
        for (const auto &sp : specs) {
            const uint8_t em = sp.em;
            const bool tok = sp.tok;
            const bool e0 = (em & 1) != 0, e1 = (em & 2) != 0, e2 = (em & 4) != 0;
            const bool w0 = e0 && !(inc_mask & 1), w1 = e1 && !(inc_mask & 2), w2 = e2 && !(inc_mask & 4);
            for (int a = 0; a < M; ++a) {
                double wb_a = w0 ? H28.w3_1d[a] : 1.0;
                for (int b = 0; b < M; ++b) {
                    double wb_ab = wb_a * (w1 ? H28.w3_1d[b] : 1.0);
                    size_t off = (static_cast<size_t>(a) * M + b) * M;
                    for (int cc = 0; cc < M; ++cc) {
                        double wb = wb_ab * (w2 ? H28.w3_1d[cc] : 1.0);
                        double F4_n = (e0 ? fa4n[a] : 0.0) + (e1 ? fa4n[b] : 0.0) + (e2 ? fa4n[cc] : 0.0)
                                    + (tok ? (cur_noA.g4 * H28.psi_s[off + cc] + cur_noA.h4) : 0.0);
                        double F3   = (e0 ? f33[a] : 0.0) + (e1 ? f33[b] : 0.0) + (e2 ? f33[cc] : 0.0)
                                    + (tok ? (cur.g33 * H28.psi_s[off + cc] + cur.h33) : 0.0);
                        double F3_n = (e0 ? f33n[a] : 0.0) + (e1 ? f33n[b] : 0.0) + (e2 ? f33n[cc] : 0.0)
                                    + (tok ? (cur_noA.g33 * H28.psi_s[off + cc] + cur_noA.h33) : 0.0);
                        double p2_all = 1.0, p2_m2 = 1.0;
                        // Active K2 slots in reverse order for suffix product!
                        double f23v[3] = {f23[a], f23[b], f23[cc]};
                        double f23nv[3] = {f23n[a], f23n[b], f23n[cc]};
                        int e2s[3]; int ne2 = 0;
                        if (e0) e2s[ne2++] = 0;
                        if (e1) e2s[ne2++] = 1;
                        if (e2) e2s[ne2++] = 2;
                        for (int i = 0; i < ne2; ++i) p2_all *= (1.0 + f23v[e2s[i]]);
                        double suf = 1.0;
                        for (int i = ne2 - 1; i >= 0; --i) {
                            p2_m2 += f23nv[e2s[i]] * suf;
                            suf *= (1.0 + f23v[e2s[i]]);
                        }
                        out_g[off + cc] += sp.c * wb * (F4_n * (1.0 + F3) * p2_all + F3_n * p2_all + p2_m2);
                    }
                }
            }
        }
    };

    std::vector<double> full_k3d1_g, full_k3d3_g;
    eval_K3_root_full(K3_RD1_IE, 1 << 0, full_k3d1_g);
    eval_K3_root_full(K3_RD3_IE, 7, full_k3d3_g);

    double f32_f[32], f22_f[32], full_k2_g[32];
    H28.eval_1d_spin(cur.a32, f32_f); H28.eval_1d_spin(cur.a22, f22_f);
    if (bfs_mode == 0) {
        for (int a = 0; a < 32; ++a) {
            double s32 = 1.0 + A2_32_g[a] + f32_f[a], s22 = 1.0 + A2_22_g[a] + f22_f[a];
            full_k2_g[a] = F2 * s32 * s32 * s22 * s22;
        }
    } else if (bfs_mode == 1) {
        for (int a = 0; a < 32; ++a) {
            double s32 = 1.0 + f32_f[a], s22 = 1.0 + f22_f[a];
            full_k2_g[a] = F2 * s32 * s32 * s22 * s22;
        }
    } else {
        double f32_nf[32], f22_nf[32];
        H28.eval_1d_spin(cur_noA.a32, f32_nf); H28.eval_1d_spin(cur_noA.a22, f22_nf);
        for (int a = 0; a < 32; ++a) {
            double o22 = 1.0 + f22_f[a];
            full_k2_g[a] = F2 * (f32_nf[a] * (2.0 + f32_f[a]) * o22 * o22 + 1.0 + f22_nf[a] * (2.0 + f22_f[a]));
        }
    }

    auto k3_obs_mult = [&](const std::vector<double> &gf, const std::vector<double> &gr,
                           const std::vector<double> &gb, int d0, int d1, int d2, bool add1_e0) {
        double vf = 0.0, vr = 0.0, vb = 0.0;
        const int M = 32;
        for (int a = 0; a < M; ++a) {
            double m0 = add1_e0 ? (1.0 + H28.ch[d0 * M + a]) : ((d0 >= 0) ? H28.ch[d0 * M + a] : 1.0);
            for (int b = 0; b < M; ++b) {
                double m01 = m0 * ((d1 >= 0) ? H28.ch[d1 * M + b] : 1.0);
                size_t off = (static_cast<size_t>(a) * M + b) * M;
                for (int c = 0; c < M; ++c) {
                    double mul = H28.K3_wt[off + c] * m01 * ((d2 >= 0) ? H28.ch[d2 * M + c] : 1.0);
                    vf += mul * gf[off + c]; vr += mul * gr[off + c]; vb += mul * gb[off + c];
                }
            }
        }
        return vb + std::max(0.0, vf - vr);
    };

    const double b4 = std::cbrt(2.0) / c4, b3 = std::cbrt(2.0) / c3, b2 = std::cbrt(2.0) / c2;
    res_out->core_5[0] = b4 * (biv_k4d1[0] + std::max(0.0, full_k4d1[0] - rc_k4d1[0])) +
                         cl4 * (biv_k4d1[1] + std::max(0.0, full_k4d1[1] - rc_k4d1[1]));
    res_out->core_5[1] = (b4 * b4 * b4) * (biv_k4d3[0] + std::max(0.0, full_k4d3[0] - rc_k4d3[0]));
    res_out->core_5[2] = b3 * k3_obs_mult(full_k3d1_g, rc_k3d1_g, biv_k3d1_g, 1, -1, -1, false) +
                         cl3 * k3_obs_mult(full_k3d1_g, rc_k3d1_g, biv_k3d1_g, 2, -1, -1, true);
    res_out->core_5[3] = (b3 * b3 * b3) * k3_obs_mult(full_k3d3_g, rc_k3d3_g, biv_k3d3_g, 1, 1, 1, false);
    {
        double vf2 = 0, vr2 = 0, vb2 = 0, rf2 = 0, rr2 = 0, rb2 = 0;
        for (int a = 0; a < 32; ++a) {
            double w = H28.wt1[a], c12 = H28.ch[1 * 32 + a], csq = 1.0 + H28.ch[2 * 32 + a];
            vf2 += w * c12 * full_k2_g[a]; vr2 += w * c12 * rc_k2_g[a]; vb2 += w * c12 * biv_k2_g[a];
            rf2 += w * csq * full_k2_g[a]; rr2 += w * csq * rc_k2_g[a]; rb2 += w * csq * biv_k2_g[a];
        }
        res_out->core_5[4] = b2 * (vb2 + std::max(0.0, vf2 - vr2)) + cl2 * (rb2 + std::max(0.0, rf2 - rr2));
    }

    // W_full_spins[6][MAX_DM]
    double W_full_spins[6][MAX_DM] = {{0}};
    double dps_f = 0.0, ps4_3f = 0.0, dsp_f[MAX_DM];
    eval_k4_3slot(K4_3_IE2, cur.a34, cur.g34, cur.h34, W_full_spins[0], dps_f);
    eval_k4_3slot(K4_3_IE3, cur.a34, cur.g34, cur.h34, dsp_f, ps4_3f);
    eval_K3_full(H28, K3_IE_2, cur.a4, cur.a33, cur.a23, cur.g4, cur.g33, cur.h4, cur.h33, 0, 0, W34_2);
    eval_K3_full(H28, K3_IE_2, cur.a4, cur.a33, cur.a23, cur.g4, cur.g33, cur.h4, cur.h33, 1, 0, W33_2);
    eval_K3_full(H28, K3_IE_2, cur.a4, cur.a33, cur.a23, cur.g4, cur.g33, cur.h4, cur.h33, 2, 0, W32_2);
    H28.int_spins_e5(W34_2.data(), W_full_spins[1]);
    H28.int_spins_e5(W33_2.data(), W_full_spins[2]);
    H28.int_spins_e5(W32_2.data(), W_full_spins[3]);
    for (int j = 0; j < dm1; ++j) {
        double s23 = 0.0, s22 = 0.0;
        for (int a = 0; a < 32; ++a) {
            double s32 = 1.0 + A2_32_g[a] + f32_f[a], s22v = 1.0 + A2_22_g[a] + f22_f[a];
            double cw = H28.ch[(j + 1) * 32 + a] * H28.wt1[a] * W_K2_g[a];
            s23 += cw * s32 * s22v * s22v;
            s22 += cw * s32 * s32 * s22v;
        }
        W_full_spins[4][j] = s23; W_full_spins[5][j] = s22;
    }

    auto pin_pair_hh10 = [&](int kA, int kB, int n_p, double mv) {
        const auto &W_rec  = (bfs_mode >= 1) ? W_noA_rec_spins  : W_rec_spins;
        const auto &W_biv  = (bfs_mode >= 1) ? W_noA_biv_spins  : W_biv_spins;
        const auto &W_full = (bfs_mode >= 1) ? W_noA_full_spins : W_full_spins;
        double le10[MAX_DM] = {0}, rc_le10[MAX_DM] = {0};
        for (int da = 0; da < DZ; ++da)
            for (int db = 0; db < DZ - da; ++db) {
                for (int j = 0; j < dm1; ++j) rc_le10[j] += W_rec[kA][da][j] * W_rec[kB][db][j];
                int me = max_eta[da + db + 1];
                for (int ea_ = 0; ea_ <= me; ++ea_)
                    for (int eb_ = 0; eb_ <= me - ea_; ++eb_)
                        for (int j = 0; j < dm1; ++j)
                            le10[j] += W_biv[kA][da][ea_][j] * W_biv[kB][db][eb_][j];
            }
        double tot = 0.0;
        for (int j = 0; j < dm1; ++j) {
            double ge11 = std::max(0.0, W_full[kA][j] * W_full[kB][j] - rc_le10[j]);
            tot += (mv * mv) * (u[j + 1] * u[j + 1]) * (le10[j] + ge11);
        }
        return n_p * tot;
    };

    eval_K3_full(H28, K3_IE_3, cur.a4, cur.a33, cur.a23, cur.g4, cur.g33, cur.h4, cur.h33, 0, 0, W34_3);
    eval_K3_full(H28, K3_IE_3, cur.a4, cur.a33, cur.a23, cur.g4, cur.g33, cur.h4, cur.h33, 1, 0, W33_3);
    eval_K3_full(H42, K3_IE_3, cur.a4, cur.a33, cur.a23, cur.g4, cur.g33, cur.h4, cur.h33, 0, 0, W34_42);
    eval_K3_full(H42, K3_IE_3, cur.a4, cur.a33, cur.a23, cur.g4, cur.g33, cur.h4, cur.h33, 1, 0, W33_42);

    double std4_ub = eval_k4_std(cur.a34, cur.g34, cur.h34);
    double std34_ex = H42.std_exact(W34_42.data());
    double std33_ex = H42.std_exact(W33_42.data());
    res_out->std4_ub = (bfs_mode >= 1) ? std4_noA_ub : std4_ub;

    double tri_pin_43 = (bfs_mode >= 1)
        ? (3.0 * w112_43 * std::max(0.0, ps4_3f_noA) * std::max(0.0, H28.int_psi1(W34_3_noA_28.data())) +
           thigh_43 * (1.0 / 24.0) * std4_noA_ub * std34_noA_ex)
        : (3.0 * w112_43 * std::max(0.0, ps4_3f) * std::max(0.0, H28.int_psi1(W34_3.data())) +
           thigh_43 * (1.0 / 24.0) * std4_ub * std34_ex);
    double tri_pin_33 = (bfs_mode >= 1)
        ? (3.0 * w112_33 * std::pow(std::max(0.0, H28.int_psi1(W33_3_noA_28.data())), 2) +
           thigh_33 * (1.0 / 24.0) * std33_noA_ex * std33_noA_ex)
        : (3.0 * w112_33 * std::pow(std::max(0.0, H28.int_psi1(W33_3.data())), 2) +
           thigh_33 * (1.0 / 24.0) * std33_ex * std33_ex);
    double p43 = pin_pair_hh10(0, 1, 2, m43) + tri_pin_43;
    double p33 = pin_pair_hh10(2, 2, 2, m33) + tri_pin_33;
    double p32 = pin_pair_hh10(3, 4, 1, m32);
    double p22 = pin_pair_hh10(5, 5, 1, m22);
    double x43 = (1.0 + p43) * (1.0 + p43) - 1.0, x33 = (1.0 + p33) * (1.0 + p33) - 1.0;
    double base_1d = 1.0 + x43 * x43 * x33;
    double M43_r = std::cbrt(base_1d);
    double gam = std::max((1.0 + x43) * (1.0 + x43 * x33) / base_1d,
                          std::sqrt((1.0 + x43) * (1.0 + x43) * (1.0 + x33) / base_1d));
    res_out->M_req[0] = M43_r;
    res_out->M_req[1] = M43_r;
    res_out->M_req[2] = 1.0 + gam * p32;
    res_out->M_req[3] = 1.0 + p22;
    res_out->ok_M = (res_out->M_req[0] <= M43 && res_out->M_req[1] <= M33 &&
                     res_out->M_req[2] <= M32 && res_out->M_req[3] <= M22) ? 1 : 0;

    // 12. Full 37-channel audit
    if (full_audit) {
        auto &aud = res_out->audit_37;
        const double rd3_facs[8] = {
            std::pow(std::cbrt(3.0) / c4, 3), std::pow(std::cbrt(4.0) / c4, 3),
            std::pow(std::cbrt(5.0) / c4, 3), std::pow(std::cbrt(6.0) / c4, 3),
            std::pow(std::cbrt(8.0) / c4, 3), (b4 * b4) * (std::cbrt(3.0) / c4),
            b4 * (std::cbrt(3.0) / c4) * (std::cbrt(4.0) / c4), b4 * b4
        };
        for (int i = 0; i < 8; ++i) {
            aud[i] = rd3_facs[i] * std::abs(biv_k4d3[i + 1] + std::max(0.0, full_k4d3[i + 1] - rc_k4d3[i + 1]));
        }
        std::vector<double> full_k3d2_g;
        eval_K3_root_full(K3_RD3_IE, (1 << 0) | (1 << 1), full_k3d2_g);
        aud[8] = (b3 * b3) * std::abs(k3_obs_mult(full_k3d2_g, rc_k3d2_g, biv_k3d2_g, 1, 1, -1, false));
        const int dvals5[5] = {3, 4, 5, 6, 8};
        for (int i = 0; i < 5; ++i) {
            int dv = dvals5[i];
            double b3d = std::cbrt(static_cast<double>(dv)) / c3;
            aud[9 + i] = (b3d * b3d * b3d) * std::abs(k3_obs_mult(full_k3d3_g, rc_k3d3_g, biv_k3d3_g, dv - 1, dv - 1, dv - 1, false));
        }
        const int dvals4[4] = {3, 4, 5, 8};
        for (int i = 0; i < 4; ++i) {
            int dv = dvals4[i];
            double b2d = std::cbrt(static_cast<double>(dv)) / c2;
            double vf = 0, vr = 0, vb = 0;
            for (int a = 0; a < 32; ++a) {
                double wc = H28.wt1[a] * H28.ch[(dv - 1) * 32 + a];
                vf += wc * full_k2_g[a]; vr += wc * rc_k2_g[a]; vb += wc * biv_k2_g[a];
            }
            aud[14 + i] = b2d * std::abs(vb + std::max(0.0, vf - vr));
        }
        std::vector<double> full_k4d2o, full_k4d4c;
        eval_k4_root_full(K4_D2O, full_k4d2o);
        eval_k4_root_full(K4_D4C, full_k4d4c);
        aud[18] = (b4 * b4) * std::abs(biv_k4d2o[0] + std::max(0.0, full_k4d2o[0] - rc_k4d2o[0]));
        aud[19] = std::pow(b4, 4) * std::abs(biv_k4d4c[0] + std::max(0.0, full_k4d4c[0] - rc_k4d4c[0]));

        // Single-observable exact K4 evaluations (parallelized across P-cores!)
        double sv4[4][6], sv4_noA[4][6], sv4_empty[4][6], sv4_first[4][6];
        for (int m = 0; m < 4; ++m) {
            slot_v7(EM_ALL, 0x0F, m, 1.0, cur.a34, cur.g34, cur.h34, true, sv4[m]);
            slot_v7(EM_ALL, 0x0F, m, 1.0, cur.a34, cur.g34, cur.h34, false, sv4_noA[m]);
            slot_v7(EM_ALL, 0x0F, m, 1.0, nullptr, 0.0, 0.0, false, sv4_empty[m]);
            if (bfs_mode >= 2) {
                slot_v7(EM_ALL, 0x0F, m, 0.0, cur_noA.a34, cur_noA.g34, cur_noA.h34, false, sv4_first[m]);
            }
        }

        auto eval_K4_single_obs_slots = [&](uint8_t inc_mask, const std::vector<std::pair<int, int>> &basis_edits,
                                            bool three_slot, const double *const sv_ptrs[4]) -> double {
            Edges6 base{};
            for (int e = 0; e < 6; ++e) {
                base.e[e].zero(dm);
                if (!((inc_mask >> e) & 1)) {
                    for (int j = 0; j < dm; ++j) base.e[e].v[j] = W4[j];
                } else {
                    base.e[e].v[0] = 1.0;
                }
            }
            double tmp_v[MAX_DM];
            for (auto [ek, bidx] : basis_edits) {
                cg_mul_basis(dm, base.e[ek].v, bidx, tmp_v);
                std::memcpy(base.e[ek].v, tmp_v, dm * sizeof(double));
            }
            std::vector<Term6> terms = {{1.0, base}}, nt;
            int m_start = three_slot ? 1 : 0;
            for (int m = m_start; m < 4; ++m) {
                const double *v6 = sv_ptrs[m];
                double c0 = v6[0] + 3.0 * v6[5];
                double f_lin[MAX_DM] = {0};
                f_lin[1] = v6[1] - v6[4] / 6.0; f_lin[2] = v6[2]; f_lin[3] = v6[3];
                bool has_fl = (f_lin[1] != 0.0 || f_lin[2] != 0.0 || f_lin[3] != 0.0);
                double gval = v6[4];
                nt.clear();
                nt.reserve(terms.size() * 7);
                const int e0 = T_MU[m][0], e1 = T_MU[m][1], e2 = T_MU[m][2];
                for (const auto &tm : terms) {
                    if (std::abs(c0) > 1e-18) nt.push_back({tm.w * c0, tm.g});
                    if (has_fl) {
                        for (int ek : {e0, e1, e2}) {
                            Term6 t{tm.w, tm.g};
                            cg_mul_vec(dm, tm.g.e[ek].v, f_lin, t.g.e[ek].v);
                            nt.push_back(t);
                        }
                    }
                    if (std::abs(gval) > 1e-18) {
                        const int pairs[3][2] = {{e0, e1}, {e0, e2}, {e1, e2}};
                        for (int p = 0; p < 3; ++p) {
                            Term6 t{tm.w * (gval / 3.0), tm.g};
                            cg_mul_basis(dm, tm.g.e[pairs[p][0]].v, 1, t.g.e[pairs[p][0]].v);
                            cg_mul_basis(dm, tm.g.e[pairs[p][1]].v, 1, t.g.e[pairs[p][1]].v);
                            nt.push_back(t);
                        }
                    }
                }
                terms.swap(nt);
            }
            double s = 0.0;
            for (const auto &tm : terms) {
                s += tm.w * tab.contract6(tm.g.e[0].v, tm.g.e[1].v, tm.g.e[2].v,
                                          tm.g.e[3].v, tm.g.e[4].v, tm.g.e[5].v);
            }
            return E4_4 * s;
        };

        auto eval_K4_single_obs = [&](uint8_t inc_mask, const std::vector<std::pair<int, int>> &basis_edits, bool three_slot) -> double {
            if (three_slot) {
                const double *ptrs[4];
                for (int m = 0; m < 4; ++m) ptrs[m] = (bfs_mode >= 1) ? sv4_noA[m] : sv4[m];
                return eval_K4_single_obs_slots(inc_mask, basis_edits, true, ptrs);
            }
            if (bfs_mode == 0) {
                const double *ptrs[4] = {sv4[0], sv4[1], sv4[2], sv4[3]};
                return eval_K4_single_obs_slots(inc_mask, basis_edits, false, ptrs);
            }
            if (bfs_mode == 1) {
                const double *ptrs[4] = {sv4_noA[0], sv4_noA[1], sv4_noA[2], sv4_noA[3]};
                return eval_K4_single_obs_slots(inc_mask, basis_edits, false, ptrs);
            }
            // bfs_mode >= 2: sum over 5 canonical BFS fibers mstar in {-1, 0, 1, 2, 3}
            double tot = 0.0;
            for (int mstar = -1; mstar < 4; ++mstar) {
                const double *ptrs[4];
                for (int m = 0; m < 4; ++m) {
                    if (mstar < 0 || m < mstar) ptrs[m] = sv4_empty[m];
                    else if (m == mstar) ptrs[m] = sv4_first[m];
                    else ptrs[m] = sv4_noA[m];
                }
                tot += eval_K4_single_obs_slots(inc_mask, basis_edits, false, ptrs);
            }
            return tot;
        };

        struct SingleJob { int aud_idx; double fac; uint8_t inc; std::vector<std::pair<int, int>> edits; };
        std::vector<SingleJob> sjobs;
        sjobs.push_back({20, std::pow(b4, 3), 0x07, {{0, 1}, {1, 1}, {2, 1}}});
        sjobs.push_back({21, std::pow(b4, 5), 0x1F, {{0, 1}, {1, 1}, {2, 1}, {3, 1}, {4, 1}}});
        sjobs.push_back({22, std::pow(b4, 6), 0x3F, {{0, 1}, {1, 1}, {2, 1}, {3, 1}, {4, 1}, {5, 1}}});
        for (int i = 0; i < 5; ++i) {
            int dv = dvals5[i];
            double bd = std::cbrt(static_cast<double>(dv)) / c4;
            sjobs.push_back({23 + 2 * i, bd, 0x01, {{0, dv - 1}}});
            sjobs.push_back({24 + 2 * i, std::pow(bd, 6), 0x3F,
                             {{0, dv - 1}, {1, dv - 1}, {2, dv - 1}, {3, dv - 1}, {4, dv - 1}, {5, dv - 1}}});
        }
        double b4_3 = std::cbrt(3.0) / c4;
        sjobs.push_back({33, b4 * b4 * b4_3, 0x07, {{0, 1}, {1, 1}, {2, 2}}});
        sjobs.push_back({34, std::pow(b4, 4) * b4_3 * b4_3, 0x3F, {{0, 1}, {1, 1}, {4, 1}, {5, 1}, {2, 2}, {3, 2}}});

        auto &pool = ThreadPool::instance();
        pool.parallel_for(static_cast<int64_t>(sjobs.size()), 1, [&](int, int64_t j0, int64_t j1) {
            for (int64_t ji = j0; ji < j1; ++ji) {
                const auto &sj = sjobs[ji];
                aud[sj.aud_idx] = sj.fac * std::abs(eval_K4_single_obs(sj.inc, sj.edits, false));
            }
        });

        // Sin2_43 and Sin2_33 (2-Source BFS Zero-Endpoint-Chord applies when bfs_mode >= 1)
        std::vector<double> bk3a, bk3b;
        eval_K3_full(H28, K3_IE_3, cur.a4, cur.a33, cur.a23, cur.g4, cur.g33, cur.h4, cur.h33, 0, 1 << 0, bk3a, bfs_mode == 0);
        eval_K3_full(H28, K3_IE_3, cur.a4, cur.a33, cur.a23, cur.g4, cur.g33, cur.h4, cur.h33, 1, 1 << 0, bk3b, bfs_mode == 0);
        for (int a = 0; a < 32; ++a) {
            double mul = b3 * H28.ch[1 * 32 + a]; // note K3_IE_3 already includes E3^3!
            for (int b = 0; b < 32; ++b)
                for (int c = 0; c < 32; ++c) {
                    size_t idx = (static_cast<size_t>(a) * 32 + b) * 32 + c;
                    bk3a[idx] *= mul; bk3b[idx] *= mul;
                }
        }
        double J_43 = 0.0, J_33 = 0.0;
        const int k4_es[3] = {3, 4, 5};
        for (int loc_k = 0; loc_k < 3; ++loc_k) {
            double sum_a[32] = {0}, sum_b[32] = {0};
            for (int a = 0; a < 32; ++a)
                for (int b = 0; b < 32; ++b)
                    for (int c = 0; c < 32; ++c) {
                        size_t idx = (static_cast<size_t>(a) * 32 + b) * 32 + c;
                        int target = (loc_k == 0) ? a : (loc_k == 1 ? b : c);
                        sum_a[target] += H28.K3_wt[idx] * bk3a[idx];
                        sum_b[target] += H28.K3_wt[idx] * bk3b[idx];
                    }
            double q3a[MAX_DM], q3b[MAX_DM], q4k[MAX_DM];
            for (int j = 0; j < dm1; ++j) {
                double sa = 0, sb = 0;
                for (int t = 0; t < 32; ++t) {
                    double ch = H28.ch[(j + 1) * 32 + t];
                    sa += ch * sum_a[t]; sb += ch * sum_b[t];
                }
                q3a[j] = sa; q3b[j] = sb;
                q4k[j] = b4 * eval_K4_single_obs(1 << 3, {{3, 1}, {k4_es[loc_k], j + 1}}, true);
                double u2 = u[j + 1] * u[j + 1];
                J_33 += (m33 * m33) * u2 * q3a[j] * q3b[j];
                J_43 += (m43 * m43) * u2 * q4k[j] * q3a[j];
            }
        }
        aud[35] = J_43;
        aud[36] = J_33;

        double amax = 0.0; int aw = 0;
        for (int i = 0; i < 37; ++i) {
            if (aud[i] > amax) { amax = aud[i]; aw = i; }
        }
        res_out->audit_max = amax;
        res_out->audit_worst_idx = aw;
    }

    double cmax = 0.0;
    for (int i = 0; i < 5; ++i) cmax = std::max(cmax, res_out->core_5[i]);
    res_out->core_max = cmax;
    res_out->wall_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    return 0;
}

/* ============================================================================
 * Native C++20 Section 4 Gate-1 Controls (4D U(1) DFT + Abelianized SU(2))
 * ============================================================================ */
int section4_controls_impl(double beta_su2, const double c_tup[3], ym_section4_res_t *res_out) {
    if (!res_out) return -1;
    std::memset(res_out, 0, sizeof(ym_section4_res_t));
    auto t0 = std::chrono::steady_clock::now();

    // 4A: 4D U(1) DFT divergence check
    constexpr int N = 16;
    double c1[N], c3_0[N * N], c3_1[N * N], c3_2[N * N];
    double c4_e[6][N * N * N];
    for (int i = 0; i < N; ++i) c1[i] = std::cos(2.0 * M_PI * i / N);
    for (int i = 0; i < N; ++i)
        for (int j = 0; j < N; ++j) {
            c3_0[i * N + j] = c1[i];
            c3_1[i * N + j] = c1[j];
            c3_2[i * N + j] = c1[(j - i + N) % N];
        }
    for (int i = 0; i < N; ++i)
        for (int j = 0; j < N; ++j)
            for (int k = 0; k < N; ++k) {
                int idx = (i * N + j) * N + k;
                c4_e[0][idx] = c1[i]; c4_e[1][idx] = c1[j]; c4_e[2][idx] = c1[k];
                c4_e[3][idx] = c1[(j - i + N) % N];
                c4_e[4][idx] = c1[(k - i + N) % N];
                c4_e[5][idx] = c1[(k - j + N) % N];
            }

    const double u1_betas[5] = {0.85, 0.90, 0.95, 1.011133, 1.02};
    for (int bi = 0; bi < 5; ++bi) {
        double u1 = besseli_f64(1, u1_betas[bi]) / besseli_f64(0, u1_betas[bi]);
        double W2[N], W3[N * N], W4[N * N * N];
        for (int i = 0; i < N; ++i) W2[i] = 1.0; // c2 = 0
        for (int i = 0; i < N * N; ++i) W3[i] = (1.0 + 2.0 * u1 * c3_0[i]) * (1.0 + 2.0 * u1 * c3_1[i]) * (1.0 + 2.0 * u1 * c3_2[i]);
        for (int i = 0; i < N * N * N; ++i) {
            double p = 1.0;
            for (int e = 0; e < 6; ++e) p *= (1.0 + 2.0 * u1 * c4_e[e][i]);
            W4[i] = p;
        }
        double a4 = 0, a34 = 0, a33 = 0, a32 = 0, a23 = 0, a22 = 0;
        int div = 0, div_it = 80;
        for (int it = 0; it < 80; ++it) {
            double s23 = 0, s22 = 0;
            for (int i = 0; i < N; ++i) {
                double f32 = 1.0 + 2.0 * a32 * c1[i], f22 = 1.0 + 2.0 * a22 * c1[i];
                s23 += c1[i] * W2[i] * f32 * f22 * f22;
                s22 += c1[i] * W2[i] * f32 * f32 * f22;
            }
            double a23_n = (u1 * u1) * (s23 / N), a22_n = (u1 * u1) * (s22 / N);
            double s34 = 0, s33 = 0, s32 = 0;
            for (int i = 0; i < N * N; ++i) {
                double s_c3 = c3_0[i] + c3_1[i] + c3_2[i];
                double L4 = 1.0 + 2.0 * a4 * s_c3, L33 = 1.0 + 2.0 * a33 * s_c3;
                double L20 = 1.0 + 2.0 * a23 * c3_0[i], L21 = 1.0 + 2.0 * a23 * c3_1[i], L22 = 1.0 + 2.0 * a23 * c3_2[i];
                double base = c3_2[i] * W3[i] * L20 * L21;
                s34 += base * L33 * L22;
                s33 += base * L4 * L22;
                s32 += base * L4 * L33;
            }
            double a34_n = (u1 * u1) * (s34 / (N * N)), a33_n = (u1 * u1) * (s33 / (N * N)), a32_n = (u1 * u1) * (s32 / (N * N));
            double s4 = 0;
            for (int i = 0; i < N * N * N; ++i) {
                double L1 = 1.0 + 2.0 * a34 * (c4_e[1][i] + c4_e[2][i] + c4_e[5][i]);
                double L2 = 1.0 + 2.0 * a34 * (c4_e[0][i] + c4_e[2][i] + c4_e[4][i]);
                double L3 = 1.0 + 2.0 * a34 * (c4_e[0][i] + c4_e[1][i] + c4_e[3][i]);
                s4 += c4_e[3][i] * W4[i] * L1 * L2 * L3;
            }
            double a4_n = (u1 * u1) * (s4 / (N * N * N));
            if (std::max({a4_n, a34_n, a33_n}) > 1e6) { div = 1; div_it = it; break; }
            a4 = a4_n; a34 = a34_n; a33 = a33_n; a32 = a32_n; a23 = a23_n; a22 = a22_n;
        }
        res_out->u1_diverged[bi] = div;
        res_out->u1_iter[bi] = div_it;
    }

    // 4B: Haar-matched Abelianized SU(2) continuous global failure bound (DMAX = 9, M_Q = 20)
    constexpr int DM4 = 9, MQ4 = 20;
    double u[DM4] = {1.0};
    double I1 = besseli_f64(1, beta_su2);
    for (int d = 2; d <= DM4; ++d) u[d - 1] = besseli_f64(d, beta_su2) / I1;

    Wigner6jTable tab_ex, tab_ab;
    tab_ex.build(DM4, true, false);
    tab_ab.build(DM4, false, true);

    double thq[MQ4], wtq[MQ4], ch1[DM4][MQ4], Cw[MQ4][MQ4];
    for (int a = 0; a < MQ4; ++a) {
        thq[a] = (a + 1) * M_PI / (MQ4 + 1.0);
        double s = std::sin(thq[a]);
        wtq[a] = (2.0 / (MQ4 + 1.0)) * s * s;
        for (int d = 0; d < MQ4; ++d) {
            double c = std::sin((d + 1) * thq[a]) / s;
            Cw[d][a] = c * wtq[a];
            if (d < DM4) ch1[d][a] = c;
        }
    }
    std::vector<double> K3_ex(MQ4 * MQ4 * MQ4, 0.0), K3_ab(MQ4 * MQ4 * MQ4, 0.0);
    for (int d = 0; d < MQ4; ++d) {
        double inv_d = 1.0 / (d + 1.0);
        for (int a = 0; a < MQ4; ++a)
            for (int b = 0; b < MQ4; ++b)
                for (int c = 0; c < MQ4; ++c) {
                    double prod = Cw[d][a] * Cw[d][b] * Cw[d][c];
                    int idx = (a * MQ4 + b) * MQ4 + c;
                    K3_ex[idx] += inv_d * prod;
                    K3_ab[idx] += prod;
                }
    }

    struct Pk4 { double c_sp4[4], c_d1[5], c_d3[5]; };
    auto precomp_k4 = [&](double c4_v, const Wigner6jTable &tab) -> Pk4 {
        Pk4 pk{};
        double W4[MAX_DM] = {0}, e0[MAX_DM] = {0}, e1[MAX_DM] = {0};
        e0[0] = 1.0; e1[1] = 1.0; W4[0] = 1.0;
        for (int j = 1; j < DM4; ++j) W4[j] = c4_v * std::pow(static_cast<double>(j + 1), 2.0 / 3.0) * u[j];

        auto poly = [&](const Edges6 &W_edges, const int *slots, int ns, bool probe3, double *coeffs) {
            for (int r = 0; r <= ns; ++r) coeffs[r] = 0.0;
            for (int mask = 0; mask < (1 << ns); ++mask) {
                int r = __builtin_popcount(mask);
                int act[4], na = 0;
                for (int i = 0; i < ns; ++i) if ((mask >> i) & 1) act[na++] = slots[i];
                int ncomb = 1;
                for (int i = 0; i < na; ++i) ncomb *= 3;
                for (int ci = 0; ci < ncomb; ++ci) {
                    Edges6 es = W_edges;
                    int t = ci;
                    double tmp[MAX_DM];
                    for (int i = 0; i < na; ++i) {
                        int ek = T_MU[act[i]][t % 3];
                        t /= 3;
                        cg_mul_basis(DM4, es.e[ek].v, 1, tmp);
                        std::memcpy(es.e[ek].v, tmp, DM4 * sizeof(double));
                    }
                    if (probe3) {
                        cg_mul_basis(DM4, es.e[3].v, 1, tmp);
                        std::memcpy(es.e[3].v, tmp, DM4 * sizeof(double));
                    }
                    coeffs[r] += tab.contract6(es.e[0].v, es.e[1].v, es.e[2].v, es.e[3].v, es.e[4].v, es.e[5].v);
                }
            }
        };
        Edges6 E_sp4{}, E_d1{}, E_d3{};
        for (int e = 0; e < 6; ++e) {
            std::memcpy(E_sp4.e[e].v, (e == 3) ? e0 : W4, DM4 * sizeof(double));
            std::memcpy(E_d1.e[e].v,  (e == 0) ? e1 : W4, DM4 * sizeof(double));
            std::memcpy(E_d3.e[e].v,  (e == 0 || e == 1 || e == 3) ? e1 : W4, DM4 * sizeof(double));
        }
        const int s3[3] = {1, 2, 3}, s4[4] = {0, 1, 2, 3};
        poly(E_sp4, s3, 3, true, pk.c_sp4);
        poly(E_d1, s4, 4, false, pk.c_d1);
        poly(E_d3, s4, 4, false, pk.c_d3);
        return pk;
    };

    auto solve_a_ab = [&](const double c_sp4[4], double c3_v, const std::vector<double> &K3w,
                          double &a4_o, double &a34_o, double &a33_o) {
        double W3[DM4] = {1.0};
        for (int j = 1; j < DM4; ++j) W3[j] = c3_v * std::pow(static_cast<double>(j + 1), 2.0 / 3.0) * u[j];
        double W3_1d[MQ4] = {0};
        for (int a = 0; a < MQ4; ++a)
            for (int j = 0; j < DM4; ++j) W3_1d[a] += W3[j] * ch1[j][a];
        double k3_c0 = 0.0, k3_c1 = 0.0;
        for (int a = 0; a < MQ4; ++a)
            for (int b = 0; b < MQ4; ++b) {
                double w01 = W3_1d[a] * W3_1d[b];
                double s01 = ch1[1][a] + ch1[1][b];
                for (int c = 0; c < MQ4; ++c) {
                    double base = K3w[(a * MQ4 + b) * MQ4 + c] * w01 * ch1[1][c];
                    k3_c0 += base;
                    k3_c1 += base * (s01 + ch1[1][c]);
                }
            }
        double a4 = 0, a34 = 0, a33 = 0, u12 = u[1] * u[1];
        for (int it = 0; it < 80; ++it) {
            double a34_n = u12 * (k3_c0 + k3_c1 * a33);
            double a33_n = u12 * (k3_c0 + k3_c1 * a4);
            double a4_n = u12 * (c_sp4[0] + a34 * (c_sp4[1] + a34 * (c_sp4[2] + a34 * c_sp4[3])));
            if (std::max({a4_n, a34_n, a33_n}) > 1e6) { a4_o = a34_o = a33_o = 1e6; return; }
            if (std::max(std::abs(a4_n - a4), std::abs(a34_n - a34)) < 1e-10) {
                a4_o = a4_n; a34_o = a34_n; a33_o = a33_n; return;
            }
            a4 = a4_n; a34 = a34_n; a33 = a33_n;
        }
        a4_o = a4; a34_o = a34; a33_o = a33;
    };

    auto r3_sums = [&](const std::vector<double> &K3w, double &r00, double &r10, double &r11) {
        r00 = r10 = r11 = 0.0;
        for (int a = 0; a < MQ4; ++a)
            for (int b = 0; b < MQ4; ++b)
                for (int c = 0; c < MQ4; ++c) {
                    double base = K3w[(a * MQ4 + b) * MQ4 + c] * ch1[1][a] * ch1[1][b] * ch1[1][c];
                    double S3 = ch1[1][a] + ch1[1][b] + ch1[1][c];
                    r00 += base; r10 += base * S3; r11 += base * S3 * S3;
                }
    };
    double r00_ex, r10_ex, r11_ex, r00_ab, r10_ab, r11_ab;
    r3_sums(K3_ex, r00_ex, r10_ex, r11_ex);
    r3_sums(K3_ab, r00_ab, r10_ab, r11_ab);

    auto eval_ab_pt = [&](double c4_v, double c3_v, const Pk4 &pk, const std::vector<double> &K3w,
                          double r00, double r10, double r11, double out3[3]) {
        double a4, a34, a33;
        solve_a_ab(pk.c_sp4, c3_v, K3w, a4, a34, a33);
        double b4 = std::cbrt(2.0) / c4_v, b3 = std::cbrt(2.0) / c3_v;
        double d1 = 0, d3 = 0, p = 1.0;
        for (int r = 0; r < 5; ++r) { d1 += pk.c_d1[r] * p; d3 += pk.c_d3[r] * p; p *= a34; }
        out3[0] = b4 * d1;
        out3[1] = (b4 * b4 * b4) * d3;
        out3[2] = (b3 * b3 * b3) * (r00 + r10 * (a4 + a33) + r11 * a4 * a33);
    };

    double c4_w = c_tup[0], c3_w = c_tup[1];
    eval_ab_pt(c4_w, c3_w, precomp_k4(c4_w, tab_ex), K3_ex, r00_ex, r10_ex, r11_ex, res_out->exact_su2_bare);
    Pk4 pk_ab_w = precomp_k4(c4_w, tab_ab);
    eval_ab_pt(c4_w, c3_w, pk_ab_w, K3_ex, r00_ex, r10_ex, r11_ex, res_out->abelian_k4);
    eval_ab_pt(c4_w, c3_w, pk_ab_w, K3_ab, r00_ab, r10_ab, r11_ab, res_out->abelian_k4_k3);

    Pk4 pk0_ab = precomp_k4(0.0, tab_ab);
    const double c4_min = 1.2, c4_max = 2.5, c3_min = 1.2, c3_max = 2.5;
    double lb_c4_lo = (2.0 / std::pow(c4_min, 3)) * pk0_ab.c_d3[0];
    double lb_c3_lo = (2.0 / std::pow(c3_min, 3)) * r00_ab;
    double lb_c4_hi = (std::cbrt(2.0) / c4_max) * precomp_k4(c4_max, tab_ab).c_d1[0];

    constexpr int NG = 50;
    double c4_grid[NG], c3_grid[NG];
    for (int i = 0; i < NG; ++i) {
        c4_grid[i] = c4_min + (c4_max - c4_min) * i / (NG - 1);
        c3_grid[i] = c3_min + (c3_max - c3_min) * i / (NG - 1);
    }
    std::vector<Pk4> pks_ab(NG);
    auto &pool = ThreadPool::instance();
    pool.parallel_for(NG, 1, [&](int, int64_t b0, int64_t b1) {
        for (int64_t i = b0; i < b1; ++i) pks_ab[i] = precomp_k4(c4_grid[i], tab_ab);
    });

    double worst_box = 999.0, worst_c3_tail = 999.0;
    for (int ig = 0; ig < NG - 1; ++ig) {
        double b4_lo = std::cbrt(2.0) / c4_grid[ig + 1];
        const auto &pk = pks_ab[ig];
        for (int jg = 0; jg < NG - 1; ++jg) {
            double b3_lo = std::cbrt(2.0) / c3_grid[jg + 1];
            double a4, a34, a33;
            solve_a_ab(pk.c_sp4, c3_grid[jg], K3_ab, a4, a34, a33);
            double d1 = 0, d3 = 0, p = 1.0;
            for (int r = 0; r < 5; ++r) { d1 += pk.c_d1[r] * p; d3 += pk.c_d3[r] * p; p *= a34; }
            double v1 = b4_lo * d1, v2 = (b4_lo * b4_lo * b4_lo) * d3;
            double v3 = (b3_lo * b3_lo * b3_lo) * (r00_ab + r10_ab * (a4 + a33) + r11_ab * a4 * a33);
            worst_box = std::min(worst_box, std::max({v1, v2, v3}));
        }
        double a4, a34, a33;
        solve_a_ab(pk.c_sp4, c3_max, K3_ab, a4, a34, a33);
        double d1 = 0, d3 = 0, p = 1.0;
        for (int r = 0; r < 5; ++r) { d1 += pk.c_d1[r] * p; d3 += pk.c_d3[r] * p; p *= a34; }
        worst_c3_tail = std::min(worst_c3_tail, std::max(b4_lo * d1, (b4_lo * b4_lo * b4_lo) * d3));
    }
    res_out->global_inf_ab43 = std::min({lb_c4_lo, lb_c3_lo, lb_c4_hi, worst_box, worst_c3_tail});
    res_out->wall_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    return 0;
}

} // namespace ymcore
