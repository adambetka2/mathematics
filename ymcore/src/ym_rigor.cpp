#include "ymcore/ym_rigor.hpp"
#include "ymcore/ym_pool.hpp"

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <limits>
#include <vector>

#include <gmp.h>
#include <mpfr.h>

namespace ymcore {

/* ============================================================================
 * Fast IEEE-754 double modified Bessel I_d(x) (exact power series, x >= 0)
 * ============================================================================ */
double besseli_f64(int d, double x) {
    if (d < 0) d = -d;
    if (x == 0.0) return (d == 0) ? 1.0 : 0.0;
    // Power series converges rapidly for all lattice couplings (x <= 50)
    // Use log-scaled starting term to avoid intermediate overflow if needed
    double half = 0.5 * x;
    double z = half * half;
    // Compute half^d / d! safely
    double term = 1.0;
    for (int k = 1; k <= d; ++k) term *= half / static_cast<double>(k);
    double sum = term;
    for (int m = 1; m < 400; ++m) {
        term *= z / (static_cast<double>(m) * static_cast<double>(m + d));
        sum += term;
        if (term <= sum * 1e-16) break;
    }
    return sum;
}

/* ============================================================================
 * Exact Gauss-Legendre nodes & weights on [-1, 1]
 * ============================================================================ */
void gauss_legendre(int n, std::vector<double> &x, std::vector<double> &w) {
    x.assign(n, 0.0);
    w.assign(n, 0.0);
    const int m = (n + 1) / 2;
    for (int i = 0; i < m; ++i) {
        double z = std::cos(M_PI * (static_cast<double>(i) + 0.75) / (static_cast<double>(n) + 0.5));
        double pp = 0.0;
        for (int iter = 0; iter < 60; ++iter) {
            double p1 = 1.0, p2 = 0.0;
            for (int j = 1; j <= n; ++j) {
                double p3 = p2;
                p2 = p1;
                p1 = ((2.0 * j - 1.0) * z * p2 - (j - 1.0) * p3) / static_cast<double>(j);
            }
            pp = n * (z * p1 - p2) / (z * z - 1.0);
            double dz = p1 / pp;
            z -= dz;
            if (std::abs(dz) <= 1e-15) break;
        }
        x[i] = -z;
        x[n - 1 - i] = z;
        double wi = 2.0 / ((1.0 - z * z) * pp * pp);
        w[i] = wi;
        w[n - 1 - i] = wi;
    }
}

/* ============================================================================
 * Certified MPFR Interval Bessel I_d(x)
 *
 * Since I_d(x) = (x/2)^d * sum_{m=0}^inf (x^2/4)^m / (m! (m+d)!) is strictly
 * increasing with strictly nonnegative terms for all x >= 0, d >= 0:
 *   - Lower bound at x_lo: truncate at M terms, all ops rounded MPFR_RNDD.
 *   - Upper bound at x_hi: sum M terms rounded MPFR_RNDU + analytic geometric
 *     remainder t_M / (1 - r) where r = z_hi / ((M+1)(M+d+1)) < 0.5, all ops
 *     rounded MPFR_RNDU (with 1 - r rounded MPFR_RNDD before dividing RNDU!).
 * ============================================================================ */

struct MpzBox { mpz_t z; };
struct MpfrBox { mpfr_t f; };

struct BesseliMpfrScratch {
    int prec;
    mpfr_t half, z, sum, zpow, term, rem, rat, one_m_r, hd, tmp;
    std::vector<MpzBox> denom_z; // m! * (m + d)!
    int cached_d = -1;
    int cached_M = 0;

    explicit BesseliMpfrScratch(int p) : prec(p) {
        mpfr_init2(half, prec);
        mpfr_init2(z, prec);
        mpfr_init2(sum, prec);
        mpfr_init2(zpow, prec);
        mpfr_init2(term, prec);
        mpfr_init2(rem, prec);
        mpfr_init2(rat, prec);
        mpfr_init2(one_m_r, prec);
        mpfr_init2(hd, prec);
        mpfr_init2(tmp, prec);
    }

    ~BesseliMpfrScratch() {
        for (auto &dz : denom_z) mpz_clear(dz.z);
        mpfr_clear(half); mpfr_clear(z); mpfr_clear(sum); mpfr_clear(zpow);
        mpfr_clear(term); mpfr_clear(rem); mpfr_clear(rat); mpfr_clear(one_m_r);
        mpfr_clear(hd); mpfr_clear(tmp);
    }

    void ensure_denoms(int d, int M) {
        if (cached_d == d && cached_M >= M + 1) return;
        for (auto &dz : denom_z) mpz_clear(dz.z);
        denom_z.resize(M + 1);
        mpz_t fm, fmd;
        mpz_init_set_ui(fm, 1);
        mpz_init_set_ui(fmd, 1);
        for (int k = 2; k <= d; ++k) mpz_mul_ui(fmd, fmd, static_cast<unsigned long>(k));
        for (int m = 0; m <= M; ++m) {
            if (m > 0) {
                mpz_mul_ui(fm, fm, static_cast<unsigned long>(m));
                mpz_mul_ui(fmd, fmd, static_cast<unsigned long>(m + d));
            }
            mpz_init(denom_z[m].z);
            mpz_mul(denom_z[m].z, fm, fmd);
        }
        mpz_clear(fm);
        mpz_clear(fmd);
        cached_d = d;
        cached_M = M + 1;
    }

    // Rigorous lower bound I_d(x) (x >= 0) -> out (rounded RNDD)
    void eval_lo(int d, const mpfr_t x, int M, mpfr_t out) {
        if (mpfr_zero_p(x)) {
            mpfr_set_ui(out, d == 0 ? 1u : 0u, MPFR_RNDD);
            return;
        }
        ensure_denoms(d, M);
        mpfr_div_2ui(half, x, 1, MPFR_RNDD);
        mpfr_mul(z, half, half, MPFR_RNDD);
        mpfr_set_ui(sum, 0, MPFR_RNDD);
        mpfr_set_ui(zpow, 1, MPFR_RNDD);
        for (int m = 0; m < M; ++m) {
            mpfr_div_z(term, zpow, denom_z[m].z, MPFR_RNDD);
            mpfr_add(sum, sum, term, MPFR_RNDD);
            mpfr_mul(zpow, zpow, z, MPFR_RNDD);
        }
        mpfr_pow_ui(hd, half, static_cast<unsigned long>(d), MPFR_RNDD);
        mpfr_mul(out, hd, sum, MPFR_RNDD);
    }

    // Rigorous upper bound I_d(x) (x >= 0) -> out (rounded RNDU)
    int eval_hi(int d, const mpfr_t x, int M_req, mpfr_t out) {
        if (mpfr_zero_p(x)) {
            mpfr_set_ui(out, d == 0 ? 1u : 0u, MPFR_RNDU);
            return 0;
        }
        // Automatically ensure M is large enough that geometric ratio r = z / ((M+1)(M+d+1)) < 0.5
        double xd = mpfr_get_d(x, MPFR_RNDU);
        double zd = 0.25 * xd * xd;
        int M = M_req;
        while (zd / (static_cast<double>(M + 1) * static_cast<double>(M + d + 1)) >= 0.45) {
            M += 10;
            if (M > 500) return -1;
        }
        ensure_denoms(d, M);
        mpfr_div_2ui(half, x, 1, MPFR_RNDU);
        mpfr_mul(z, half, half, MPFR_RNDU);
        mpfr_set_ui(sum, 0, MPFR_RNDU);
        mpfr_set_ui(zpow, 1, MPFR_RNDU);
        for (int m = 0; m < M; ++m) {
            mpfr_div_z(term, zpow, denom_z[m].z, MPFR_RNDU);
            mpfr_add(sum, sum, term, MPFR_RNDU);
            mpfr_mul(zpow, zpow, z, MPFR_RNDU);
        }
        // Analytic geometric tail: sum_{m>=M} z^m/(m!(m+d)!) <= t_M / (1 - r),
        // where t_M = z^M / (M!(M+d)!) and r = z / ((M+1)(M+d+1)) < 0.5
        mpfr_div_z(term, zpow, denom_z[M].z, MPFR_RNDU);
        unsigned long rden = static_cast<unsigned long>(M + 1) * static_cast<unsigned long>(M + d + 1);
        mpfr_div_ui(rat, z, rden, MPFR_RNDU);
        if (mpfr_cmp_d(rat, 0.5) >= 0) return -2;
        mpfr_ui_sub(one_m_r, 1u, rat, MPFR_RNDD); // lower bound on 1 - r
        mpfr_div(rem, term, one_m_r, MPFR_RNDU);  // upper bound on tail
        mpfr_add(sum, sum, rem, MPFR_RNDU);
        mpfr_pow_ui(hd, half, static_cast<unsigned long>(d), MPFR_RNDU);
        mpfr_mul(out, hd, sum, MPFR_RNDU);
        return 0;
    }
};

int mpfr_besseli_iv_impl(int d, double x_lo, double x_hi,
                         int prec_bits, int m_terms,
                         double &out_lo, double &out_hi) {
    if (d < 0 || x_lo < 0.0 || x_hi < x_lo) return -1;
    if (prec_bits < 64) prec_bits = 128;
    if (m_terms < 10) m_terms = 34;

    BesseliMpfrScratch sc(prec_bits);
    mpfr_t xl, xh, rl, rh;
    mpfr_init2(xl, prec_bits); mpfr_init2(xh, prec_bits);
    mpfr_init2(rl, prec_bits); mpfr_init2(rh, prec_bits);
    mpfr_set_d(xl, x_lo, MPFR_RNDD);
    mpfr_set_d(xh, x_hi, MPFR_RNDU);
    sc.eval_lo(d, xl, m_terms, rl);
    int rc = sc.eval_hi(d, xh, m_terms, rh);
    out_lo = mpfr_get_d(rl, MPFR_RNDD);
    out_hi = mpfr_get_d(rh, MPFR_RNDU);
    mpfr_clear(xl); mpfr_clear(xh); mpfr_clear(rl); mpfr_clear(rh);
    return rc;
}

int mpfr_bessel_ratios_iv_impl(double beta, int d_max, int prec_bits, int m_terms,
                               double *u_lo_out, double *u_hi_out) {
    if (beta <= 0.0 || d_max < 1) return -1;
    if (prec_bits < 64) prec_bits = 128;
    if (m_terms < 10) m_terms = 34;

    BesseliMpfrScratch sc(prec_bits);
    mpfr_t bx, i1_lo, i1_hi, id_lo, id_hi, q_lo, q_hi;
    mpfr_init2(bx, prec_bits);
    mpfr_init2(i1_lo, prec_bits); mpfr_init2(i1_hi, prec_bits);
    mpfr_init2(id_lo, prec_bits); mpfr_init2(id_hi, prec_bits);
    mpfr_init2(q_lo, prec_bits);  mpfr_init2(q_hi, prec_bits);
    mpfr_set_d(bx, beta, MPFR_RNDN);
    sc.eval_lo(1, bx, m_terms, i1_lo);
    int rc = sc.eval_hi(1, bx, m_terms, i1_hi);
    if (rc == 0) {
        u_lo_out[0] = 0.0; u_hi_out[0] = 0.0;
        u_lo_out[1] = 1.0; u_hi_out[1] = 1.0;
        for (int d = 2; d <= d_max; ++d) {
            sc.eval_lo(d, bx, m_terms, id_lo);
            rc = sc.eval_hi(d, bx, m_terms, id_hi);
            if (rc != 0) break;
            mpfr_div(q_lo, id_lo, i1_hi, MPFR_RNDD);
            mpfr_div(q_hi, id_hi, i1_lo, MPFR_RNDU);
            u_lo_out[d] = mpfr_get_d(q_lo, MPFR_RNDD);
            u_hi_out[d] = mpfr_get_d(q_hi, MPFR_RNDU);
        }
    }
    mpfr_clear(bx); mpfr_clear(i1_lo); mpfr_clear(i1_hi);
    mpfr_clear(id_lo); mpfr_clear(id_hi); mpfr_clear(q_lo); mpfr_clear(q_hi);
    return rc;
}

int certify_bessel_ratio_poly_iv_impl(
    double beta, int d_spin, int k_pow, double s_max,
    int deg, const double *coeffs,
    int n_sub, int prec_bits, int m_terms,
    double &max_deficit_out) {
    if (beta <= 0.0 || d_spin < 2 || k_pow < 1 || s_max <= 0.0 || deg < 1 || n_sub < 1) return -1;
    for (int p = 1; p <= deg; ++p) {
        if (coeffs[p] < -1e-15) return -2; // require monotone nondecreasing polynomial
    }
    if (prec_bits < 64) prec_bits = 128;
    if (m_terms < 10) m_terms = 30;

    auto &pool = ThreadPool::instance();
    int nt = pool.num_threads();
    std::vector<double> t_max(nt, 0.0);
    std::vector<int> t_rc(nt, 0);

    pool.parallel_for(n_sub, 32, [&](int tid, int64_t begin, int64_t end) {
        BesseliMpfrScratch sc_d(prec_bits);
        BesseliMpfrScratch sc_1(prec_bits);
        mpfr_t b_mp, S2_lo, S2_hi, a_mp, b_end, sqrt_b, brb, num_hi, den_lo, rat_hi, g_hi, p_lo, diff_hi, c_mp;
        mpfr_init2(b_mp, prec_bits);   mpfr_init2(S2_lo, prec_bits);
        mpfr_init2(S2_hi, prec_bits);  mpfr_init2(a_mp, prec_bits);
        mpfr_init2(b_end, prec_bits);  mpfr_init2(sqrt_b, prec_bits);
        mpfr_init2(brb, prec_bits);    mpfr_init2(num_hi, prec_bits);
        mpfr_init2(den_lo, prec_bits); mpfr_init2(rat_hi, prec_bits);
        mpfr_init2(g_hi, prec_bits);   mpfr_init2(p_lo, prec_bits);
        mpfr_init2(diff_hi, prec_bits);mpfr_init2(c_mp, prec_bits);

        mpfr_set_d(b_mp, beta, MPFR_RNDU);
        double s2_d = s_max * s_max;
        // Exact interval enclosure of s_max^2
        mpfr_t sm_mp;
        mpfr_init2(sm_mp, prec_bits);
        mpfr_set_d(sm_mp, s_max, MPFR_RNDN);
        mpfr_mul(S2_lo, sm_mp, sm_mp, MPFR_RNDD);
        mpfr_mul(S2_hi, sm_mp, sm_mp, MPFR_RNDU);
        (void)s2_d;

        std::vector<MpfrBox> c_arr(deg + 1);
        for (int p = 0; p <= deg; ++p) {
            mpfr_init2(c_arr[p].f, prec_bits);
            double cv = (p == 0) ? coeffs[0] : std::max(0.0, coeffs[p]);
            mpfr_set_d(c_arr[p].f, cv, MPFR_RNDD);
        }

        double local_max = t_max[tid];
        for (int64_t i = begin; i < end; ++i) {
            // Subinterval [a_i, b_i] covers [S^2 * i / n_sub, S^2 * (i+1) / n_sub] with zero gaps
            mpfr_mul_ui(a_mp, S2_lo, static_cast<unsigned long>(i), MPFR_RNDD);
            mpfr_div_ui(a_mp, a_mp, static_cast<unsigned long>(n_sub), MPFR_RNDD);

            mpfr_mul_ui(b_end, S2_hi, static_cast<unsigned long>(i + 1), MPFR_RNDU);
            mpfr_div_ui(b_end, b_end, static_cast<unsigned long>(n_sub), MPFR_RNDU);

            // Upper bound on g(x) at right endpoint b_end
            mpfr_sqrt(sqrt_b, b_end, MPFR_RNDU);
            mpfr_mul(brb, b_mp, sqrt_b, MPFR_RNDU);
            int rc = sc_d.eval_hi(d_spin, brb, m_terms, num_hi);
            if (rc != 0) { t_rc[tid] = rc; break; }
            sc_1.eval_lo(1, brb, m_terms, den_lo);
            mpfr_div(rat_hi, num_hi, den_lo, MPFR_RNDU);
            mpfr_pow_ui(g_hi, rat_hi, static_cast<unsigned long>(k_pow), MPFR_RNDU);

            // Lower bound on monotone polynomial P(x) at left endpoint a_mp via Horner (RNDD)
            mpfr_set(p_lo, c_arr[deg].f, MPFR_RNDD);
            for (int p = deg - 1; p >= 0; --p) {
                mpfr_mul(p_lo, p_lo, a_mp, MPFR_RNDD);
                mpfr_add(p_lo, p_lo, c_arr[p].f, MPFR_RNDD);
            }

            mpfr_sub(diff_hi, g_hi, p_lo, MPFR_RNDU);
            double dval = mpfr_get_d(diff_hi, MPFR_RNDU);
            if (dval > local_max) local_max = dval;
        }
        t_max[tid] = local_max;

        for (int p = 0; p <= deg; ++p) mpfr_clear(c_arr[p].f);
        mpfr_clear(sm_mp);
        mpfr_clear(b_mp); mpfr_clear(S2_lo); mpfr_clear(S2_hi);
        mpfr_clear(a_mp); mpfr_clear(b_end); mpfr_clear(sqrt_b);
        mpfr_clear(brb); mpfr_clear(num_hi); mpfr_clear(den_lo);
        mpfr_clear(rat_hi); mpfr_clear(g_hi); mpfr_clear(p_lo);
        mpfr_clear(diff_hi); mpfr_clear(c_mp);
    });

    for (int rc : t_rc) {
        if (rc != 0) return rc;
    }
    double best = 0.0;
    for (double v : t_max) {
        if (v > best) best = v;
    }
    max_deficit_out = best;
    return 0;
}

/* ============================================================================
 * Fast C++20 Section-1 SU(2) Quadrature Kernels (block_max_norms, sq4_r, u3_r)
 * ============================================================================ */

static inline int norm_idx(int k, int two_m) {
    int m = two_m / 2; // 1..5
    return m * (m - 1) + (k - 1);
}

int su2_block_max_norms_impl(double beta, int btype, int r1, int r2, double *norms_out_30) {
    constexpr int NU = 48;
    constexpr int NPSI = 64;
    constexpr int NGRID = NU * NPSI;
    constexpr int DMAX_Q = 24;

    std::vector<double> ug, wg;
    gauss_legendre(NU, ug, wg);
    for (double &v : wg) v *= 0.5;

    std::vector<double> cth(NU), sth(NU), cos_psi(NPSI), sin_psi(NPSI);
    for (int i = 0; i < NU; ++i) {
        cth[i] = std::sqrt(0.5 * (1.0 + ug[i]));
        sth[i] = std::sqrt(0.5 * (1.0 - ug[i]));
    }
    for (int j = 0; j < NPSI; ++j) {
        double psi = (2.0 * M_PI * j) / NPSI;
        cos_psi[j] = std::cos(psi);
        sin_psi[j] = std::sin(psi);
    }

    // Flattened 2D arrays of size NGRID = 3072 (24 KB — fits in L1 cache!)
    std::vector<double> W2D(NGRID), X0(NGRID), X1(NGRID), S2(NGRID);
    for (int i = 0; i < NU; ++i) {
        double wi = wg[i] / NPSI;
        double s2i = sth[i] * sth[i];
        for (int j = 0; j < NPSI; ++j) {
            int idx = i * NPSI + j;
            W2D[idx] = wi;
            X0[idx] = cth[i] * cos_psi[j];
            X1[idx] = cth[i] * sin_psi[j];
            S2[idx] = s2i;
        }
    }

    // Powers X0^a (a=0..10), X1^b (b=0..10), S2^c (c=0..5)
    std::vector<std::vector<double>> X0p(11, std::vector<double>(NGRID, 1.0));
    std::vector<std::vector<double>> X1p(11, std::vector<double>(NGRID, 1.0));
    std::vector<std::vector<double>> S2p(6, std::vector<double>(NGRID, 1.0));
    for (int p = 1; p <= 10; ++p) {
        for (int idx = 0; idx < NGRID; ++idx) {
            X0p[p][idx] = X0p[p - 1][idx] * X0[idx];
            X1p[p][idx] = X1p[p - 1][idx] * X1[idx];
        }
    }
    for (int p = 1; p <= 5; ++p) {
        for (int idx = 0; idx < NGRID; ++idx) {
            S2p[p][idx] = S2p[p - 1][idx] * S2[idx];
        }
    }

    double fact[15];
    fact[0] = 1.0;
    for (int i = 1; i < 15; ++i) fact[i] = fact[i - 1] * i;
    double cos2c_avg[6];
    for (int c = 0; c < 6; ++c) {
        double comb = fact[2 * c] / (fact[c] * fact[c]);
        cos2c_avg[c] = comb / std::pow(4.0, c);
    }

    // Precompute multinomial basis terms (a, b, c) for each k=1..10
    struct MonoTerm { int a, b, c; double coeff_base; };
    std::vector<std::vector<MonoTerm>> terms_by_k(11);
    for (int k = 1; k <= 10; ++k) {
        for (int a = 0; a <= k; ++a) {
            for (int bb = 0; bb <= k - a; ++bb) {
                int rem = k - a - bb;
                if (rem & 1) continue;
                int c = rem / 2;
                double cb = (fact[k] / (fact[a] * fact[bb] * fact[2 * c])) * cos2c_avg[c];
                terms_by_k[k].push_back({a, bb, c, cb});
            }
        }
    }

    // Build list of normalized weight grids w[NGRID] to evaluate
    std::vector<std::vector<double>> w_list;
    if (btype == 1) {
        for (int ir = 0; ir < 9; ++ir) {
            double r_val = (static_cast<double>(r1) * ir) / 8.0;
            std::vector<double> w(NGRID);
            double s = 0.0;
            for (int idx = 0; idx < NGRID; ++idx) {
                w[idx] = std::exp(beta * r_val * X0[idx]) * W2D[idx];
                s += w[idx];
            }
            double inv_s = 1.0 / s;
            for (int idx = 0; idx < NGRID; ++idx) w[idx] *= inv_s;
            w_list.push_back(std::move(w));
        }
    } else {
        // Chebyshev CH[d][NGRID]
        std::vector<std::vector<double>> CH(DMAX_Q + 1, std::vector<double>(NGRID, 0.0));
        std::fill(CH[1].begin(), CH[1].end(), 1.0);
        for (int idx = 0; idx < NGRID; ++idx) CH[2][idx] = 2.0 * X0[idx];
        for (int d = 3; d <= DMAX_Q; ++d) {
            for (int idx = 0; idx < NGRID; ++idx) {
                CH[d][idx] = 2.0 * X0[idx] * CH[d - 1][idx] - CH[d - 2][idx];
            }
        }
        auto make_c_arr = [&](double kappa) {
            std::vector<double> a(DMAX_Q + 1, 0.0);
            if (kappa < 1e-12) { a[1] = 1.0; return a; }
            double i1 = besseli_f64(1, kappa);
            for (int d = 1; d <= DMAX_Q; ++d) a[d] = besseli_f64(d, kappa) / i1;
            return a;
        };
        int ru_max = r1 - 1, ro_max = r2 - 1;
        for (int iru = 0; iru < 5; ++iru) {
            double ru = (static_cast<double>(ru_max) * iru) / 4.0;
            auto cu = make_c_arr(beta * ru);
            for (int iro = 0; iro < 5; ++iro) {
                double ro = (static_cast<double>(ro_max) * iro) / 4.0;
                auto co = make_c_arr(beta * ro);
                std::vector<double> p0(NGRID, 0.0);
                for (int d = 1; d <= DMAX_Q; ++d) {
                    double fac = static_cast<double>(d) * cu[d] * co[d];
                    if (std::abs(fac) < 1e-18) continue;
                    const auto &chd = CH[d];
                    for (int idx = 0; idx < NGRID; ++idx) p0[idx] += fac * chd[idx];
                }
                std::vector<double> alphas;
                if (iru == 4 && iro == 4) {
                    for (int ia = 0; ia < 37; ++ia) alphas.push_back(M_PI * ia / 36.0);
                } else {
                    alphas = {0.0, M_PI / 4.0, M_PI / 2.0, M_PI};
                }
                for (double alpha : alphas) {
                    double ca = std::cos(alpha), sa = std::sin(alpha);
                    std::vector<double> w(NGRID);
                    double s = 0.0;
                    for (int idx = 0; idx < NGRID; ++idx) {
                        // CTH * cos(PSI - alpha) = X0*ca + X1*sa
                        double ex = std::exp(beta * (X0[idx] * ca + X1[idx] * sa));
                        w[idx] = p0[idx] * ex * W2D[idx];
                        s += w[idx];
                    }
                    double inv_s = 1.0 / s;
                    for (int idx = 0; idx < NGRID; ++idx) w[idx] *= inv_s;
                    w_list.push_back(std::move(w));
                }
            }
        }
    }

    auto &pool = ThreadPool::instance();
    int nt = pool.num_threads();
    std::vector<std::vector<double>> t_best(nt, std::vector<double>(30, 0.0));

    pool.parallel_for(static_cast<int64_t>(w_list.size()), 1, [&](int tid, int64_t b0, int64_t b1) {
        std::vector<double> arr(NGRID);
        auto &loc = t_best[tid];
        for (int64_t wi = b0; wi < b1; ++wi) {
            const double *w = w_list[wi].data();
            for (int k = 1; k <= 10; ++k) {
                std::fill(arr.begin(), arr.end(), 0.0);
                for (const auto &mt : terms_by_k[k]) {
                    const double *px0 = X0p[mt.a].data();
                    const double *px1 = X1p[mt.b].data();
                    const double *ps2 = S2p[mt.c].data();
                    double mom = 0.0;
                    for (int idx = 0; idx < NGRID; ++idx) {
                        mom += w[idx] * px0[idx] * px1[idx] * ps2[idx];
                    }
                    if (std::abs(mom * cos2c_avg[mt.c]) < 1e-16) continue;
                    double scale = mt.coeff_base * mom;
                    for (int idx = 0; idx < NGRID; ++idx) {
                        arr[idx] += scale * px0[idx] * px1[idx] * ps2[idx];
                    }
                }
                for (int two_m = 2; two_m <= 10; two_m += 2) {
                    if (k > two_m) continue;
                    double p = static_cast<double>(two_m) / static_cast<double>(k);
                    double s = 0.0;
                    if (two_m == k) {
                        for (int idx = 0; idx < NGRID; ++idx) s += W2D[idx] * std::abs(arr[idx]);
                    } else if (two_m == 2 * k) {
                        for (int idx = 0; idx < NGRID; ++idx) s += W2D[idx] * arr[idx] * arr[idx];
                    } else {
                        for (int idx = 0; idx < NGRID; ++idx) s += W2D[idx] * std::pow(std::abs(arr[idx]), p);
                    }
                    double val = std::pow(s, 1.0 / p);
                    int oi = norm_idx(k, two_m);
                    if (val > loc[oi]) loc[oi] = val;
                }
            }
        }
    });

    for (int i = 0; i < 30; ++i) {
        double mx = 0.0;
        for (int t = 0; t < nt; ++t) mx = std::max(mx, t_best[t][i]);
        norms_out_30[i] = mx * 1.0005;
    }
    return 0;
}

int su2_sq4_u3_tables_impl(double beta, int n_th, int n_al, double *sq4_out_15, double *u3_out_10) {
    if (n_th < 10) n_th = 721;
    if (n_al < 5) n_al = 37;
    constexpr int KMAX = 21;

    // Precompute iv(k, beta * r) / iv(1, beta * r) for r = 0..4 and k = 0..KMAX+1
    double iv_b[KMAX + 2];
    for (int k = 0; k <= KMAX + 1; ++k) iv_b[k] = besseli_f64(k, beta);
    double u_r[5][KMAX + 1];
    for (int r = 0; r < 5; ++r) {
        if (r == 0) {
            for (int k = 1; k <= KMAX; ++k) u_r[r][k] = (k == 1) ? 1.0 : 0.0;
        } else {
            double i1 = besseli_f64(1, beta * r);
            for (int k = 1; k <= KMAX; ++k) u_r[r][k] = besseli_f64(k, beta * r) / i1;
        }
    }

    // 1. sq4_c: 15 sorted 4-tuples from {3, 4, 5}
    struct T4 { int s1, s2, s3, s4; };
    std::vector<T4> t4s;
    for (int s1 = 3; s1 <= 5; ++s1)
        for (int s2 = s1; s2 <= 5; ++s2)
            for (int s3 = s2; s3 <= 5; ++s3)
                for (int s4 = s3; s4 <= 5; ++s4)
                    t4s.push_back({s1, s2, s3, s4});

    // Precompute chi_k(th_w) for all n_th points
    std::vector<double> chis(static_cast<size_t>(n_th) * KMAX);
    for (int it = 0; it < n_th; ++it) {
        double th = (M_PI * it) / (n_th - 1);
        double *row = chis.data() + static_cast<size_t>(it) * KMAX;
        if (th < 1e-10) {
            for (int k = 1; k <= KMAX; ++k) row[k - 1] = static_cast<double>(k);
        } else if (std::abs(th - M_PI) < 1e-10) {
            for (int k = 1; k <= KMAX; ++k) row[k - 1] = ((k - 1) & 1) ? -static_cast<double>(k) : static_cast<double>(k);
        } else {
            double inv_s = 1.0 / std::sin(th);
            for (int k = 1; k <= KMAX; ++k) row[k - 1] = std::sin(k * th) * inv_s;
        }
    }

    auto &pool = ThreadPool::instance();
    pool.parallel_for(static_cast<int64_t>(t4s.size()), 1, [&](int, int64_t b0, int64_t b1) {
        for (int64_t idx = b0; idx < b1; ++idx) {
            auto t = t4s[idx];
            double zc[KMAX], nc[KMAX];
            for (int k = 1; k <= KMAX; ++k) {
                double ap = u_r[t.s1 - 1][k] * u_r[t.s2 - 1][k] * u_r[t.s3 - 1][k] * u_r[t.s4 - 1][k];
                zc[k - 1] = k * iv_b[k] * ap;
                nc[k - 1] = 0.5 * ((k - 1) * iv_b[k - 1] + (k + 1) * iv_b[k + 1]) * ap;
            }
            double best = 0.0;
            for (int it = 0; it < n_th; ++it) {
                const double *ch = chis.data() + static_cast<size_t>(it) * KMAX;
                double num = 0.0, den = 0.0;
                for (int k = 0; k < KMAX; ++k) {
                    num += nc[k] * ch[k];
                    den += zc[k] * ch[k];
                }
                double v = std::abs(num / den);
                if (v > best) best = v;
            }
            sq4_out_15[idx] = best * best * 1.0005;
        }
    });

    // 2. u3_c: 10 sorted 3-tuples from {3, 4, 5}
    struct T3 { int s1, s2, s3; };
    std::vector<T3> t3s;
    for (int s1 = 3; s1 <= 5; ++s1)
        for (int s2 = s1; s2 <= 5; ++s2)
            for (int s3 = s2; s3 <= 5; ++s3)
                t3s.push_back({s1, s2, s3});

    std::vector<double> thx, wthx, mux, wmux;
    gauss_legendre(48, thx, wthx);
    gauss_legendre(24, mux, wmux);
    constexpr int NG = 48 * 24;
    std::vector<double> ct(NG), st(NG), smu(NG), wbase(NG);
    for (int i = 0; i < 48; ++i) {
        double th = 0.5 * M_PI * (thx[i] + 1.0);
        double wth = 0.5 * M_PI * wthx[i];
        double c = std::cos(th), s = std::sin(th);
        double eb = (2.0 / M_PI) * (s * s) * std::exp(beta * c) * wth;
        for (int j = 0; j < 24; ++j) {
            int g = i * 24 + j;
            ct[g] = c;
            st[g] = s;
            smu[g] = s * mux[j];
            wbase[g] = eb * (0.5 * wmux[j]);
        }
    }

    // Precompute Chebyshev chi_d(cg) for all n_al angles & NG points? Wait: recurrence 2*cg*U_{d-1}-U_{d-2}
    // is exact, zero-trig, zero-acos/sin, and 20x faster than sin(d*acos(cg))/sin(acos(cg))!
    pool.parallel_for(static_cast<int64_t>(t3s.size()), 1, [&](int, int64_t b0, int64_t b1) {
        for (int64_t idx = b0; idx < b1; ++idx) {
            auto t = t3s[idx];
            double a3[KMAX];
            for (int k = 1; k <= KMAX; ++k) {
                a3[k - 1] = static_cast<double>(k) * u_r[t.s1 - 1][k] * u_r[t.s2 - 1][k] * u_r[t.s3 - 1][k];
            }
            double best = 0.0;
            for (int ia = 0; ia < n_al; ++ia) {
                double al = (M_PI * ia) / (n_al - 1);
                double ca = std::cos(al), sa = std::sin(al);
                double Z = 0.0, A = 0.0, B = 0.0;
                for (int g = 0; g < NG; ++g) {
                    double cg = std::clamp(ct[g] * ca + smu[g] * sa, -1.0, 1.0);
                    // Chebyshev U_{d-1}(cg) = sin(d*acos(cg))/sin(acos(cg)) via exact 3-term recurrence!
                    double u_prev = 1.0;       // d = 1
                    double u_curr = 2.0 * cg;  // d = 2
                    double F = a3[0] * u_prev + a3[1] * u_curr;
                    double two_cg = 2.0 * cg;
                    for (int k = 2; k < KMAX; ++k) {
                        double u_next = two_cg * u_curr - u_prev;
                        F += a3[k] * u_next;
                        u_prev = u_curr;
                        u_curr = u_next;
                    }
                    double wt = wbase[g] * F;
                    Z += wt;
                    A += wt * ct[g];
                    B += wt * smu[g];
                }
                double nrm = std::hypot(A / Z, B / Z);
                if (nrm > best) best = nrm;
            }
            u3_out_10[idx] = best * 1.001;
        }
    });

    return 0;
}

} // namespace ymcore
