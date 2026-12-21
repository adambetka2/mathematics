#pragma once

#include "ymcore/ym_api.h"

#include <cstdint>
#include <vector>

namespace ymcore {

/* Hierarchical factored Wigner-6j^2 table for O(1)-overhead L1-cache contraction:
 * Groups nonzero tuples (j0,j1,j2,j3,j4,j5) by (j0,j1,j2) -> (j3,j4) -> (j5, w). */
struct Wigner6jTable {
    int dm = 0;
    struct G012 { int j0, j1, j2; int beg34, end34; };
    struct G34  { int j3, j4; int beg5, end5; };
    std::vector<G012> g012;
    std::vector<G34>  g34;
    std::vector<uint8_t> j5;
    std::vector<double>  w5;
    int64_t n_nz = 0;

    // Flat CG[i][j][k] (1 if triangle & parity satisfied, 0 otherwise)
    std::vector<double> cg; // [dm * dm * dm]

    void build(int dmax, bool exact_gmp = true, bool abelianize = false);

    inline double contract6(const double *e0, const double *e1, const double *e2,
                            const double *e3, const double *e4, const double *e5) const noexcept {
        double tot = 0.0;
        for (const auto &a : g012) {
            double p012 = e0[a.j0] * e1[a.j1] * e2[a.j2];
            if (p012 == 0.0) continue;
            double s012 = 0.0;
            for (int i34 = a.beg34; i34 < a.end34; ++i34) {
                const auto &b = g34[i34];
                double p34 = e3[b.j3] * e4[b.j4];
                if (p34 == 0.0) continue;
                double s5 = 0.0;
                for (int k = b.beg5; k < b.end5; ++k) {
                    s5 += w5[k] * e5[j5[k]];
                }
                s012 += p34 * s5;
            }
            tot += p012 * s012;
        }
        return tot;
    }

    // Compute marginal vector M3[j3] = sum_{j0,j1,j2,j4,j5} w * e0*e1*e2*e4*e5 in ONE pass!
    inline void margin_e3(const double *e0, const double *e1, const double *e2,
                          const double *e4, const double *e5, double *M3_out) const noexcept {
        for (int j = 0; j < dm; ++j) M3_out[j] = 0.0;
        for (const auto &a : g012) {
            double p012 = e0[a.j0] * e1[a.j1] * e2[a.j2];
            if (p012 == 0.0) continue;
            for (int i34 = a.beg34; i34 < a.end34; ++i34) {
                const auto &b = g34[i34];
                double p4 = p012 * e4[b.j4];
                if (p4 == 0.0) continue;
                double s5 = 0.0;
                for (int k = b.beg5; k < b.end5; ++k) {
                    s5 += w5[k] * e5[j5[k]];
                }
                M3_out[b.j3] += p4 * s5;
            }
        }
    }

    // Compute marginal vector M0[j0] = sum_{j1..j5} w * e1*e2*e3*e4*e5 in ONE pass!
    inline void margin_e0(const double *e1, const double *e2,
                          const double *e3, const double *e4, const double *e5,
                          double *M0_out) const noexcept {
        for (int j = 0; j < dm; ++j) M0_out[j] = 0.0;
        for (const auto &a : g012) {
            double p12 = e1[a.j1] * e2[a.j2];
            if (p12 == 0.0) continue;
            double s012 = 0.0;
            for (int i34 = a.beg34; i34 < a.end34; ++i34) {
                const auto &b = g34[i34];
                double p34 = e3[b.j3] * e4[b.j4];
                if (p34 == 0.0) continue;
                double s5 = 0.0;
                for (int k = b.beg5; k < b.end5; ++k) {
                    s5 += w5[k] * e5[j5[k]];
                }
                s012 += p34 * s5;
            }
            M0_out[a.j0] += p12 * s012;
        }
    }
};

int64_t wigner6j_count_impl(int dmax);
int wigner6j_build_impl(int dmax, int exact_gmp, int32_t *idx_out_6, double *w_lo_out, double *w_hi_out);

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
    int32_t bfs_mode = 0);

int section4_controls_impl(
    double beta_su2,
    const double c_tup[3],
    ym_section4_res_t *res_out);

} // namespace ymcore
