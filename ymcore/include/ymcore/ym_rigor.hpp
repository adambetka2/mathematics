#pragma once

#include <cstdint>
#include <vector>

namespace ymcore {

/* Fast double-precision modified Bessel I_d(x) (exact power series + asymptotic,
 * accurate to < 1e-15 for all x >= 0, d >= 0). */
double besseli_f64(int d, double x);

/* Gauss-Legendre nodes x in (-1, 1) and weights w (sum w = 2). */
void gauss_legendre(int n, std::vector<double> &x, std::vector<double> &w);

/* Certified MPFR interval Bessel I_d([x_lo, x_hi]) -> [out_lo, out_hi]. */
int mpfr_besseli_iv_impl(int d, double x_lo, double x_hi,
                         int prec_bits, int m_terms,
                         double &out_lo, double &out_hi);

/* Certified MPFR interval ratios u_d(beta) = I_d(beta) / I_1(beta), d = 0..d_max. */
int mpfr_bessel_ratios_iv_impl(double beta, int d_max, int prec_bits, int m_terms,
                               double *u_lo_out, double *u_hi_out);

/* Multithreaded MPFR interval certification of
 * max_{x in [0, s_max^2]} ( (I_d(beta*sqrt(x))/I_1(beta*sqrt(x)))^k_pow - P(x) ). */
int certify_bessel_ratio_poly_iv_impl(
    double beta, int d_spin, int k_pow, double s_max,
    int deg, const double *coeffs,
    int n_sub, int prec_bits, int m_terms,
    double &max_deficit_out);

/* Fast C++ Section-1 SU(2) quadrature helpers */
int su2_block_max_norms_impl(double beta, int btype, int r1, int r2, double *norms_out_30);
int su2_sq4_u3_tables_impl(double beta, int n_th, int n_al, double *sq4_out_15, double *u3_out_10);

} // namespace ymcore
