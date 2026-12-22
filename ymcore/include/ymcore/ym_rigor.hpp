#pragma once

#include <cstdint>
#include <vector>

namespace ymcore {

double besseli_f64(int d, double x);

void gauss_legendre(int n, std::vector<double> &x, std::vector<double> &w);

int mpfr_besseli_iv_impl(int d, double x_lo, double x_hi,
                         int prec_bits, int m_terms,
                         double &out_lo, double &out_hi);

int mpfr_bessel_ratios_iv_impl(double beta, int d_max, int prec_bits, int m_terms,
                               double *u_lo_out, double *u_hi_out);

int certify_bessel_ratio_poly_iv_impl(
    double beta, int d_spin, int k_pow, double s_max,
    int deg, const double *coeffs,
    int n_sub, int prec_bits, int m_terms,
    double &max_deficit_out);

int su2_block_max_norms_impl(double beta, int btype, int r1, int r2, double *norms_out_30);
int su2_sq4_u3_tables_impl(double beta, int n_th, int n_al, double *sq4_out_15, double *u3_out_10);

}
