#pragma once

#include "ymcore/ym_api.h"
#include "ymcore/ym_quat.hpp"

#include <cstdint>
#include <vector>

struct ym_lat4_s {
    int32_t L[4];
    int32_t V = 0;           // L0 * L1 * L2 * L3
    int32_t E = 0;           // 4 * V
    int32_t n_plaq = 0;      // 6 * V
    int32_t can_block2 = 0;  // 1 if all L[mu] are even and >= 2
    int32_t Lc[4];
    int32_t Vc = 0;
    int32_t Ec = 0;

    std::vector<int32_t> up;      // [4 * V] neighbor site s + mu
    std::vector<int32_t> dn;      // [4 * V] neighbor site s - mu
    std::vector<int32_t> plq_e;   // [6 * V * 4] 4 edge indices per plaquette
    std::vector<int32_t> even_sites;
    std::vector<int32_t> odd_sites;
    std::vector<uint8_t> parity;  // [V] (x0+x1+x2+x3) & 1

    // 2x coarse-blocking tables (valid if can_block2 == 1)
    std::vector<int32_t> blk_e1;  // [Ec] first fine link of straight 2-link block
    std::vector<int32_t> blk_e2;  // [Ec] second fine link of straight 2-link block
    std::vector<int32_t> cup;     // [Ec] coarse site + mu
    std::vector<int32_t> cdn;     // [Ec] coarse site - mu
    std::vector<uint8_t> s_sym;   // [V] 1 on the 15/16 non-coarse residual-gauge sites
    std::vector<int32_t> sym_sites;
    std::vector<int32_t> site_to_sym; // [V] -1 for coarse sites, 0..N_sym-1 for residual sites
};

namespace ymcore {

ym_lat4_t *lat4_create_impl(int L0, int L1, int L2, int L3);

void lat4_su2_init_cold_impl(const ym_lat4_t *lat, double *U);
void lat4_su2_init_hot_impl(const ym_lat4_t *lat, uint64_t seed, double *U);
void lat4_u1_init_cold_impl(const ym_lat4_t *lat, double *theta);
void lat4_u1_init_hot_impl(const ym_lat4_t *lat, uint64_t seed, double *theta);

double lat4_su2_heatbath_impl(
    const ym_lat4_t *lat, double beta, int n_hb, int n_or, uint64_t seed, double *U);

double lat4_u1_metropolis_impl(
    const ym_lat4_t *lat, double beta, int n_sweeps, int n_or, double step_size,
    uint64_t seed, double *theta);

// Optional Metal GPU checkerboard SU(2) heatbath + overrelaxation (for large L >= 8)
int lat4_su2_heatbath_metal_impl(
    const ym_lat4_t *lat, double beta, int n_hb, int n_or, uint64_t seed,
    double *U, double *avg_plaq_out);

void lat4_su2_ape_smear_impl(
    const ym_lat4_t *lat, const double *U_in, double *U_out, int n_steps, double alpha);
void lat4_u1_ape_smear_impl(
    const ym_lat4_t *lat, const double *th_in, double *th_out, int n_steps, double alpha);

int lat4_su2_block_2x_impl(
    const ym_lat4_t *lat, const double *U_in, int n_ape, double alpha, double *Vc_out);
int lat4_u1_block_2x_impl(
    const ym_lat4_t *lat, const double *th_in, int n_ape, double alpha, double *thc_out);

int lat4_su2_soft_pin_grad_impl(
    const ym_lat4_t *lat, const double *U, const double *Vc,
    double beta, double lam, int n_ape, double alpha,
    double *action_out, double *grad_out);

int lat4_u1_soft_pin_grad_impl(
    const ym_lat4_t *lat, const double *th, const double *thc,
    double beta, double lam, int n_ape, double alpha,
    double *action_out, double *grad_out);

int lat4_su2_deturck_lc_run_impl(
    const ym_lat4_t *lat, double beta, double lam, int n_ape, double alpha,
    const double *Vc, double dt, double kappa_dt, int n_steps, uint64_t seed,
    double *U, double *W, double *dist_out);

int lat4_u1_deturck_lc_run_impl(
    const ym_lat4_t *lat, double beta, double lam, int n_ape, double alpha,
    const double *thc, double dt, double kappa_dt, int n_steps, uint64_t seed,
    double *thU, double *thW, double *dist_out);

int lat4_su2_observables_impl(
    const ym_lat4_t *lat, const double *U, ym_lat_obs_t *obs_out,
    double *poly_corr_out, double *glue_0pp_out, double *shear_2pp_out);

int lat4_u1_observables_impl(
    const ym_lat4_t *lat, const double *th, ym_lat_obs_t *obs_out,
    double *poly_corr_out, double *glue_0pp_out, double *shear_2pp_out);

int lat4_su2_wilson_loops_impl(
    const ym_lat4_t *lat, const double *U,
    int n_loops, const int *R_arr, const int *T_arr, double *vals_out);

int lat4_u1_wilson_loops_impl(
    const ym_lat4_t *lat, const double *th,
    int n_loops, const int *R_arr, const int *T_arr, double *vals_out);

// Internal helper shared with ym_spectral for exact APE forward/backward AD
void su2_ape_step_fwd(const Quat *Uin, Quat *Uout, double *inv_r, const ym_lat4_t *lat, double alpha);
void su2_ape_step_bwd(const Quat *Uin, const Quat *Uout, const double *inv_r,
                      const Quat *gW, Quat *gU, const ym_lat4_t *lat, double alpha);
void u1_ape_step_fwd(const double *th_in, double *th_out, double *inv_r, const ym_lat4_t *lat, double alpha);
void u1_ape_step_bwd(const double *th_in, const double *th_out, const double *inv_r,
                     const double *gW_re, const double *gW_im,
                     double *gU_re, double *gU_im, const ym_lat4_t *lat, double alpha);

} // namespace ymcore
