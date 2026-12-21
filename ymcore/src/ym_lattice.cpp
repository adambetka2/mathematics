#include "ymcore/ym_lattice.hpp"
#include "ymcore/ym_pool.hpp"

#include <algorithm>
#include <cmath>
#include <cstring>
#include <vector>

namespace ymcore {

static constexpr double kTwoPi = 6.283185307179586476925286766559;

static inline int32_t site_idx(const int32_t L[4], int x0, int x1, int x2, int x3) {
    return ((x0 * L[1] + x1) * L[2] + x2) * L[3] + x3;
}

static inline double wrap_pi(double x) {
    x = std::fmod(x + 3.14159265358979323846, kTwoPi);
    if (x < 0.0) x += kTwoPi;
    return x - 3.14159265358979323846;
}

/* ============================================================================
 * 1. Lattice Topology & Checkerboard / 2x-Blocking Setup
 * ============================================================================ */

ym_lat4_t *lat4_create_impl(int L0, int L1, int L2, int L3) {
    if (L0 < 2 || L1 < 2 || L2 < 2 || L3 < 2) return nullptr;
    auto *lat = new ym_lat4_t();
    lat->L[0] = L0; lat->L[1] = L1; lat->L[2] = L2; lat->L[3] = L3;
    lat->V = L0 * L1 * L2 * L3;
    lat->E = lat->V * 4;
    lat->n_plaq = lat->V * 6;

    lat->up.resize(static_cast<size_t>(lat->E));
    lat->dn.resize(static_cast<size_t>(lat->E));
    lat->parity.resize(static_cast<size_t>(lat->V));
    lat->even_sites.reserve(static_cast<size_t>(lat->V) / 2 + 1);
    lat->odd_sites.reserve(static_cast<size_t>(lat->V) / 2 + 1);

    for (int x0 = 0; x0 < L0; ++x0)
      for (int x1 = 0; x1 < L1; ++x1)
        for (int x2 = 0; x2 < L2; ++x2)
          for (int x3 = 0; x3 < L3; ++x3) {
              int32_t s = site_idx(lat->L, x0, x1, x2, x3);
              uint8_t par = static_cast<uint8_t>((x0 + x1 + x2 + x3) & 1);
              lat->parity[s] = par;
              if (par == 0) lat->even_sites.push_back(s);
              else lat->odd_sites.push_back(s);

              lat->up[s * 4 + 0] = site_idx(lat->L, (x0 + 1) % L0, x1, x2, x3);
              lat->up[s * 4 + 1] = site_idx(lat->L, x0, (x1 + 1) % L1, x2, x3);
              lat->up[s * 4 + 2] = site_idx(lat->L, x0, x1, (x2 + 1) % L2, x3);
              lat->up[s * 4 + 3] = site_idx(lat->L, x0, x1, x2, (x3 + 1) % L3);

              lat->dn[s * 4 + 0] = site_idx(lat->L, (x0 + L0 - 1) % L0, x1, x2, x3);
              lat->dn[s * 4 + 1] = site_idx(lat->L, x0, (x1 + L1 - 1) % L1, x2, x3);
              lat->dn[s * 4 + 2] = site_idx(lat->L, x0, x1, (x2 + L2 - 1) % L2, x3);
              lat->dn[s * 4 + 3] = site_idx(lat->L, x0, x1, x2, (x3 + L3 - 1) % L3);
          }

    lat->plq_e.resize(static_cast<size_t>(lat->n_plaq) * 4u);
    int64_t p = 0;
    for (int32_t s = 0; s < lat->V; ++s) {
        for (int mu = 0; mu < 4; ++mu) {
            int32_t smu = lat->up[s * 4 + mu];
            for (int nu = mu + 1; nu < 4; ++nu) {
                int32_t snu = lat->up[s * 4 + nu];
                lat->plq_e[p * 4 + 0] = s * 4 + mu;
                lat->plq_e[p * 4 + 1] = smu * 4 + nu;
                lat->plq_e[p * 4 + 2] = snu * 4 + mu;
                lat->plq_e[p * 4 + 3] = s * 4 + nu;
                ++p;
            }
        }
    }

    if ((L0 % 2 == 0) && (L1 % 2 == 0) && (L2 % 2 == 0) && (L3 % 2 == 0)) {
        lat->can_block2 = 1;
        for (int d = 0; d < 4; ++d) lat->Lc[d] = lat->L[d] / 2;
        lat->Vc = lat->Lc[0] * lat->Lc[1] * lat->Lc[2] * lat->Lc[3];
        lat->Ec = lat->Vc * 4;
        lat->blk_e1.resize(static_cast<size_t>(lat->Ec));
        lat->blk_e2.resize(static_cast<size_t>(lat->Ec));
        lat->cup.resize(static_cast<size_t>(lat->Ec));
        lat->cdn.resize(static_cast<size_t>(lat->Ec));
        lat->s_sym.assign(static_cast<size_t>(lat->V), 0);
        lat->site_to_sym.assign(static_cast<size_t>(lat->V), -1);

        for (int x0 = 0; x0 < L0; ++x0)
          for (int x1 = 0; x1 < L1; ++x1)
            for (int x2 = 0; x2 < L2; ++x2)
              for (int x3 = 0; x3 < L3; ++x3) {
                  int32_t s = site_idx(lat->L, x0, x1, x2, x3);
                  if (!((x0 % 2 == 0) && (x1 % 2 == 0) && (x2 % 2 == 0) && (x3 % 2 == 0))) {
                      lat->s_sym[s] = 1;
                      lat->site_to_sym[s] = static_cast<int32_t>(lat->sym_sites.size());
                      lat->sym_sites.push_back(s);
                  }
              }

        for (int x0 = 0; x0 < lat->Lc[0]; ++x0)
          for (int x1 = 0; x1 < lat->Lc[1]; ++x1)
            for (int x2 = 0; x2 < lat->Lc[2]; ++x2)
              for (int x3 = 0; x3 < lat->Lc[3]; ++x3) {
                  int32_t sc = site_idx(lat->Lc, x0, x1, x2, x3);
                  int32_t sf1 = site_idx(lat->L, 2 * x0, 2 * x1, 2 * x2, 2 * x3);
                  lat->cup[sc * 4 + 0] = site_idx(lat->Lc, (x0 + 1) % lat->Lc[0], x1, x2, x3);
                  lat->cup[sc * 4 + 1] = site_idx(lat->Lc, x0, (x1 + 1) % lat->Lc[1], x2, x3);
                  lat->cup[sc * 4 + 2] = site_idx(lat->Lc, x0, x1, (x2 + 1) % lat->Lc[2], x3);
                  lat->cup[sc * 4 + 3] = site_idx(lat->Lc, x0, x1, x2, (x3 + 1) % lat->Lc[3]);
                  lat->cdn[sc * 4 + 0] = site_idx(lat->Lc, (x0 + lat->Lc[0] - 1) % lat->Lc[0], x1, x2, x3);
                  lat->cdn[sc * 4 + 1] = site_idx(lat->Lc, x0, (x1 + lat->Lc[1] - 1) % lat->Lc[1], x2, x3);
                  lat->cdn[sc * 4 + 2] = site_idx(lat->Lc, x0, x1, (x2 + lat->Lc[2] - 1) % lat->Lc[2], x3);
                  lat->cdn[sc * 4 + 3] = site_idx(lat->Lc, x0, x1, x2, (x3 + lat->Lc[3] - 1) % lat->Lc[3]);
                  for (int mu = 0; mu < 4; ++mu) {
                      int32_t ec = sc * 4 + mu;
                      int32_t sf2 = lat->up[sf1 * 4 + mu];
                      lat->blk_e1[ec] = sf1 * 4 + mu;
                      lat->blk_e2[ec] = sf2 * 4 + mu;
                  }
              }
    } else {
        lat->can_block2 = 0;
        for (int d = 0; d < 4; ++d) lat->Lc[d] = 0;
    }

    return lat;
}

/* ============================================================================
 * 2. Initialization
 * ============================================================================ */

void lat4_su2_init_cold_impl(const ym_lat4_t *lat, double *U) {
    if (!lat || !U) return;
    for (int32_t e = 0; e < lat->E; ++e) {
        U[e * 4 + 0] = 1.0;
        U[e * 4 + 1] = 0.0;
        U[e * 4 + 2] = 0.0;
        U[e * 4 + 3] = 0.0;
    }
}

void lat4_su2_init_hot_impl(const ym_lat4_t *lat, uint64_t seed, double *U) {
    if (!lat || !U) return;
    auto &pool = ThreadPool::instance();
    pool.parallel_for(lat->E, 256, [&](int, int64_t b0, int64_t b1) {
        Rng rng;
        rng.seed(seed ^ (static_cast<uint64_t>(b0) * 0x9e3779b97f4a7c15ULL + 0x1234567ULL));
        for (int64_t e = b0; e < b1; ++e) {
            Quat q = qnorm({rng.normal(), rng.normal(), rng.normal(), rng.normal()});
            U[e * 4 + 0] = q.a; U[e * 4 + 1] = q.b; U[e * 4 + 2] = q.c; U[e * 4 + 3] = q.d;
        }
    });
}

void lat4_u1_init_cold_impl(const ym_lat4_t *lat, double *theta) {
    if (!lat || !theta) return;
    std::memset(theta, 0, static_cast<size_t>(lat->E) * sizeof(double));
}

void lat4_u1_init_hot_impl(const ym_lat4_t *lat, uint64_t seed, double *theta) {
    if (!lat || !theta) return;
    auto &pool = ThreadPool::instance();
    pool.parallel_for(lat->E, 256, [&](int, int64_t b0, int64_t b1) {
        Rng rng;
        rng.seed(seed ^ (static_cast<uint64_t>(b0) * 0xbf58476d1ce4e5b9ULL + 0x7654321ULL));
        for (int64_t e = b0; e < b1; ++e) {
            theta[e] = (2.0 * rng.uniform() - 1.0) * 3.14159265358979323846;
        }
    });
}

/* ============================================================================
 * 3. Staple Helpers & Parallel Checkerboard Heatbath / Metropolis
 * ============================================================================ */

// Returns S_sum = sum_{nu != mu} (S_fwd + S_bwd) such that sum_{p ni e} Re(U_p) = Re(U_e * S_sum)
static inline Quat su2_staple_right(const Quat *U, const ym_lat4_t *lat, int32_t s, int mu) {
    int32_t spm = lat->up[s * 4 + mu];
    Quat sum{0.0, 0.0, 0.0, 0.0};
    for (int nu = 0; nu < 4; ++nu) {
        if (nu == mu) continue;
        int32_t spn = lat->up[s * 4 + nu];
        int32_t smn = lat->dn[s * 4 + nu];
        int32_t spmn = lat->dn[spm * 4 + nu];
        // Forward: U_{s+mu,nu} * U_{s+nu,mu}^* * U_{s,nu}^*
        Quat sf = qmul(qmul(U[spm * 4 + nu], qconj(U[spn * 4 + mu])), qconj(U[s * 4 + nu]));
        // Backward: U_{s+mu-nu,nu}^* * U_{s-nu,mu}^* * U_{s-nu,nu}
        Quat sb = qmul(qmul(qconj(U[spmn * 4 + nu]), qconj(U[smn * 4 + mu])), U[smn * 4 + nu]);
        sum.a += sf.a + sb.a;
        sum.b += sf.b + sb.b;
        sum.c += sf.c + sb.c;
        sum.d += sf.d + sb.d;
    }
    return sum;
}

static inline void u1_staple_sum(const double *th, const ym_lat4_t *lat, int32_t s, int mu,
                                 double &s_re, double &s_im) {
    int32_t spm = lat->up[s * 4 + mu];
    double cr = 0.0, ci = 0.0;
    for (int nu = 0; nu < 4; ++nu) {
        if (nu == mu) continue;
        int32_t spn = lat->up[s * 4 + nu];
        int32_t smn = lat->dn[s * 4 + nu];
        int32_t spmn = lat->dn[spm * 4 + nu];
        // Plaquette angle = th[e] + phi_f, or th[e] + phi_b
        double phi_f = th[spm * 4 + nu] - th[spn * 4 + mu] - th[s * 4 + nu];
        double phi_b = -th[spmn * 4 + nu] - th[smn * 4 + mu] + th[smn * 4 + nu];
        cr += std::cos(phi_f) + std::cos(phi_b);
        ci += std::sin(phi_f) + std::sin(phi_b);
    }
    s_re = cr;
    s_im = ci;
}

static double su2_avg_plaq_internal(const ym_lat4_t *lat, const Quat *U) {
    auto &pool = ThreadPool::instance();
    const int nt = pool.num_threads();
    std::vector<double> tsum(static_cast<size_t>(nt), 0.0);
    const int32_t *pe = lat->plq_e.data();
    pool.parallel_for(lat->n_plaq, 256, [&](int tid, int64_t b0, int64_t b1) {
        double loc = 0.0;
        for (int64_t p = b0; p < b1; ++p) {
            Quat up = qmul(qmul(U[pe[p * 4 + 0]], U[pe[p * 4 + 1]]),
                           qmul(qconj(U[pe[p * 4 + 2]]), qconj(U[pe[p * 4 + 3]])));
            loc += up.a;
        }
        tsum[tid] += loc;
    });
    double tot = 0.0;
    for (double v : tsum) tot += v;
    return tot / static_cast<double>(lat->n_plaq);
}

static double u1_avg_plaq_internal(const ym_lat4_t *lat, const double *th) {
    auto &pool = ThreadPool::instance();
    const int nt = pool.num_threads();
    std::vector<double> tsum(static_cast<size_t>(nt), 0.0);
    const int32_t *pe = lat->plq_e.data();
    pool.parallel_for(lat->n_plaq, 256, [&](int tid, int64_t b0, int64_t b1) {
        double loc = 0.0;
        for (int64_t p = b0; p < b1; ++p) {
            double ang = th[pe[p * 4 + 0]] + th[pe[p * 4 + 1]] - th[pe[p * 4 + 2]] - th[pe[p * 4 + 3]];
            loc += std::cos(ang);
        }
        tsum[tid] += loc;
    });
    double tot = 0.0;
    for (double v : tsum) tot += v;
    return tot / static_cast<double>(lat->n_plaq);
}

double lat4_su2_heatbath_impl(
    const ym_lat4_t *lat, double beta, int n_hb, int n_or, uint64_t seed, double *U_raw) {

    if (!lat || !U_raw) return 0.0;
    // Copy into aligned Quat buffer for optimal cache alignment (fast for any L)
    std::vector<Quat> U(static_cast<size_t>(lat->E));
    for (int32_t e = 0; e < lat->E; ++e) {
        U[e] = {U_raw[e * 4 + 0], U_raw[e * 4 + 1], U_raw[e * 4 + 2], U_raw[e * 4 + 3]};
    }

    auto &pool = ThreadPool::instance();
    const bool even_dims = ((lat->L[0] | lat->L[1] | lat->L[2] | lat->L[3]) & 1) == 0;
    const std::vector<int32_t> *par_lists[2] = {&lat->even_sites, &lat->odd_sites};

    uint64_t sweep_tag = 0;
    for (int sw = 0; sw < n_hb; ++sw) {
        for (int mu = 0; mu < 4; ++mu) {
            if (even_dims) {
                for (int par = 0; par < 2; ++par) {
                    const auto &sites = *par_lists[par];
                    const uint64_t base_seed = seed ^ (++sweep_tag * 0x9e3779b97f4a7c15ULL);
                    pool.parallel_for(static_cast<int64_t>(sites.size()), 64, [&](int, int64_t b0, int64_t b1) {
                        Rng rng;
                        rng.seed(base_seed ^ (static_cast<uint64_t>(b0) * 0xbf58476d1ce4e5b9ULL));
                        for (int64_t i = b0; i < b1; ++i) {
                            int32_t s = sites[i];
                            Quat st = su2_staple_right(U.data(), lat, s, mu);
                            double r = std::sqrt(qdot(st, st));
                            if (r > 1e-15) {
                                Quat shat = qscale(st, 1.0 / r);
                                Quat w = su2_kp_sample(beta * r, rng);
                                U[s * 4 + mu] = qnorm(qmul(w, qconj(shat)));
                            } else {
                                U[s * 4 + mu] = su2_kp_sample(0.0, rng);
                            }
                        }
                    });
                }
            } else {
                // Odd lattice dimension: sequential sweep preserves exact detailed balance
                Rng rng;
                rng.seed(seed ^ (++sweep_tag * 0x9e3779b97f4a7c15ULL));
                for (int32_t s = 0; s < lat->V; ++s) {
                    Quat st = su2_staple_right(U.data(), lat, s, mu);
                    double r = std::sqrt(qdot(st, st));
                    if (r > 1e-15) {
                        Quat shat = qscale(st, 1.0 / r);
                        Quat w = su2_kp_sample(beta * r, rng);
                        U[s * 4 + mu] = qnorm(qmul(w, qconj(shat)));
                    } else {
                        U[s * 4 + mu] = su2_kp_sample(0.0, rng);
                    }
                }
            }
        }
        // Microcanonical overrelaxation sweeps (zero trig!)
        for (int io = 0; io < n_or; ++io) {
            for (int mu = 0; mu < 4; ++mu) {
                if (even_dims) {
                    for (int par = 0; par < 2; ++par) {
                        const auto &sites = *par_lists[par];
                        pool.parallel_for(static_cast<int64_t>(sites.size()), 64, [&](int, int64_t b0, int64_t b1) {
                            for (int64_t i = b0; i < b1; ++i) {
                                int32_t s = sites[i];
                                Quat st = su2_staple_right(U.data(), lat, s, mu);
                                double r2 = qdot(st, st);
                                if (r2 > 1e-24) {
                                    Quat vhat = qscale(qconj(st), 1.0 / std::sqrt(r2));
                                    Quat u = U[s * 4 + mu];
                                    double proj = 2.0 * qdot(u, vhat);
                                    U[s * 4 + mu] = qnorm({
                                        proj * vhat.a - u.a, proj * vhat.b - u.b,
                                        proj * vhat.c - u.c, proj * vhat.d - u.d
                                    });
                                }
                            }
                        });
                    }
                } else {
                    for (int32_t s = 0; s < lat->V; ++s) {
                        Quat st = su2_staple_right(U.data(), lat, s, mu);
                        double r2 = qdot(st, st);
                        if (r2 > 1e-24) {
                            Quat vhat = qscale(qconj(st), 1.0 / std::sqrt(r2));
                            Quat u = U[s * 4 + mu];
                            double proj = 2.0 * qdot(u, vhat);
                            U[s * 4 + mu] = qnorm({
                                proj * vhat.a - u.a, proj * vhat.b - u.b,
                                proj * vhat.c - u.c, proj * vhat.d - u.d
                            });
                        }
                    }
                }
            }
        }
    }

    double avg_p = su2_avg_plaq_internal(lat, U.data());
    for (int32_t e = 0; e < lat->E; ++e) {
        U_raw[e * 4 + 0] = U[e].a; U_raw[e * 4 + 1] = U[e].b;
        U_raw[e * 4 + 2] = U[e].c; U_raw[e * 4 + 3] = U[e].d;
    }
    return avg_p;
}

double lat4_u1_metropolis_impl(
    const ym_lat4_t *lat, double beta, int n_sweeps, int n_or, double step_size,
    uint64_t seed, double *th) {

    if (!lat || !th) return 0.0;
    auto &pool = ThreadPool::instance();
    const bool even_dims = ((lat->L[0] | lat->L[1] | lat->L[2] | lat->L[3]) & 1) == 0;
    const std::vector<int32_t> *par_lists[2] = {&lat->even_sites, &lat->odd_sites};
    if (step_size <= 0.0) step_size = std::min(3.14159265358979323846, 2.2 / std::sqrt(std::max(0.25, beta)));

    uint64_t sweep_tag = 0;
    for (int sw = 0; sw < n_sweeps; ++sw) {
        for (int mu = 0; mu < 4; ++mu) {
            if (even_dims) {
                for (int par = 0; par < 2; ++par) {
                    const auto &sites = *par_lists[par];
                    const uint64_t base_seed = seed ^ (++sweep_tag * 0x94d049bb133111ebULL);
                    pool.parallel_for(static_cast<int64_t>(sites.size()), 64, [&](int, int64_t b0, int64_t b1) {
                        Rng rng;
                        rng.seed(base_seed ^ (static_cast<uint64_t>(b0) * 0x9e3779b97f4a7c15ULL));
                        for (int64_t i = b0; i < b1; ++i) {
                            int32_t s = sites[i];
                            double sr, si;
                            u1_staple_sum(th, lat, s, mu, sr, si);
                            double old_t = th[s * 4 + mu];
                            double old_act = std::cos(old_t) * sr - std::sin(old_t) * si;
                            for (int hit = 0; hit < 4; ++hit) {
                                double cand = wrap_pi(old_t + (2.0 * rng.uniform() - 1.0) * step_size);
                                double new_act = std::cos(cand) * sr - std::sin(cand) * si;
                                double d = beta * (new_act - old_act);
                                if (d >= 0.0 || rng.uniform_open() < std::exp(d)) {
                                    old_t = cand;
                                    old_act = new_act;
                                }
                            }
                            th[s * 4 + mu] = old_t;
                        }
                    });
                }
            } else {
                Rng rng;
                rng.seed(seed ^ (++sweep_tag * 0x94d049bb133111ebULL));
                for (int32_t s = 0; s < lat->V; ++s) {
                    double sr, si;
                    u1_staple_sum(th, lat, s, mu, sr, si);
                    double old_t = th[s * 4 + mu];
                    double old_act = std::cos(old_t) * sr - std::sin(old_t) * si;
                    for (int hit = 0; hit < 4; ++hit) {
                        double cand = wrap_pi(old_t + (2.0 * rng.uniform() - 1.0) * step_size);
                        double new_act = std::cos(cand) * sr - std::sin(cand) * si;
                        double d = beta * (new_act - old_act);
                        if (d >= 0.0 || rng.uniform_open() < std::exp(d)) {
                            old_t = cand;
                            old_act = new_act;
                        }
                    }
                    th[s * 4 + mu] = old_t;
                }
            }
        }
        // Exact microcanonical overrelaxation for U(1): th' = -2*phi_st - th
        for (int io = 0; io < n_or; ++io) {
            for (int mu = 0; mu < 4; ++mu) {
                if (even_dims) {
                    for (int par = 0; par < 2; ++par) {
                        const auto &sites = *par_lists[par];
                        pool.parallel_for(static_cast<int64_t>(sites.size()), 64, [&](int, int64_t b0, int64_t b1) {
                            for (int64_t i = b0; i < b1; ++i) {
                                int32_t s = sites[i];
                                double sr, si;
                                u1_staple_sum(th, lat, s, mu, sr, si);
                                if (sr * sr + si * si > 1e-24) {
                                    double phi_min = std::atan2(-si, sr);
                                    th[s * 4 + mu] = wrap_pi(2.0 * phi_min - th[s * 4 + mu]);
                                }
                            }
                        });
                    }
                } else {
                    for (int32_t s = 0; s < lat->V; ++s) {
                        double sr, si;
                        u1_staple_sum(th, lat, s, mu, sr, si);
                        if (sr * sr + si * si > 1e-24) {
                            double phi_min = std::atan2(-si, sr);
                            th[s * 4 + mu] = wrap_pi(2.0 * phi_min - th[s * 4 + mu]);
                        }
                    }
                }
            }
        }
    }
    return u1_avg_plaq_internal(lat, th);
}

/* ============================================================================
 * 4. Exact APE Smearing, 2x RG Blocking & Reverse-Mode AD
 * ============================================================================ */

void su2_ape_step_fwd(const Quat *Uin, Quat *Uout, double *inv_r, const ym_lat4_t *lat, double alpha) {
    const double w0 = 1.0 - alpha;
    const double ws = alpha / 6.0;
    auto &pool = ThreadPool::instance();
    pool.parallel_for(lat->V, 64, [&](int, int64_t s0, int64_t s1) {
        for (int64_t s = s0; s < s1; ++s) {
            for (int mu = 0; mu < 4; ++mu) {
                int32_t e = static_cast<int32_t>(s) * 4 + mu;
                int32_t spm = lat->up[e];
                Quat M = qscale(Uin[e], w0);
                for (int nu = 0; nu < 4; ++nu) {
                    if (nu == mu) continue;
                    int32_t spn = lat->up[s * 4 + nu];
                    int32_t smn = lat->dn[s * 4 + nu];
                    int32_t spmn = lat->dn[spm * 4 + nu];
                    Quat sf = qmul(qmul(Uin[s * 4 + nu], Uin[spn * 4 + mu]), qconj(Uin[spm * 4 + nu]));
                    Quat sb = qmul(qmul(qconj(Uin[smn * 4 + nu]), Uin[smn * 4 + mu]), Uin[spmn * 4 + nu]);
                    M.a += ws * (sf.a + sb.a);
                    M.b += ws * (sf.b + sb.b);
                    M.c += ws * (sf.c + sb.c);
                    M.d += ws * (sf.d + sb.d);
                }
                double r = std::sqrt(qdot(M, M));
                double ir = (r > 1e-24) ? (1.0 / r) : 1.0;
                if (inv_r) inv_r[e] = ir;
                Uout[e] = qscale(M, ir);
            }
        }
    });
}

void su2_ape_step_bwd(const Quat *Uin, const Quat *Uout, const double *inv_r,
                      const Quat *gW, Quat *gU, const ym_lat4_t *lat, double alpha) {
    const double w0 = 1.0 - alpha;
    const double ws = alpha / 6.0;
    std::memset(gU, 0, static_cast<size_t>(lat->E) * sizeof(Quat));
    // Scatter-add gradient across links (exact deterministic order; fast even single-threaded for L<=16)
    for (int32_t s = 0; s < lat->V; ++s) {
        for (int mu = 0; mu < 4; ++mu) {
            int32_t e = s * 4 + mu;
            int32_t spm = lat->up[e];
            double dot = qdot(gW[e], Uout[e]);
            double ir = inv_r[e];
            Quat gM{
                (gW[e].a - dot * Uout[e].a) * ir,
                (gW[e].b - dot * Uout[e].b) * ir,
                (gW[e].c - dot * Uout[e].c) * ir,
                (gW[e].d - dot * Uout[e].d) * ir
            };
            gU[e] = qadd(gU[e], qscale(gM, w0));
            Quat gS = qscale(gM, ws);
            for (int nu = 0; nu < 4; ++nu) {
                if (nu == mu) continue;
                int32_t spn = lat->up[s * 4 + nu];
                int32_t smn = lat->dn[s * 4 + nu];
                int32_t spmn = lat->dn[spm * 4 + nu];
                // Forward staple: A * B * C where A=U[s,nu], B=U[s+nu,mu], C=U[s+mu,nu]^*
                int32_t eA = s * 4 + nu, eB = spn * 4 + mu, eC = spm * 4 + nu;
                Quat A = Uin[eA], B = Uin[eB], C = qconj(Uin[eC]);
                gU[eA] = qadd(gU[eA], qmul(gS, qconj(qmul(B, C))));
                gU[eB] = qadd(gU[eB], qmul(qmul(qconj(A), gS), qconj(C)));
                gU[eC] = qadd(gU[eC], qmul(qconj(gS), qmul(A, B)));
                // Backward staple: A2 * B2 * C2 where A2=U[s-nu,nu]^*, B2=U[s-nu,mu], C2=U[s+mu-nu,nu]
                int32_t eA2 = smn * 4 + nu, eB2 = smn * 4 + mu, eC2 = spmn * 4 + nu;
                Quat A2 = qconj(Uin[eA2]), B2 = Uin[eB2], C2 = Uin[eC2];
                gU[eA2] = qadd(gU[eA2], qmul(qmul(B2, C2), qconj(gS)));
                gU[eB2] = qadd(gU[eB2], qmul(qmul(qconj(A2), gS), qconj(C2)));
                gU[eC2] = qadd(gU[eC2], qmul(qconj(qmul(A2, B2)), gS));
            }
        }
    }
}

void u1_ape_step_fwd(const double *th_in, double *th_out, double *inv_r, const ym_lat4_t *lat, double alpha) {
    const double w0 = 1.0 - alpha;
    const double ws = alpha / 6.0;
    auto &pool = ThreadPool::instance();
    pool.parallel_for(lat->V, 64, [&](int, int64_t s0, int64_t s1) {
        for (int64_t s = s0; s < s1; ++s) {
            for (int mu = 0; mu < 4; ++mu) {
                int32_t e = static_cast<int32_t>(s) * 4 + mu;
                int32_t spm = lat->up[e];
                double mr = w0 * std::cos(th_in[e]);
                double mi = w0 * std::sin(th_in[e]);
                for (int nu = 0; nu < 4; ++nu) {
                    if (nu == mu) continue;
                    int32_t spn = lat->up[s * 4 + nu];
                    int32_t smn = lat->dn[s * 4 + nu];
                    int32_t spmn = lat->dn[spm * 4 + nu];
                    double af = th_in[s * 4 + nu] + th_in[spn * 4 + mu] - th_in[spm * 4 + nu];
                    double ab = -th_in[smn * 4 + nu] + th_in[smn * 4 + mu] + th_in[spmn * 4 + nu];
                    mr += ws * (std::cos(af) + std::cos(ab));
                    mi += ws * (std::sin(af) + std::sin(ab));
                }
                double r = std::hypot(mr, mi);
                double ir = (r > 1e-24) ? (1.0 / r) : 1.0;
                if (inv_r) inv_r[e] = ir;
                th_out[e] = std::atan2(mi, mr);
            }
        }
    });
}

void u1_ape_step_bwd(const double *th_in, const double *th_out, const double *inv_r,
                     const double *gW_re, const double *gW_im,
                     double *gU_re, double *gU_im, const ym_lat4_t *lat, double alpha) {
    const double w0 = 1.0 - alpha;
    const double ws = alpha / 6.0;
    std::memset(gU_re, 0, static_cast<size_t>(lat->E) * sizeof(double));
    std::memset(gU_im, 0, static_cast<size_t>(lat->E) * sizeof(double));

    // Precompute cos/sin of th_in for clean Euclidean complex AD
    std::vector<double> cr(static_cast<size_t>(lat->E)), ci(static_cast<size_t>(lat->E));
    for (int32_t e = 0; e < lat->E; ++e) {
        cr[e] = std::cos(th_in[e]);
        ci[e] = std::sin(th_in[e]);
    }
    auto cmul_add = [&](int32_t idx, double ar, double ai, double br, double bi) {
        gU_re[idx] += ar * br - ai * bi;
        gU_im[idx] += ar * bi + ai * br;
    };

    for (int32_t s = 0; s < lat->V; ++s) {
        for (int mu = 0; mu < 4; ++mu) {
            int32_t e = s * 4 + mu;
            int32_t spm = lat->up[e];
            double ur = std::cos(th_out[e]), ui = std::sin(th_out[e]);
            double dot = gW_re[e] * ur + gW_im[e] * ui;
            double ir = inv_r[e];
            double gMr = (gW_re[e] - dot * ur) * ir;
            double gMi = (gW_im[e] - dot * ui) * ir;
            gU_re[e] += w0 * gMr;
            gU_im[e] += w0 * gMi;
            double gSr = ws * gMr, gSi = ws * gMi;

            for (int nu = 0; nu < 4; ++nu) {
                if (nu == mu) continue;
                int32_t spn = lat->up[s * 4 + nu];
                int32_t smn = lat->dn[s * 4 + nu];
                int32_t spmn = lat->dn[spm * 4 + nu];
                // Fwd: A * B * conj(C)
                int32_t eA = s * 4 + nu, eB = spn * 4 + mu, eC = spm * 4 + nu;
                double bc_r = cr[eB] * cr[eC] + ci[eB] * ci[eC];
                double bc_i = ci[eB] * cr[eC] - cr[eB] * ci[eC];
                cmul_add(eA, gSr, gSi, bc_r, -bc_i);
                double ac_r = cr[eA] * cr[eC] - ci[eA] * ci[eC];
                double ac_i = -cr[eA] * ci[eC] - ci[eA] * cr[eC]; // conj(A * conj(C)) = conj(A)*C
                // Wait: d/dB Re(conj(gS)*A*B*conj(C)) -> gS * conj(A) * C
                double a_conj_c_r = cr[eA] * cr[eC] + ci[eA] * ci[eC];
                double a_conj_c_i = cr[eA] * ci[eC] - ci[eA] * cr[eC];
                (void)ac_r; (void)ac_i;
                cmul_add(eB, gSr, gSi, a_conj_c_r, a_conj_c_i);
                double ab_r = cr[eA] * cr[eB] - ci[eA] * ci[eB];
                double ab_i = cr[eA] * ci[eB] + ci[eA] * cr[eB];
                cmul_add(eC, gSr, -gSi, ab_r, ab_i);

                // Bwd: conj(A2) * B2 * C2
                int32_t eA2 = smn * 4 + nu, eB2 = smn * 4 + mu, eC2 = spmn * 4 + nu;
                double bc2_r = cr[eB2] * cr[eC2] - ci[eB2] * ci[eC2];
                double bc2_i = cr[eB2] * ci[eC2] + ci[eB2] * cr[eC2];
                cmul_add(eA2, gSr, -gSi, bc2_r, bc2_i);
                double a2c2_r = cr[eA2] * cr[eC2] + ci[eA2] * ci[eC2];
                double a2c2_i = ci[eA2] * cr[eC2] - cr[eA2] * ci[eC2]; // A2 * conj(C2)
                cmul_add(eB2, gSr, gSi, a2c2_r, a2c2_i);
                double a2b2_r = cr[eA2] * cr[eB2] + ci[eA2] * ci[eB2];
                double a2b2_i = ci[eA2] * cr[eB2] - cr[eA2] * ci[eB2]; // A2 * conj(B2)
                cmul_add(eC2, gSr, gSi, a2b2_r, a2b2_i);
            }
        }
    }
}

void lat4_su2_ape_smear_impl(
    const ym_lat4_t *lat, const double *U_in, double *U_out, int n_steps, double alpha) {
    if (!lat || !U_in || !U_out) return;
    if (n_steps <= 0) {
        if (U_out != U_in) std::memcpy(U_out, U_in, static_cast<size_t>(lat->E) * 4u * sizeof(double));
        return;
    }
    std::vector<Quat> a(static_cast<size_t>(lat->E)), b(static_cast<size_t>(lat->E));
    for (int32_t e = 0; e < lat->E; ++e) {
        a[e] = {U_in[e * 4 + 0], U_in[e * 4 + 1], U_in[e * 4 + 2], U_in[e * 4 + 3]};
    }
    for (int st = 0; st < n_steps; ++st) {
        su2_ape_step_fwd(a.data(), b.data(), nullptr, lat, alpha);
        a.swap(b);
    }
    for (int32_t e = 0; e < lat->E; ++e) {
        U_out[e * 4 + 0] = a[e].a; U_out[e * 4 + 1] = a[e].b;
        U_out[e * 4 + 2] = a[e].c; U_out[e * 4 + 3] = a[e].d;
    }
}

void lat4_u1_ape_smear_impl(
    const ym_lat4_t *lat, const double *th_in, double *th_out, int n_steps, double alpha) {
    if (!lat || !th_in || !th_out) return;
    if (n_steps <= 0) {
        if (th_out != th_in) std::memcpy(th_out, th_in, static_cast<size_t>(lat->E) * sizeof(double));
        return;
    }
    std::vector<double> a(th_in, th_in + lat->E), b(static_cast<size_t>(lat->E));
    for (int st = 0; st < n_steps; ++st) {
        u1_ape_step_fwd(a.data(), b.data(), nullptr, lat, alpha);
        a.swap(b);
    }
    std::memcpy(th_out, a.data(), static_cast<size_t>(lat->E) * sizeof(double));
}

int lat4_su2_block_2x_impl(
    const ym_lat4_t *lat, const double *U_in, int n_ape, double alpha, double *Vc_out) {
    if (!lat || !lat->can_block2 || !U_in || !Vc_out) return -1;
    std::vector<double> Usm(static_cast<size_t>(lat->E) * 4u);
    lat4_su2_ape_smear_impl(lat, U_in, Usm.data(), n_ape, alpha);
    for (int32_t ec = 0; ec < lat->Ec; ++ec) {
        int32_t e1 = lat->blk_e1[ec], e2 = lat->blk_e2[ec];
        Quat q1{Usm[e1 * 4 + 0], Usm[e1 * 4 + 1], Usm[e1 * 4 + 2], Usm[e1 * 4 + 3]};
        Quat q2{Usm[e2 * 4 + 0], Usm[e2 * 4 + 1], Usm[e2 * 4 + 2], Usm[e2 * 4 + 3]};
        Quat qc = qnorm(qmul(q1, q2));
        Vc_out[ec * 4 + 0] = qc.a; Vc_out[ec * 4 + 1] = qc.b;
        Vc_out[ec * 4 + 2] = qc.c; Vc_out[ec * 4 + 3] = qc.d;
    }
    return 0;
}

int lat4_u1_block_2x_impl(
    const ym_lat4_t *lat, const double *th_in, int n_ape, double alpha, double *thc_out) {
    if (!lat || !lat->can_block2 || !th_in || !thc_out) return -1;
    std::vector<double> thsm(static_cast<size_t>(lat->E));
    lat4_u1_ape_smear_impl(lat, th_in, thsm.data(), n_ape, alpha);
    for (int32_t ec = 0; ec < lat->Ec; ++ec) {
        thc_out[ec] = wrap_pi(thsm[lat->blk_e1[ec]] + thsm[lat->blk_e2[ec]]);
    }
    return 0;
}

/* ============================================================================
 * 5. Exact Wilson + APE Soft-Pinning Action & Reverse-Mode AD Gradient
 * ============================================================================ */

int lat4_su2_soft_pin_grad_impl(
    const ym_lat4_t *lat, const double *U_raw, const double *Vc_raw,
    double beta, double lam, int n_ape, double alpha,
    double *action_out, double *grad_out) {

    if (!lat || !U_raw) return -1;
    const int32_t E = lat->E;
    std::vector<Quat> U0(static_cast<size_t>(E));
    for (int32_t e = 0; e < E; ++e) {
        U0[e] = {U_raw[e * 4 + 0], U_raw[e * 4 + 1], U_raw[e * 4 + 2], U_raw[e * 4 + 3]};
    }

    // 1. Wilson action & Lie-algebra gradient: S_W = -beta * sum_p Re(U_p)
    double act_w = 0.0;
    if (action_out) {
        act_w = -beta * static_cast<double>(lat->n_plaq) * su2_avg_plaq_internal(lat, U0.data());
    }
    if (grad_out) {
        auto &pool = ThreadPool::instance();
        pool.parallel_for(lat->V, 64, [&](int, int64_t s0, int64_t s1) {
            for (int64_t s = s0; s < s1; ++s) {
                for (int mu = 0; mu < 4; ++mu) {
                    int32_t e = static_cast<int32_t>(s) * 4 + mu;
                    Quat st = su2_staple_right(U0.data(), lat, static_cast<int32_t>(s), mu);
                    Quat su = qmul(st, U0[e]);
                    grad_out[e * 3 + 0] = beta * su.b;
                    grad_out[e * 3 + 1] = beta * su.c;
                    grad_out[e * 3 + 2] = beta * su.d;
                }
            }
        });
    }

    // 2. Soft-pinning term: Phi_pin = -lam * sum_{ec} Re(Vc^* * B_{ec}(U))
    double act_pin = 0.0;
    if (Vc_raw && lam != 0.0 && lat->can_block2) {
        if (n_ape < 0) n_ape = 0;
        std::vector<std::vector<Quat>> levels(static_cast<size_t>(n_ape) + 1u);
        std::vector<std::vector<double>> inv_rs(static_cast<size_t>(n_ape));
        levels[0] = U0;
        for (int k = 0; k < n_ape; ++k) {
            levels[k + 1].resize(static_cast<size_t>(E));
            inv_rs[k].resize(static_cast<size_t>(E));
            su2_ape_step_fwd(levels[k].data(), levels[k + 1].data(), inv_rs[k].data(), lat, alpha);
        }
        const auto &Usm = levels[n_ape];
        std::vector<Quat> gW(static_cast<size_t>(E), {0.0, 0.0, 0.0, 0.0});
        for (int32_t ec = 0; ec < lat->Ec; ++ec) {
            int32_t e1 = lat->blk_e1[ec], e2 = lat->blk_e2[ec];
            Quat Vc{Vc_raw[ec * 4 + 0], Vc_raw[ec * 4 + 1], Vc_raw[ec * 4 + 2], Vc_raw[ec * 4 + 3]};
            Quat q1 = Usm[e1], q2 = Usm[e2];
            Quat prod = qmul(q1, q2);
            act_pin += -lam * qdot(Vc, prod);
            if (grad_out) {
                // d/dq1 (-lam <Vc, q1 q2>) = -lam * Vc * q2^*
                // d/dq2 (-lam <Vc, q1 q2>) = -lam * q1^* * Vc
                gW[e1] = qadd(gW[e1], qscale(qmul(Vc, qconj(q2)), -lam));
                gW[e2] = qadd(gW[e2], qscale(qmul(qconj(q1), Vc), -lam));
            }
        }
        if (grad_out) {
            std::vector<Quat> gPrev(static_cast<size_t>(E));
            for (int k = n_ape - 1; k >= 0; --k) {
                su2_ape_step_bwd(levels[k].data(), levels[k + 1].data(), inv_rs[k].data(),
                                 gW.data(), gPrev.data(), lat, alpha);
                gW.swap(gPrev);
            }
            for (int32_t e = 0; e < E; ++e) {
                Quat lie = qmul(qconj(U0[e]), gW[e]);
                grad_out[e * 3 + 0] += lie.b;
                grad_out[e * 3 + 1] += lie.c;
                grad_out[e * 3 + 2] += lie.d;
            }
        }
    }

    if (action_out) *action_out = act_w + act_pin;
    return 0;
}

int lat4_u1_soft_pin_grad_impl(
    const ym_lat4_t *lat, const double *th, const double *thc,
    double beta, double lam, int n_ape, double alpha,
    double *action_out, double *grad_out) {

    if (!lat || !th) return -1;
    const int32_t E = lat->E;
    double act_w = 0.0;
    if (action_out) {
        act_w = -beta * static_cast<double>(lat->n_plaq) * u1_avg_plaq_internal(lat, th);
    }
    if (grad_out) {
        auto &pool = ThreadPool::instance();
        pool.parallel_for(lat->V, 64, [&](int, int64_t s0, int64_t s1) {
            for (int64_t s = s0; s < s1; ++s) {
                for (int mu = 0; mu < 4; ++mu) {
                    int32_t e = static_cast<int32_t>(s) * 4 + mu;
                    double sr, si;
                    u1_staple_sum(th, lat, static_cast<int32_t>(s), mu, sr, si);
                    // d/dth (-beta * (cos(th)*sr - sin(th)*si)) = beta * (sin(th)*sr + cos(th)*si)
                    grad_out[e] = beta * (std::sin(th[e]) * sr + std::cos(th[e]) * si);
                }
            }
        });
    }

    double act_pin = 0.0;
    if (thc && lam != 0.0 && lat->can_block2) {
        if (n_ape < 0) n_ape = 0;
        std::vector<std::vector<double>> levels(static_cast<size_t>(n_ape) + 1u);
        std::vector<std::vector<double>> inv_rs(static_cast<size_t>(n_ape));
        levels[0].assign(th, th + E);
        for (int k = 0; k < n_ape; ++k) {
            levels[k + 1].resize(static_cast<size_t>(E));
            inv_rs[k].resize(static_cast<size_t>(E));
            u1_ape_step_fwd(levels[k].data(), levels[k + 1].data(), inv_rs[k].data(), lat, alpha);
        }
        const auto &thsm = levels[n_ape];
        std::vector<double> gWr(static_cast<size_t>(E), 0.0), gWi(static_cast<size_t>(E), 0.0);
        for (int32_t ec = 0; ec < lat->Ec; ++ec) {
            int32_t e1 = lat->blk_e1[ec], e2 = lat->blk_e2[ec];
            double diff = thsm[e1] + thsm[e2] - thc[ec];
            act_pin += -lam * std::cos(diff);
            if (grad_out) {
                double d_ang = lam * std::sin(diff);
                // Convert angular grad on z = e^{i th} into Euclidean (Re, Im) grad: (-sin*d, cos*d)
                gWr[e1] += -std::sin(thsm[e1]) * d_ang;
                gWi[e1] +=  std::cos(thsm[e1]) * d_ang;
                gWr[e2] += -std::sin(thsm[e2]) * d_ang;
                gWi[e2] +=  std::cos(thsm[e2]) * d_ang;
            }
        }
        if (grad_out) {
            std::vector<double> gPr(static_cast<size_t>(E)), gPi(static_cast<size_t>(E));
            for (int k = n_ape - 1; k >= 0; --k) {
                u1_ape_step_bwd(levels[k].data(), levels[k + 1].data(), inv_rs[k].data(),
                                gWr.data(), gWi.data(), gPr.data(), gPi.data(), lat, alpha);
                gWr.swap(gPr);
                gWi.swap(gPi);
            }
            for (int32_t e = 0; e < E; ++e) {
                grad_out[e] += -gWr[e] * std::sin(th[e]) + gWi[e] * std::cos(th[e]);
            }
        }
    }

    if (action_out) *action_out = act_w + act_pin;
    return 0;
}

/* ============================================================================
 * 6. Zero-Trig Levi-Civita DeTrkLC Coupled Langevin (SU(2) & Gate-1 U(1))
 * ============================================================================ */

int lat4_su2_deturck_lc_run_impl(
    const ym_lat4_t *lat, double beta, double lam, int n_ape, double alpha,
    const double *Vc, double dt, double kappa_dt, int n_steps, uint64_t seed,
    double *U, double *W, double *dist_out) {

    if (!lat || !U || !W || n_steps < 0) return -1;
    const int32_t V = lat->V, E = lat->E;
    const double sqrt_2dt = std::sqrt(2.0 * dt);
    const bool use_sym_only = (Vc != nullptr && lam != 0.0 && lat->can_block2);

    std::vector<double> gU(static_cast<size_t>(E) * 3u), gW(static_cast<size_t>(E) * 3u);
    std::vector<Quat> gauge(static_cast<size_t>(V));
    Rng rng;
    rng.seed(seed);

    for (int st = 0; st < n_steps; ++st) {
        lat4_su2_soft_pin_grad_impl(lat, U, Vc, beta, lam, n_ape, alpha, nullptr, gU.data());
        lat4_su2_soft_pin_grad_impl(lat, W, Vc, beta, lam, n_ape, alpha, nullptr, gW.data());

        // 1. Coupled Langevin step with ZERO-TRIG exact Levi-Civita parallel noise transport!
        for (int32_t e = 0; e < E; ++e) {
            Quat qu{U[e * 4 + 0], U[e * 4 + 1], U[e * 4 + 2], U[e * 4 + 3]};
            Quat qw{W[e * 4 + 0], W[e * 4 + 1], W[e * 4 + 2], W[e * 4 + 3]};
            double nx = rng.normal(), ny = rng.normal(), nz = rng.normal();
            Quat rel = qmul(qconj(qu), qw);
            double px, py, pz;
            lc_parallel_transport_zero_trig(rel, nx, ny, nz, px, py, pz);

            Quat du = qexp_im(-dt * gU[e * 3 + 0] + sqrt_2dt * nx,
                              -dt * gU[e * 3 + 1] + sqrt_2dt * ny,
                              -dt * gU[e * 3 + 2] + sqrt_2dt * nz);
            Quat dw = qexp_im(-dt * gW[e * 3 + 0] + sqrt_2dt * px,
                              -dt * gW[e * 3 + 1] + sqrt_2dt * py,
                              -dt * gW[e * 3 + 2] + sqrt_2dt * pz);
            Quat nqu = qnorm(qmul(qu, du));
            Quat nqw = qnorm(qmul(qw, dw));
            U[e * 4 + 0] = nqu.a; U[e * 4 + 1] = nqu.b; U[e * 4 + 2] = nqu.c; U[e * 4 + 3] = nqu.d;
            W[e * 4 + 0] = nqw.a; W[e * 4 + 1] = nqw.b; W[e * 4 + 2] = nqw.c; W[e * 4 + 3] = nqw.d;
        }

        // 2. Exact O(E) Zwanziger-DeTurck relative gauge alignment on W (preserves exact law!)
        if (kappa_dt > 0.0) {
            const double step_g = kappa_dt * dt;
            for (int32_t s = 0; s < V; ++s) {
                if (use_sym_only && !lat->s_sym[s]) {
                    gauge[s] = {1.0, 0.0, 0.0, 0.0};
                    continue;
                }
                double dx = 0.0, dy = 0.0, dz = 0.0;
                for (int mu = 0; mu < 4; ++mu) {
                    int32_t eo = s * 4 + mu;
                    Quat qu_o{U[eo * 4 + 0], U[eo * 4 + 1], U[eo * 4 + 2], U[eo * 4 + 3]};
                    Quat qw_o{W[eo * 4 + 0], W[eo * 4 + 1], W[eo * 4 + 2], W[eo * 4 + 3]};
                    // Maximize Re(g_s W_eo U_eo^*) -> grad wrt g_s = Im(W_eo U_eo^*)
                    Quat ro = qmul(qw_o, qconj(qu_o));
                    dx -= ro.b; dy -= ro.c; dz -= ro.d;

                    int32_t ei = lat->dn[eo] * 4 + mu;
                    Quat qu_i{U[ei * 4 + 0], U[ei * 4 + 1], U[ei * 4 + 2], U[ei * 4 + 3]};
                    Quat qw_i{W[ei * 4 + 0], W[ei * 4 + 1], W[ei * 4 + 2], W[ei * 4 + 3]};
                    // Maximize Re(W_ei g_s^* U_ei^*) = Re(g_s^* U_ei^* W_ei)
                    Quat ri = qmul(qconj(qu_i), qw_i);
                    dx += ri.b; dy += ri.c; dz += ri.d;
                }
                gauge[s] = qexp_im(step_g * dx, step_g * dy, step_g * dz);
            }
            for (int32_t s = 0; s < V; ++s) {
                for (int mu = 0; mu < 4; ++mu) {
                    int32_t e = s * 4 + mu;
                    int32_t spm = lat->up[e];
                    Quat qw{W[e * 4 + 0], W[e * 4 + 1], W[e * 4 + 2], W[e * 4 + 3]};
                    Quat nw = qnorm(qmul(qmul(gauge[s], qw), qconj(gauge[spm])));
                    W[e * 4 + 0] = nw.a; W[e * 4 + 1] = nw.b; W[e * 4 + 2] = nw.c; W[e * 4 + 3] = nw.d;
                }
            }
        }

        if (dist_out) {
            double d2 = 0.0;
            for (int32_t e = 0; e < E; ++e) {
                double da = U[e * 4 + 0] - W[e * 4 + 0];
                double db = U[e * 4 + 1] - W[e * 4 + 1];
                double dc = U[e * 4 + 2] - W[e * 4 + 2];
                double dd = U[e * 4 + 3] - W[e * 4 + 3];
                d2 += da * da + db * db + dc * dc + dd * dd;
            }
            dist_out[st] = std::sqrt(d2 / static_cast<double>(E));
        }
    }
    return 0;
}

int lat4_u1_deturck_lc_run_impl(
    const ym_lat4_t *lat, double beta, double lam, int n_ape, double alpha,
    const double *thc, double dt, double kappa_dt, int n_steps, uint64_t seed,
    double *thU, double *thW, double *dist_out) {

    if (!lat || !thU || !thW || n_steps < 0) return -1;
    const int32_t V = lat->V, E = lat->E;
    const double sqrt_2dt = std::sqrt(2.0 * dt);
    const bool use_sym_only = (thc != nullptr && lam != 0.0 && lat->can_block2);

    std::vector<double> gU(static_cast<size_t>(E)), gW(static_cast<size_t>(E)), gauge(static_cast<size_t>(V));
    Rng rng;
    rng.seed(seed);

    for (int st = 0; st < n_steps; ++st) {
        lat4_u1_soft_pin_grad_impl(lat, thU, thc, beta, lam, n_ape, alpha, nullptr, gU.data());
        lat4_u1_soft_pin_grad_impl(lat, thW, thc, beta, lam, n_ape, alpha, nullptr, gW.data());

        for (int32_t e = 0; e < E; ++e) {
            double n = rng.normal();
            thU[e] = wrap_pi(thU[e] - dt * gU[e] + sqrt_2dt * n);
            thW[e] = wrap_pi(thW[e] - dt * gW[e] + sqrt_2dt * n);
        }

        if (kappa_dt > 0.0) {
            const double step_g = kappa_dt * dt;
            for (int32_t s = 0; s < V; ++s) {
                if (use_sym_only && !lat->s_sym[s]) {
                    gauge[s] = 0.0;
                    continue;
                }
                double div = 0.0;
                for (int mu = 0; mu < 4; ++mu) {
                    int32_t eo = s * 4 + mu;
                    int32_t ei = lat->dn[eo] * 4 + mu;
                    div -= std::sin(thW[eo] - thU[eo]);
                    div += std::sin(thW[ei] - thU[ei]);
                }
                gauge[s] = step_g * div;
            }
            for (int32_t s = 0; s < V; ++s) {
                for (int mu = 0; mu < 4; ++mu) {
                    int32_t e = s * 4 + mu;
                    thW[e] = wrap_pi(thW[e] + gauge[s] - gauge[lat->up[e]]);
                }
            }
        }

        if (dist_out) {
            double d2 = 0.0;
            for (int32_t e = 0; e < E; ++e) {
                double d = 2.0 * std::sin(0.5 * (thU[e] - thW[e]));
                d2 += d * d;
            }
            dist_out[st] = std::sqrt(d2 / static_cast<double>(E));
        }
    }
    return 0;
}

/* ============================================================================
 * 7. Observables: Plaquette, Dislocations, Polyakov, 0++/2++ Correlators, Wilson Loops
 * ============================================================================ */

int lat4_su2_observables_impl(
    const ym_lat4_t *lat, const double *U_raw, ym_lat_obs_t *obs_out,
    double *poly_corr_out, double *glue_0pp_out, double *shear_2pp_out) {

    if (!lat || !U_raw || !obs_out) return -1;
    std::vector<Quat> U(static_cast<size_t>(lat->E));
    for (int32_t e = 0; e < lat->E; ++e) {
        U[e] = {U_raw[e * 4 + 0], U_raw[e * 4 + 1], U_raw[e * 4 + 2], U_raw[e * 4 + 3]};
    }

    const int32_t L0 = lat->L[0], L1 = lat->L[1], L2 = lat->L[2], L3 = lat->L[3];
    const int32_t V3 = L1 * L2 * L3;

    // 1. Plaquette average, negative-plaquette fraction, spatial/temporal split, and time-slice 0++/2++
    std::vector<double> slice_0pp(static_cast<size_t>(L0), 0.0);
    std::vector<double> slice_2pp(static_cast<size_t>(L0), 0.0);
    double sum_all = 0.0, sum_sp = 0.0, sum_tp = 0.0;
    int64_t n_neg = 0;

    for (int x0 = 0; x0 < L0; ++x0) {
        double s0pp = 0.0, s2pp = 0.0;
        for (int x1 = 0; x1 < L1; ++x1)
          for (int x2 = 0; x2 < L2; ++x2)
            for (int x3 = 0; x3 < L3; ++x3) {
                int32_t s = site_idx(lat->L, x0, x1, x2, x3);
                double p12 = 0.0, p13 = 0.0, p23 = 0.0;
                for (int mu = 0; mu < 4; ++mu) {
                    int32_t smu = lat->up[s * 4 + mu];
                    for (int nu = mu + 1; nu < 4; ++nu) {
                        int32_t snu = lat->up[s * 4 + nu];
                        Quat up = qmul(qmul(U[s * 4 + mu], U[smu * 4 + nu]),
                                       qmul(qconj(U[snu * 4 + mu]), qconj(U[s * 4 + nu])));
                        double v = up.a;
                        sum_all += v;
                        if (v < 0.0) ++n_neg;
                        if (mu == 0) {
                            sum_tp += v;
                        } else {
                            sum_sp += v;
                            if (mu == 1 && nu == 2) p12 = v;
                            else if (mu == 1 && nu == 3) p13 = v;
                            else if (mu == 2 && nu == 3) p23 = v;
                        }
                    }
                }
                s0pp += (p12 + p13 + p23);
                s2pp += (p12 - p13); // 2++ E-channel shear
            }
        slice_0pp[x0] = s0pp / static_cast<double>(V3);
        slice_2pp[x0] = s2pp / static_cast<double>(V3);
    }

    // 2. Polyakov loop along axis 0
    std::vector<double> poly3(static_cast<size_t>(V3), 0.0);
    double poly_sum = 0.0;
    for (int x1 = 0; x1 < L1; ++x1)
      for (int x2 = 0; x2 < L2; ++x2)
        for (int x3 = 0; x3 < L3; ++x3) {
            Quat p{1.0, 0.0, 0.0, 0.0};
            for (int x0 = 0; x0 < L0; ++x0) {
                int32_t s = site_idx(lat->L, x0, x1, x2, x3);
                p = qmul(p, U[s * 4 + 0]);
            }
            int32_t i3 = (x1 * L2 + x2) * L3 + x3;
            poly3[i3] = p.a;
            poly_sum += p.a;
        }
    double poly_re = poly_sum / static_cast<double>(V3);

    obs_out->avg_plaq = sum_all / static_cast<double>(lat->n_plaq);
    obs_out->neg_plaq_frac = static_cast<double>(n_neg) / static_cast<double>(lat->n_plaq);
    obs_out->polyakov_re = poly_re;
    obs_out->polyakov_abs = std::fabs(poly_re);
    obs_out->mean_spatial_plq = sum_sp / static_cast<double>(lat->V * 3);
    obs_out->mean_temporal_plq = sum_tp / static_cast<double>(lat->V * 3);

    if (poly_corr_out) {
        for (int r = 0; r < L1; ++r) {
            double c = 0.0;
            for (int x1 = 0; x1 < L1; ++x1)
              for (int x2 = 0; x2 < L2; ++x2)
                for (int x3 = 0; x3 < L3; ++x3) {
                    int32_t i0 = (x1 * L2 + x2) * L3 + x3;
                    int32_t ir = (((x1 + r) % L1) * L2 + x2) * L3 + x3;
                    c += poly3[i0] * poly3[ir];
                }
            poly_corr_out[r] = c / static_cast<double>(V3);
        }
    }
    if (glue_0pp_out) {
        double m0 = 0.0;
        for (double v : slice_0pp) m0 += v;
        m0 /= static_cast<double>(L0);
        for (int dt = 0; dt < L0; ++dt) {
            double c = 0.0;
            for (int t = 0; t < L0; ++t) c += (slice_0pp[t] - m0) * (slice_0pp[(t + dt) % L0] - m0);
            glue_0pp_out[dt] = c / static_cast<double>(L0);
        }
    }
    if (shear_2pp_out) {
        for (int dt = 0; dt < L0; ++dt) {
            double c = 0.0;
            for (int t = 0; t < L0; ++t) c += slice_2pp[t] * slice_2pp[(t + dt) % L0];
            shear_2pp_out[dt] = c / static_cast<double>(L0);
        }
    }
    return 0;
}

int lat4_u1_observables_impl(
    const ym_lat4_t *lat, const double *th, ym_lat_obs_t *obs_out,
    double *poly_corr_out, double *glue_0pp_out, double *shear_2pp_out) {

    if (!lat || !th || !obs_out) return -1;
    const int32_t L0 = lat->L[0], L1 = lat->L[1], L2 = lat->L[2], L3 = lat->L[3];
    const int32_t V3 = L1 * L2 * L3;

    std::vector<double> slice_0pp(static_cast<size_t>(L0), 0.0);
    std::vector<double> slice_2pp(static_cast<size_t>(L0), 0.0);
    double sum_all = 0.0, sum_sp = 0.0, sum_tp = 0.0;
    int64_t n_neg = 0;

    for (int x0 = 0; x0 < L0; ++x0) {
        double s0pp = 0.0, s2pp = 0.0;
        for (int x1 = 0; x1 < L1; ++x1)
          for (int x2 = 0; x2 < L2; ++x2)
            for (int x3 = 0; x3 < L3; ++x3) {
                int32_t s = site_idx(lat->L, x0, x1, x2, x3);
                double p12 = 0.0, p13 = 0.0, p23 = 0.0;
                for (int mu = 0; mu < 4; ++mu) {
                    int32_t smu = lat->up[s * 4 + mu];
                    for (int nu = mu + 1; nu < 4; ++nu) {
                        int32_t snu = lat->up[s * 4 + nu];
                        double ang = th[s * 4 + mu] + th[smu * 4 + nu] - th[snu * 4 + mu] - th[s * 4 + nu];
                        double v = std::cos(ang);
                        sum_all += v;
                        if (v < 0.0) ++n_neg;
                        if (mu == 0) {
                            sum_tp += v;
                        } else {
                            sum_sp += v;
                            if (mu == 1 && nu == 2) p12 = v;
                            else if (mu == 1 && nu == 3) p13 = v;
                            else if (mu == 2 && nu == 3) p23 = v;
                        }
                    }
                }
                s0pp += (p12 + p13 + p23);
                s2pp += (p12 - p13);
            }
        slice_0pp[x0] = s0pp / static_cast<double>(V3);
        slice_2pp[x0] = s2pp / static_cast<double>(V3);
    }

    std::vector<double> pr(static_cast<size_t>(V3)), pi(static_cast<size_t>(V3));
    double sr = 0.0, si = 0.0;
    for (int x1 = 0; x1 < L1; ++x1)
      for (int x2 = 0; x2 < L2; ++x2)
        for (int x3 = 0; x3 < L3; ++x3) {
            double ang = 0.0;
            for (int x0 = 0; x0 < L0; ++x0) ang += th[site_idx(lat->L, x0, x1, x2, x3) * 4 + 0];
            int32_t i3 = (x1 * L2 + x2) * L3 + x3;
            pr[i3] = std::cos(ang);
            pi[i3] = std::sin(ang);
            sr += pr[i3];
            si += pi[i3];
        }
    obs_out->avg_plaq = sum_all / static_cast<double>(lat->n_plaq);
    obs_out->neg_plaq_frac = static_cast<double>(n_neg) / static_cast<double>(lat->n_plaq);
    obs_out->polyakov_re = sr / static_cast<double>(V3);
    obs_out->polyakov_abs = std::hypot(sr, si) / static_cast<double>(V3);
    obs_out->mean_spatial_plq = sum_sp / static_cast<double>(lat->V * 3);
    obs_out->mean_temporal_plq = sum_tp / static_cast<double>(lat->V * 3);

    if (poly_corr_out) {
        for (int r = 0; r < L1; ++r) {
            double c = 0.0;
            for (int x1 = 0; x1 < L1; ++x1)
              for (int x2 = 0; x2 < L2; ++x2)
                for (int x3 = 0; x3 < L3; ++x3) {
                    int32_t i0 = (x1 * L2 + x2) * L3 + x3;
                    int32_t ir = (((x1 + r) % L1) * L2 + x2) * L3 + x3;
                    c += pr[i0] * pr[ir] + pi[i0] * pi[ir];
                }
            poly_corr_out[r] = c / static_cast<double>(V3);
        }
    }
    if (glue_0pp_out) {
        double m0 = 0.0;
        for (double v : slice_0pp) m0 += v;
        m0 /= static_cast<double>(L0);
        for (int dt = 0; dt < L0; ++dt) {
            double c = 0.0;
            for (int t = 0; t < L0; ++t) c += (slice_0pp[t] - m0) * (slice_0pp[(t + dt) % L0] - m0);
            glue_0pp_out[dt] = c / static_cast<double>(L0);
        }
    }
    if (shear_2pp_out) {
        for (int dt = 0; dt < L0; ++dt) {
            double c = 0.0;
            for (int t = 0; t < L0; ++t) c += slice_2pp[t] * slice_2pp[(t + dt) % L0];
            shear_2pp_out[dt] = c / static_cast<double>(L0);
        }
    }
    return 0;
}

int lat4_su2_wilson_loops_impl(
    const ym_lat4_t *lat, const double *U_raw,
    int n_loops, const int *R_arr, const int *T_arr, double *vals_out) {

    if (!lat || !U_raw || n_loops <= 0 || !R_arr || !T_arr || !vals_out) return -1;
    std::vector<Quat> U(static_cast<size_t>(lat->E));
    for (int32_t e = 0; e < lat->E; ++e) {
        U[e] = {U_raw[e * 4 + 0], U_raw[e * 4 + 1], U_raw[e * 4 + 2], U_raw[e * 4 + 3]};
    }
    auto &pool = ThreadPool::instance();
    const int nt = pool.num_threads();

    for (int li = 0; li < n_loops; ++li) {
        const int R = R_arr[li], T = T_arr[li];
        std::vector<double> tsum(static_cast<size_t>(nt), 0.0);
        pool.parallel_for(lat->V, 64, [&](int tid, int64_t s0, int64_t s1) {
            double loc = 0.0;
            for (int64_t s = s0; s < s1; ++s) {
                for (int mu = 0; mu < 4; ++mu) {
                    for (int nu = mu + 1; nu < 4; ++nu) {
                        // Compute both (R along mu, T along nu) and if R != T also (T along mu, R along nu)
                        int reps = (R == T) ? 1 : 2;
                        for (int rep = 0; rep < reps; ++rep) {
                            int d1 = (rep == 0) ? R : T;
                            int d2 = (rep == 0) ? T : R;
                            Quat q{1.0, 0.0, 0.0, 0.0};
                            int32_t cur = static_cast<int32_t>(s);
                            for (int k = 0; k < d1; ++k) { q = qmul(q, U[cur * 4 + mu]); cur = lat->up[cur * 4 + mu]; }
                            for (int k = 0; k < d2; ++k) { q = qmul(q, U[cur * 4 + nu]); cur = lat->up[cur * 4 + nu]; }
                            for (int k = 0; k < d1; ++k) { cur = lat->dn[cur * 4 + mu]; q = qmul(q, qconj(U[cur * 4 + mu])); }
                            for (int k = 0; k < d2; ++k) { cur = lat->dn[cur * 4 + nu]; q = qmul(q, qconj(U[cur * 4 + nu])); }
                            loc += q.a;
                        }
                    }
                }
            }
            tsum[tid] += loc;
        });
        double tot = 0.0;
        for (double v : tsum) tot += v;
        double denom = static_cast<double>(lat->V) * ((R == T) ? 6.0 : 12.0);
        vals_out[li] = tot / denom;
    }
    return 0;
}

int lat4_u1_wilson_loops_impl(
    const ym_lat4_t *lat, const double *th,
    int n_loops, const int *R_arr, const int *T_arr, double *vals_out) {

    if (!lat || !th || n_loops <= 0 || !R_arr || !T_arr || !vals_out) return -1;
    auto &pool = ThreadPool::instance();
    const int nt = pool.num_threads();

    for (int li = 0; li < n_loops; ++li) {
        const int R = R_arr[li], T = T_arr[li];
        std::vector<double> tsum(static_cast<size_t>(nt), 0.0);
        pool.parallel_for(lat->V, 64, [&](int tid, int64_t s0, int64_t s1) {
            double loc = 0.0;
            for (int64_t s = s0; s < s1; ++s) {
                for (int mu = 0; mu < 4; ++mu) {
                    for (int nu = mu + 1; nu < 4; ++nu) {
                        int reps = (R == T) ? 1 : 2;
                        for (int rep = 0; rep < reps; ++rep) {
                            int d1 = (rep == 0) ? R : T;
                            int d2 = (rep == 0) ? T : R;
                            double ang = 0.0;
                            int32_t cur = static_cast<int32_t>(s);
                            for (int k = 0; k < d1; ++k) { ang += th[cur * 4 + mu]; cur = lat->up[cur * 4 + mu]; }
                            for (int k = 0; k < d2; ++k) { ang += th[cur * 4 + nu]; cur = lat->up[cur * 4 + nu]; }
                            for (int k = 0; k < d1; ++k) { cur = lat->dn[cur * 4 + mu]; ang -= th[cur * 4 + mu]; }
                            for (int k = 0; k < d2; ++k) { cur = lat->dn[cur * 4 + nu]; ang -= th[cur * 4 + nu]; }
                            loc += std::cos(ang);
                        }
                    }
                }
            }
            tsum[tid] += loc;
        });
        double tot = 0.0;
        for (double v : tsum) tot += v;
        double denom = static_cast<double>(lat->V) * ((R == T) ? 6.0 : 12.0);
        vals_out[li] = tot / denom;
    }
    return 0;
}

} // namespace ymcore
