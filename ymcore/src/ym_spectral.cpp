#include "ymcore/ym_spectral.hpp"
#include "ymcore/ym_pool.hpp"
#include "ymcore/ym_transfer.hpp"

#define ACCELERATE_NEW_LAPACK
#include <Accelerate/Accelerate.h>

#include <algorithm>
#include <chrono>
#include <cmath>
#include <complex>
#include <cstring>
#include <fenv.h>
#include <functional>
#include <vector>

namespace ymcore {

/* ============================================================================
 * 1. Apple Accelerate AMX Dense Eigensolvers & Rigorous Certified Enclosures
 * ============================================================================ */

int spec_sym_eig_f64_impl(
    int32_t n, const double *A_rowmajor,
    double *evals_out, double *evecs_rowmajor_out,
    double *cert_radii_out) {

    if (n <= 0 || !A_rowmajor || !evals_out) return -1;
    // LAPACK column-major copy of symmetric A (A == A^T so row-major == col-major!)
    std::vector<double> workA(A_rowmajor, A_rowmajor + static_cast<size_t>(n) * n);
    __LAPACK_int N = n, lda = n, info = 0;
    char jobz = (evecs_rowmajor_out || cert_radii_out) ? 'V' : 'N';
    char uplo = 'U';

    double wkopt = 0.0;
    __LAPACK_int iwkopt = 0, lwork = -1, liwork = -1;
    dsyevd_(&jobz, &uplo, &N, workA.data(), &lda, evals_out,
            &wkopt, &lwork, &iwkopt, &liwork, &info);
    if (info != 0) return -2;

    lwork = static_cast<__LAPACK_int>(wkopt) + 1;
    liwork = iwkopt + 1;
    std::vector<double> work(static_cast<size_t>(lwork));
    std::vector<__LAPACK_int> iwork(static_cast<size_t>(liwork));
    dsyevd_(&jobz, &uplo, &N, workA.data(), &lda, evals_out,
            work.data(), &lwork, iwork.data(), &liwork, &info);
    if (info != 0) return -3;

    // workA columns are orthonormal eigenvectors v_j (workA[j*n + i] = (v_j)_i)
    if (evecs_rowmajor_out) {
        // Store eigenvectors as columns of evecs_rowmajor_out: V[i, j] = (v_j)_i
        for (int32_t i = 0; i < n; ++i)
            for (int32_t j = 0; j < n; ++j)
                evecs_rowmajor_out[static_cast<size_t>(i) * n + j] = workA[static_cast<size_t>(j) * n + i];
    }

    // Rigorous Bauer-Fike / Krylov-Bogolyubov residual radius:
    // For any symmetric A and unit vector v_j, dist(lam_j, spec(A)) <= ||A v_j - lam_j v_j||_2 / ||v_j||_2.
    if (cert_radii_out) {
        const double eps_mach = 2.2204460492503131e-16;
        // Compute ||A||_F for rigorous rounding margin
        double frob2 = 0.0;
        for (size_t k = 0; k < static_cast<size_t>(n) * n; ++k) frob2 += A_rowmajor[k] * A_rowmajor[k];
        double frob_A = std::sqrt(frob2);
        double rnd_guard = static_cast<double>(n + 4) * eps_mach * (frob_A + 1.0);

        auto &pool = ThreadPool::instance();
        pool.parallel_for(n, 8, [&](int, int64_t j0, int64_t j1) {
            for (int64_t j = j0; j < j1; ++j) {
                const double *v = workA.data() + static_cast<size_t>(j) * n;
                double lam = evals_out[j];
                double r2 = 0.0, v2 = 0.0;
                for (int32_t i = 0; i < n; ++i) {
                    const double *row = A_rowmajor + static_cast<size_t>(i) * n;
                    double av = 0.0;
                    for (int32_t k = 0; k < n; ++k) av += row[k] * v[k];
                    double diff = av - lam * v[i];
                    r2 += diff * diff;
                    v2 += v[i] * v[i];
                }
                double vnorm = std::sqrt(std::max(1e-30, v2));
                cert_radii_out[j] = (std::sqrt(r2) + rnd_guard) / std::max(1e-15, vnorm - static_cast<double>(n) * eps_mach);
            }
        });
    }
    return 0;
}

int spec_gevp_f64_impl(
    int32_t n, const double *A_rowmajor, const double *B_rowmajor,
    double *evals_out, double *evecs_rowmajor_out) {

    if (n <= 0 || !A_rowmajor || !B_rowmajor || !evals_out) return -1;
    std::vector<double> workA(A_rowmajor, A_rowmajor + static_cast<size_t>(n) * n);
    std::vector<double> workB(B_rowmajor, B_rowmajor + static_cast<size_t>(n) * n);
    __LAPACK_int itype = 1, N = n, lda = n, ldb = n, info = 0;
    char jobz = evecs_rowmajor_out ? 'V' : 'N';
    char uplo = 'U';

    double wkopt = 0.0;
    __LAPACK_int iwkopt = 0, lwork = -1, liwork = -1;
    dsygvd_(&itype, &jobz, &uplo, &N, workA.data(), &lda, workB.data(), &ldb,
            evals_out, &wkopt, &lwork, &iwkopt, &liwork, &info);
    if (info != 0) return -2;

    lwork = static_cast<__LAPACK_int>(wkopt) + 1;
    liwork = iwkopt + 1;
    std::vector<double> work(static_cast<size_t>(lwork));
    std::vector<__LAPACK_int> iwork(static_cast<size_t>(liwork));
    dsygvd_(&itype, &jobz, &uplo, &N, workA.data(), &lda, workB.data(), &ldb,
            evals_out, work.data(), &lwork, iwork.data(), &liwork, &info);
    if (info != 0) return static_cast<int>(info);

    if (evecs_rowmajor_out) {
        for (int32_t i = 0; i < n; ++i)
            for (int32_t j = 0; j < n; ++j)
                evecs_rowmajor_out[static_cast<size_t>(i) * n + j] = workA[static_cast<size_t>(j) * n + i];
    }
    return 0;
}

int spec_cert_spd_f64_impl(
    int32_t n, const double *A_rowmajor, double shift_mu,
    int32_t *is_spd_out, double *cert_lam_min_lb_out, double *frob_err_ub_out) {

    if (n <= 0 || !A_rowmajor || !is_spd_out) return -1;
    // Form S = A - shift_mu * I (column-major == row-major since symmetric)
    std::vector<double> L(static_cast<size_t>(n) * n);
    for (int32_t i = 0; i < n; ++i)
        for (int32_t j = 0; j < n; ++j) {
            double v = 0.5 * (A_rowmajor[static_cast<size_t>(i) * n + j] +
                              A_rowmajor[static_cast<size_t>(j) * n + i]);
            if (i == j) v -= shift_mu;
            L[static_cast<size_t>(j) * n + i] = v;
        }

    __LAPACK_int N = n, lda = n, info = 0;
    char uplo = 'L';
    dpotrf_(&uplo, &N, L.data(), &lda, &info);
    if (info != 0) {
        *is_spd_out = 0;
        if (cert_lam_min_lb_out) *cert_lam_min_lb_out = -1e300;
        if (frob_err_ub_out) *frob_err_ub_out = 1e300;
        return 0;
    }

    // Zero strict upper triangle of L (column-major: j > i)
    for (int32_t j = 0; j < n; ++j)
        for (int32_t i = 0; i < j; ++i)
            L[static_cast<size_t>(j) * n + i] = 0.0;

    // Rigorous residual ||L L^T - (A - mu I)||_F using Weyl's inequality:
    // Since L L^T >= 0 exactly in R and A - mu I = L L^T + E, lam_min(A) >= mu - ||E||_F!
    double err2 = 0.0, normL2 = 0.0;
    for (size_t k = 0; k < L.size(); ++k) normL2 += L[k] * L[k];
    const double eps_mach = 2.2204460492503131e-16;
    double guard_per_entry = static_cast<double>(n + 4) * eps_mach * (normL2 + 1.0);

    for (int32_t i = 0; i < n; ++i) {
        for (int32_t j = 0; j <= i; ++j) {
            double sum = 0.0;
            for (int32_t k = 0; k <= j; ++k) {
                sum += L[static_cast<size_t>(k) * n + i] * L[static_cast<size_t>(k) * n + j];
            }
            double target = 0.5 * (A_rowmajor[static_cast<size_t>(i) * n + j] +
                                   A_rowmajor[static_cast<size_t>(j) * n + i]);
            if (i == j) target -= shift_mu;
            double d = std::fabs(sum - target) + guard_per_entry;
            err2 += (i == j) ? (d * d) : (2.0 * d * d);
        }
    }
    double frob_ub = std::sqrt(err2) * (1.0 + 1e-12);
    double lam_lb = shift_mu - frob_ub;

    *is_spd_out = (lam_lb > 0.0) ? 1 : 0;
    if (cert_lam_min_lb_out) *cert_lam_min_lb_out = lam_lb;
    if (frob_err_ub_out) *frob_err_ub_out = frob_ub;
    return 0;
}

int spec_dobrushin_cert_dense_f64_impl(
    int32_t n, const double *C_rowmajor, ym_dobrushin_cert_t *out) {

    if (n <= 0 || !C_rowmajor || !out) return -1;
    std::vector<int32_t> indptr(static_cast<size_t>(n) + 1u, 0);
    std::vector<int32_t> indices;
    std::vector<double> data;
    indices.reserve(static_cast<size_t>(n) * n);
    data.reserve(static_cast<size_t>(n) * n);

    double max_row = 0.0;
    std::vector<double> col_sums(static_cast<size_t>(n), 0.0);
    const double guard = 1.0 + 4.0 * static_cast<double>(n) * 2.2204460492503131e-16;

    for (int32_t i = 0; i < n; ++i) {
        double rs = 0.0;
        for (int32_t j = 0; j < n; ++j) {
            double v = std::fabs(C_rowmajor[static_cast<size_t>(i) * n + j]);
            if (v > 0.0) {
                indices.push_back(j);
                data.push_back(v);
                rs += v;
                col_sums[j] += v;
            }
        }
        indptr[i + 1] = static_cast<int32_t>(indices.size());
        if (rs > max_row) max_row = rs;
    }
    double max_col = 0.0;
    for (double cs : col_sums) if (cs > max_col) max_col = cs;

    double rho_cw = 0.0;
    if (!data.empty()) {
        std::vector<double> u(static_cast<size_t>(n));
        collatz_wielandt_f64_impl(n, indptr.data(), indices.data(), data.data(),
                                  50, 40, 1e-10, 1, u.data(), &rho_cw);
    }

    out->norm_1_ub = max_col * guard;
    out->norm_inf_ub = max_row * guard;
    out->rho_cw_ub = std::min({rho_cw, out->norm_1_ub, out->norm_inf_ub});
    out->contracts = (out->rho_cw_ub < 1.0) ? 1 : 0;
    return 0;
}

/* ============================================================================
 * 2. Matrix-Free Full-Reorthogonalized Lanczos & Conjugate Gradient
 * ============================================================================ */

static void lanczos_symmetric_op(
    int32_t n,
    const std::function<void(const double *, double *)> &matvec,
    const std::function<void(double *)> &project,
    int32_t max_iters, double tol, uint64_t seed,
    double &lam_min_out, double &lam_max_out,
    double &res_min_out, double &res_max_out,
    std::vector<double> *vmin_out = nullptr) {

    const int32_t m_max = std::min<int32_t>(std::max<int32_t>(4, max_iters), n);
    std::vector<double> Q(static_cast<size_t>(m_max) * n, 0.0);
    std::vector<double> w(static_cast<size_t>(n), 0.0);
    std::vector<double> alpha(static_cast<size_t>(m_max), 0.0);
    std::vector<double> beta(static_cast<size_t>(m_max), 0.0);

    Rng rng;
    rng.seed(seed);
    double *q0 = Q.data();
    for (int32_t i = 0; i < n; ++i) q0[i] = rng.normal();
    if (project) project(q0);
    double nrm = 0.0;
    for (int32_t i = 0; i < n; ++i) nrm += q0[i] * q0[i];
    nrm = std::sqrt(std::max(1e-30, nrm));
    for (int32_t i = 0; i < n; ++i) q0[i] /= nrm;

    int32_t m = 0;
    for (int32_t k = 0; k < m_max; ++k) {
        const double *qk = Q.data() + static_cast<size_t>(k) * n;
        matvec(qk, w.data());
        if (project) project(w.data());

        double ak = 0.0;
        for (int32_t i = 0; i < n; ++i) ak += qk[i] * w[i];
        alpha[k] = ak;

        // Full double modified Gram-Schmidt reorthogonalization (eliminates ghost Ritz values!)
        for (int pass = 0; pass < 2; ++pass) {
            for (int32_t j = 0; j <= k; ++j) {
                const double *qj = Q.data() + static_cast<size_t>(j) * n;
                double dot = 0.0;
                for (int32_t i = 0; i < n; ++i) dot += qj[i] * w[i];
                for (int32_t i = 0; i < n; ++i) w[i] -= dot * qj[i];
            }
        }
        if (project) project(w.data());

        double bk = 0.0;
        for (int32_t i = 0; i < n; ++i) bk += w[i] * w[i];
        bk = std::sqrt(bk);
        m = k + 1;
        if (k + 1 < m_max) {
            beta[k] = bk;
            if (bk < tol * 1e-3 + 1e-14) break;
            double *qnext = Q.data() + static_cast<size_t>(k + 1) * n;
            double inv = 1.0 / bk;
            for (int32_t i = 0; i < n; ++i) qnext[i] = w[i] * inv;
        }
    }

    // Solve m x m tridiagonal matrix T via Accelerate dsyevd_
    std::vector<double> T(static_cast<size_t>(m) * m, 0.0);
    for (int32_t i = 0; i < m; ++i) {
        T[static_cast<size_t>(i) * m + i] = alpha[i];
        if (i + 1 < m) {
            T[static_cast<size_t>(i) * m + (i + 1)] = beta[i];
            T[static_cast<size_t>(i + 1) * m + i] = beta[i];
        }
    }
    std::vector<double> evals(static_cast<size_t>(m)), evecs(static_cast<size_t>(m) * m);
    spec_sym_eig_f64_impl(m, T.data(), evals.data(), evecs.data(), nullptr);

    lam_min_out = evals[0];
    lam_max_out = evals[m - 1];

    // Reconstruct extreme Ritz vectors and compute EXACT residuals ||A v - lam v||_2!
    auto check_ritz = [&](int32_t ridx, std::vector<double> *save_v) -> double {
        std::vector<double> v(static_cast<size_t>(n), 0.0), Av(static_cast<size_t>(n), 0.0);
        for (int32_t k = 0; k < m; ++k) {
            double c = evecs[static_cast<size_t>(k) * m + ridx];
            const double *qk = Q.data() + static_cast<size_t>(k) * n;
            for (int32_t i = 0; i < n; ++i) v[i] += c * qk[i];
        }
        if (project) project(v.data());
        double vn = 0.0;
        for (int32_t i = 0; i < n; ++i) vn += v[i] * v[i];
        vn = std::sqrt(std::max(1e-30, vn));
        for (int32_t i = 0; i < n; ++i) v[i] /= vn;
        matvec(v.data(), Av.data());
        if (project) project(Av.data());
        double lam = evals[ridx];
        double r2 = 0.0;
        for (int32_t i = 0; i < n; ++i) {
            double d = Av[i] - lam * v[i];
            r2 += d * d;
        }
        if (save_v) *save_v = std::move(v);
        return std::sqrt(r2);
    };

    res_min_out = check_ritz(0, vmin_out);
    res_max_out = check_ritz(m - 1, nullptr);
}

int spec_lanczos_csr_f64_impl(
    int32_t n, const int32_t *indptr, const int32_t *indices, const double *data,
    int32_t max_iters, double tol, uint64_t seed,
    double *lam_min_out, double *lam_max_out,
    double *res_min_out, double *res_max_out) {

    if (n <= 0 || !indptr || !indices || !data || !lam_min_out || !lam_max_out) return -1;
    auto &pool = ThreadPool::instance();
    auto mv = [&](const double *x, double *y) {
        pool.parallel_for(n, 4096, [&](int, int64_t r0, int64_t r1) {
            for (int64_t r = r0; r < r1; ++r) {
                double s = 0.0;
                for (int32_t p = indptr[r]; p < indptr[r + 1]; ++p) s += data[p] * x[indices[p]];
                y[r] = s;
            }
        });
    };
    double lmin = 0.0, lmax = 0.0, rmin = 0.0, rmax = 0.0;
    lanczos_symmetric_op(n, mv, nullptr, max_iters, tol, seed, lmin, lmax, rmin, rmax);
    *lam_min_out = lmin;
    *lam_max_out = lmax;
    if (res_min_out) *res_min_out = rmin;
    if (res_max_out) *res_max_out = rmax;
    return 0;
}

int spec_cg_csr_f64_impl(
    int32_t n, const int32_t *indptr, const int32_t *indices, const double *data,
    const double *rhs, double *x, int32_t max_iters, double tol,
    int32_t *iters_out, double *rel_res_out) {

    if (n <= 0 || !indptr || !indices || !data || !rhs || !x) return -1;
    auto &pool = ThreadPool::instance();
    auto mv = [&](const double *v, double *y) {
        pool.parallel_for(n, 4096, [&](int, int64_t r0, int64_t r1) {
            for (int64_t r = r0; r < r1; ++r) {
                double s = 0.0;
                for (int32_t p = indptr[r]; p < indptr[r + 1]; ++p) s += data[p] * v[indices[p]];
                y[r] = s;
            }
        });
    };

    std::vector<double> r(static_cast<size_t>(n)), p(static_cast<size_t>(n)), Ap(static_cast<size_t>(n));
    mv(x, Ap.data());
    double b2 = 0.0, rr = 0.0;
    for (int32_t i = 0; i < n; ++i) {
        b2 += rhs[i] * rhs[i];
        r[i] = rhs[i] - Ap[i];
        p[i] = r[i];
        rr += r[i] * r[i];
    }
    double bn = std::sqrt(std::max(1e-30, b2));
    int32_t it = 0;
    for (; it < max_iters && std::sqrt(rr) > tol * bn; ++it) {
        mv(p.data(), Ap.data());
        double pAp = 0.0;
        for (int32_t i = 0; i < n; ++i) pAp += p[i] * Ap[i];
        if (pAp <= 1e-30) break;
        double a = rr / pAp;
        double rr_new = 0.0;
        for (int32_t i = 0; i < n; ++i) {
            x[i] += a * p[i];
            r[i] -= a * Ap[i];
            rr_new += r[i] * r[i];
        }
        double b = rr_new / std::max(1e-30, rr);
        for (int32_t i = 0; i < n; ++i) p[i] = r[i] + b * p[i];
        rr = rr_new;
    }
    if (iters_out) *iters_out = it;
    if (rel_res_out) *rel_res_out = std::sqrt(rr) / bn;
    return 0;
}

/* ============================================================================
 * 3. Exact Nonlinear Levi-Civita Conditional Hessian (SU(2) vs Gate-1 U(1))
 * ============================================================================ */

static void su2_gauge_div_sym(const Quat *U, const double *v, double *omega, const ym_lat4_t *lat) {
    const int32_t V = lat->V;
    std::memset(omega, 0, static_cast<size_t>(V) * 3u * sizeof(double));
    for (int32_t s = 0; s < V; ++s) {
        if (!lat->s_sym[s]) continue;
        double rx = 0.0, ry = 0.0, rz = 0.0;
        for (int mu = 0; mu < 4; ++mu) {
            int32_t eo = s * 4 + mu;
            int32_t ei = lat->dn[eo] * 4 + mu;
            double ax, ay, az;
            qad_vec(U[eo], v[eo * 3 + 0], v[eo * 3 + 1], v[eo * 3 + 2], ax, ay, az);
            rx += ax - v[ei * 3 + 0];
            ry += ay - v[ei * 3 + 1];
            rz += az - v[ei * 3 + 2];
        }
        omega[s * 3 + 0] = rx; omega[s * 3 + 1] = ry; omega[s * 3 + 2] = rz;
    }
}

static void su2_gauge_grad_sym(const Quat *U, const double *omega, double *v, const ym_lat4_t *lat) {
    const int32_t V = lat->V;
    for (int32_t s = 0; s < V; ++s) {
        for (int mu = 0; mu < 4; ++mu) {
            int32_t e = s * 4 + mu;
            int32_t sp = lat->up[e];
            double ax = 0.0, ay = 0.0, az = 0.0;
            if (lat->s_sym[s]) {
                qad_conj_vec(U[e], omega[s * 3 + 0], omega[s * 3 + 1], omega[s * 3 + 2], ax, ay, az);
            }
            if (lat->s_sym[sp]) {
                ax -= omega[sp * 3 + 0]; ay -= omega[sp * 3 + 1]; az -= omega[sp * 3 + 2];
            }
            v[e * 3 + 0] = ax; v[e * 3 + 1] = ay; v[e * 3 + 2] = az;
        }
    }
}

static void su2_proj_hor(const Quat *U, double *v, const ym_lat4_t *lat) {
    const int32_t n = lat->V * 3, E3 = lat->E * 3;
    std::vector<double> rhs(static_cast<size_t>(n)), sol(static_cast<size_t>(n), 0.0);
    std::vector<double> r(static_cast<size_t>(n)), p(static_cast<size_t>(n)), Ap(static_cast<size_t>(n));
    std::vector<double> tmp_e(static_cast<size_t>(E3));

    su2_gauge_div_sym(U, v, rhs.data(), lat);
    r = rhs;
    p = rhs;
    double rr = 0.0;
    for (int32_t i = 0; i < n; ++i) rr += r[i] * r[i];
    if (rr < 1e-28) return;
    for (int it = 0; it < 120; ++it) {
        su2_gauge_grad_sym(U, p.data(), tmp_e.data(), lat);
        su2_gauge_div_sym(U, tmp_e.data(), Ap.data(), lat);
        double pAp = 0.0;
        for (int32_t i = 0; i < n; ++i) pAp += p[i] * Ap[i];
        if (pAp < 1e-30) break;
        double a = rr / pAp, rr_new = 0.0;
        for (int32_t i = 0; i < n; ++i) {
            sol[i] += a * p[i];
            r[i] -= a * Ap[i];
            rr_new += r[i] * r[i];
        }
        if (rr_new < 1e-26) break;
        double b = rr_new / rr;
        for (int32_t i = 0; i < n; ++i) p[i] = r[i] + b * p[i];
        rr = rr_new;
    }
    su2_gauge_grad_sym(U, sol.data(), tmp_e.data(), lat);
    for (int32_t i = 0; i < E3; ++i) v[i] -= tmp_e[i];
}

int spec_su2_cond_hessian_impl(
    const ym_lat4_t *lat, const double *U_raw, const double *Vc_raw,
    double beta, double lam, int32_t n_ape, double alpha,
    int32_t lanczos_iters, int32_t compute_theta, uint64_t seed,
    ym_cond_hess_res_t *res_out) {

    if (!lat || !lat->can_block2 || !U_raw || !Vc_raw || !res_out || beta <= 0.0) return -1;
    auto t0 = std::chrono::steady_clock::now();
    std::memset(res_out, 0, sizeof(*res_out));

    const int32_t E = lat->E, E3 = E * 3;
    std::vector<Quat> U(static_cast<size_t>(E));
    for (int32_t e = 0; e < E; ++e) {
        U[e] = {U_raw[e * 4 + 0], U_raw[e * 4 + 1], U_raw[e * 4 + 2], U_raw[e * 4 + 3]};
    }

    // Rescaled action S_unit = S / beta = S_W(beta=1) + (lam/beta) * Phi_pin
    // So Bakry-Emery operator on S^3 (Ric = 2) is H_BE = (2/beta)*I + H_LC(S_unit)
    const double lam_unit = lam / beta;
    const double ric_over_beta = 2.0 / beta;

    std::vector<double> g0(static_cast<size_t>(E3));
    lat4_su2_soft_pin_grad_impl(lat, U_raw, Vc_raw, 1.0, lam_unit, n_ape, alpha, nullptr, g0.data());

    std::vector<double> Up(static_cast<size_t>(E) * 4u);
    std::vector<double> gp(static_cast<size_t>(E3)), gm(static_cast<size_t>(E3));

    auto hess_mv = [&](const double *v, double *out) {
        double vn2 = 0.0;
        for (int32_t i = 0; i < E3; ++i) vn2 += v[i] * v[i];
        if (vn2 < 1e-30) {
            std::memset(out, 0, static_cast<size_t>(E3) * sizeof(double));
            return;
        }
        double eps = 1e-6 / std::sqrt(vn2 / static_cast<double>(E));
        for (int32_t e = 0; e < E; ++e) {
            Quat qp = qmul(U[e], qexp_im(eps * v[e * 3 + 0], eps * v[e * 3 + 1], eps * v[e * 3 + 2]));
            Up[e * 4 + 0] = qp.a; Up[e * 4 + 1] = qp.b; Up[e * 4 + 2] = qp.c; Up[e * 4 + 3] = qp.d;
        }
        lat4_su2_soft_pin_grad_impl(lat, Up.data(), Vc_raw, 1.0, lam_unit, n_ape, alpha, nullptr, gp.data());
        for (int32_t e = 0; e < E; ++e) {
            Quat qm = qmul(U[e], qexp_im(-eps * v[e * 3 + 0], -eps * v[e * 3 + 1], -eps * v[e * 3 + 2]));
            Up[e * 4 + 0] = qm.a; Up[e * 4 + 1] = qm.b; Up[e * 4 + 2] = qm.c; Up[e * 4 + 3] = qm.d;
        }
        lat4_su2_soft_pin_grad_impl(lat, Up.data(), Vc_raw, 1.0, lam_unit, n_ape, alpha, nullptr, gm.data());

        double inv2e = 0.5 / eps;
        for (int32_t e = 0; e < E; ++e) {
            double vx = v[e * 3 + 0], vy = v[e * 3 + 1], vz = v[e * 3 + 2];
            double gx = g0[e * 3 + 0], gy = g0[e * 3 + 1], gz = g0[e * 3 + 2];
            // Exact Levi-Civita connection +(v x grad S_unit) cancels skew Lie-bracket piece!
            double cx = vy * gz - vz * gy;
            double cy = vz * gx - vx * gz;
            double cz = vx * gy - vy * gx;
            out[e * 3 + 0] = (gp[e * 3 + 0] - gm[e * 3 + 0]) * inv2e + cx + ric_over_beta * vx;
            out[e * 3 + 1] = (gp[e * 3 + 1] - gm[e * 3 + 1]) * inv2e + cy + ric_over_beta * vy;
            out[e * 3 + 2] = (gp[e * 3 + 2] - gm[e * 3 + 2]) * inv2e + cz + ric_over_beta * vz;
        }
        su2_proj_hor(U.data(), out, lat);
    };

    auto proj = [&](double *v) { su2_proj_hor(U.data(), v, lat); };

    // Live symmetry self-test: |<x, H y> - <H x, y>| / (||x|| ||H y||)
    {
        Rng rng;
        rng.seed(seed ^ 0x55AA1234ULL);
        std::vector<double> x(static_cast<size_t>(E3)), y(static_cast<size_t>(E3));
        std::vector<double> Hx(static_cast<size_t>(E3)), Hy(static_cast<size_t>(E3));
        for (int32_t i = 0; i < E3; ++i) { x[i] = rng.normal(); y[i] = rng.normal(); }
        proj(x.data()); proj(y.data());
        hess_mv(x.data(), Hx.data());
        hess_mv(y.data(), Hy.data());
        double xHy = 0.0, Hxy = 0.0, xn = 0.0, hyn = 0.0;
        for (int32_t i = 0; i < E3; ++i) {
            xHy += x[i] * Hy[i]; Hxy += Hx[i] * y[i];
            xn += x[i] * x[i]; hyn += Hy[i] * Hy[i];
        }
        res_out->sym_err = std::fabs(xHy - Hxy) / std::max(1e-30, std::sqrt(xn * hyn));
    }

    int32_t n_it = (lanczos_iters > 0) ? lanczos_iters : 45;
    lanczos_symmetric_op(E3, hess_mv, proj, n_it, 1e-10, seed,
                         res_out->lam_min_hor, res_out->lam_max_hor,
                         res_out->res_min, res_out->res_max);
    res_out->strictly_convex = ((res_out->lam_min_hor - res_out->res_min) > 0.0) ? 1 : 0;

    // Optional gauge-invariant power iteration for theta_BE = lam_max(F^* H_BE^{-2} F)
    if (compute_theta && res_out->strictly_convex) {
        const int32_t Ec = lat->Ec, Ec3 = Ec * 3;
        std::vector<Quat> Vc(static_cast<size_t>(Ec));
        for (int32_t ec = 0; ec < Ec; ++ec) {
            Vc[ec] = {Vc_raw[ec * 4 + 0], Vc_raw[ec * 4 + 1], Vc_raw[ec * 4 + 2], Vc_raw[ec * 4 + 3]};
        }
        // Apply F: coarse tangent xi [Ec3] -> fine horizontal vector (d/ds|_{0} grad_U Phi_pin(U, Vc e^{s xi}))
        auto apply_F = [&](const double *xi, double *f_out) {
            double xn2 = 0.0;
            for (int32_t i = 0; i < Ec3; ++i) xn2 += xi[i] * xi[i];
            if (xn2 < 1e-30) { std::memset(f_out, 0, static_cast<size_t>(E3) * sizeof(double)); return; }
            double eps = 1e-6 / std::sqrt(xn2 / static_cast<double>(Ec));
            std::vector<double> Vp(static_cast<size_t>(Ec) * 4u), Vm(static_cast<size_t>(Ec) * 4u);
            for (int32_t ec = 0; ec < Ec; ++ec) {
                Quat qp = qmul(Vc[ec], qexp_im(eps * xi[ec * 3], eps * xi[ec * 3 + 1], eps * xi[ec * 3 + 2]));
                Quat qm = qmul(Vc[ec], qexp_im(-eps * xi[ec * 3], -eps * xi[ec * 3 + 1], -eps * xi[ec * 3 + 2]));
                Vp[ec * 4] = qp.a; Vp[ec * 4 + 1] = qp.b; Vp[ec * 4 + 2] = qp.c; Vp[ec * 4 + 3] = qp.d;
                Vm[ec * 4] = qm.a; Vm[ec * 4 + 1] = qm.b; Vm[ec * 4 + 2] = qm.c; Vm[ec * 4 + 3] = qm.d;
            }
            lat4_su2_soft_pin_grad_impl(lat, U_raw, Vp.data(), 0.0, lam_unit, n_ape, alpha, nullptr, gp.data());
            lat4_su2_soft_pin_grad_impl(lat, U_raw, Vm.data(), 0.0, lam_unit, n_ape, alpha, nullptr, gm.data());
            double inv2e = 0.5 / eps;
            for (int32_t i = 0; i < E3; ++i) f_out[i] = (gp[i] - gm[i]) * inv2e;
            proj(f_out);
        };
        // Adjoint F^*: fine vector w [E3] -> coarse tangent [Ec3] via exact directional derivative of <Vc, B(U)>!
        // Note: <w, F xi> = d/dt|_{t=0} d/ds|_{s=0} Phi_pin(U e^{t w}, Vc e^{s xi})!
        auto apply_FT = [&](const double *w, double *xi_out) {
            double wn2 = 0.0;
            for (int32_t i = 0; i < E3; ++i) wn2 += w[i] * w[i];
            if (wn2 < 1e-30) { std::memset(xi_out, 0, static_cast<size_t>(Ec3) * sizeof(double)); return; }
            double eps = 1e-6 / std::sqrt(wn2 / static_cast<double>(E));
            std::vector<double> Bp(static_cast<size_t>(Ec) * 4u), Bm(static_cast<size_t>(Ec) * 4u);
            for (int32_t e = 0; e < E; ++e) {
                Quat qp = qmul(U[e], qexp_im(eps * w[e * 3], eps * w[e * 3 + 1], eps * w[e * 3 + 2]));
                Up[e * 4] = qp.a; Up[e * 4 + 1] = qp.b; Up[e * 4 + 2] = qp.c; Up[e * 4 + 3] = qp.d;
            }
            lat4_su2_block_2x_impl(lat, Up.data(), n_ape, alpha, Bp.data());
            for (int32_t e = 0; e < E; ++e) {
                Quat qm = qmul(U[e], qexp_im(-eps * w[e * 3], -eps * w[e * 3 + 1], -eps * w[e * 3 + 2]));
                Up[e * 4] = qm.a; Up[e * 4 + 1] = qm.b; Up[e * 4 + 2] = qm.c; Up[e * 4 + 3] = qm.d;
            }
            lat4_su2_block_2x_impl(lat, Up.data(), n_ape, alpha, Bm.data());
            double fac = -lam_unit * (0.5 / eps);
            for (int32_t ec = 0; ec < Ec; ++ec) {
                Quat dB{Bp[ec * 4] - Bm[ec * 4], Bp[ec * 4 + 1] - Bm[ec * 4 + 1],
                        Bp[ec * 4 + 2] - Bm[ec * 4 + 2], Bp[ec * 4 + 3] - Bm[ec * 4 + 3]};
                Quat lie = qmul(qconj(Vc[ec]), dB);
                xi_out[ec * 3 + 0] = fac * lie.b;
                xi_out[ec * 3 + 1] = fac * lie.c;
                xi_out[ec * 3 + 2] = fac * lie.d;
            }
        };
        auto solve_H = [&](const double *rhs, std::vector<double> &sol) {
            sol.assign(static_cast<size_t>(E3), 0.0);
            std::vector<double> r(rhs, rhs + E3), p = r, Ap(static_cast<size_t>(E3));
            double rr = 0.0;
            for (double v : r) rr += v * v;
            double r0 = std::sqrt(std::max(1e-30, rr));
            for (int it = 0; it < 150 && std::sqrt(rr) > 1e-8 * r0; ++it) {
                hess_mv(p.data(), Ap.data());
                double pAp = 0.0;
                for (int32_t i = 0; i < E3; ++i) pAp += p[i] * Ap[i];
                if (pAp <= 1e-30) break;
                double a = rr / pAp, rr_new = 0.0;
                for (int32_t i = 0; i < E3; ++i) {
                    sol[i] += a * p[i]; r[i] -= a * Ap[i]; rr_new += r[i] * r[i];
                }
                double b = rr_new / rr;
                for (int32_t i = 0; i < E3; ++i) p[i] = r[i] + b * p[i];
                rr = rr_new;
            }
        };

        Rng rng;
        rng.seed(seed ^ 0xABCDEF01ULL);
        std::vector<double> xi(static_cast<size_t>(Ec3)), fvec(static_cast<size_t>(E3));
        std::vector<double> u1, u2;
        for (int32_t i = 0; i < Ec3; ++i) xi[i] = rng.normal();
        double theta_est = 0.0;
        for (int it = 0; it < 12; ++it) {
            double nrm = 0.0;
            for (double v : xi) nrm += v * v;
            nrm = std::sqrt(std::max(1e-30, nrm));
            for (double &v : xi) v /= nrm;
            apply_F(xi.data(), fvec.data());
            solve_H(fvec.data(), u1);
            double u1_n2 = 0.0;
            for (double v : u1) u1_n2 += v * v;
            theta_est = u1_n2;
            solve_H(u1.data(), u2);
            apply_FT(u2.data(), xi.data());
        }
        res_out->theta_be = theta_est;
    }

    res_out->wall_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    return 0;
}

static void u1_proj_hor(double *v, const ym_lat4_t *lat) {
    const int32_t V = lat->V, E = lat->E;
    auto div_sym = [&](const double *x, double *om) {
        std::memset(om, 0, static_cast<size_t>(V) * sizeof(double));
        for (int32_t s = 0; s < V; ++s) {
            if (!lat->s_sym[s]) continue;
            double r = 0.0;
            for (int mu = 0; mu < 4; ++mu) r += x[s * 4 + mu] - x[lat->dn[s * 4 + mu] * 4 + mu];
            om[s] = r;
        }
    };
    auto grad_sym = [&](const double *om, double *x) {
        for (int32_t s = 0; s < V; ++s)
            for (int mu = 0; mu < 4; ++mu) {
                int32_t e = s * 4 + mu;
                x[e] = (lat->s_sym[s] ? om[s] : 0.0) - (lat->s_sym[lat->up[e]] ? om[lat->up[e]] : 0.0);
            }
    };
    std::vector<double> rhs(static_cast<size_t>(V)), sol(static_cast<size_t>(V), 0.0);
    std::vector<double> r(static_cast<size_t>(V)), p(static_cast<size_t>(V)), Ap(static_cast<size_t>(V));
    std::vector<double> tmp(static_cast<size_t>(E));
    div_sym(v, rhs.data());
    r = rhs; p = rhs;
    double rr = 0.0;
    for (double x : r) rr += x * x;
    if (rr < 1e-28) return;
    for (int it = 0; it < 120; ++it) {
        grad_sym(p.data(), tmp.data());
        div_sym(tmp.data(), Ap.data());
        double pAp = 0.0;
        for (int32_t i = 0; i < V; ++i) pAp += p[i] * Ap[i];
        if (pAp < 1e-30) break;
        double a = rr / pAp, rr_new = 0.0;
        for (int32_t i = 0; i < V; ++i) { sol[i] += a * p[i]; r[i] -= a * Ap[i]; rr_new += r[i] * r[i]; }
        if (rr_new < 1e-26) break;
        double b = rr_new / rr;
        for (int32_t i = 0; i < V; ++i) p[i] = r[i] + b * p[i];
        rr = rr_new;
    }
    grad_sym(sol.data(), tmp.data());
    for (int32_t i = 0; i < E; ++i) v[i] -= tmp[i];
}

int spec_u1_cond_hessian_impl(
    const ym_lat4_t *lat, const double *th, const double *thc,
    double beta, double lam, int32_t n_ape, double alpha,
    int32_t lanczos_iters, int32_t compute_theta, uint64_t seed,
    ym_cond_hess_res_t *res_out) {

    if (!lat || !lat->can_block2 || !th || !thc || !res_out || beta <= 0.0) return -1;
    auto t0 = std::chrono::steady_clock::now();
    std::memset(res_out, 0, sizeof(*res_out));

    const int32_t E = lat->E;
    const double lam_unit = lam / beta;
    // Gate-1 contrast: U(1) = S^1 is FLAT (Ric = 0!)
    std::vector<double> tp(static_cast<size_t>(E)), gp(static_cast<size_t>(E)), gm(static_cast<size_t>(E));

    auto proj = [&](double *v) { u1_proj_hor(v, lat); };
    auto hess_mv = [&](const double *v, double *out) {
        double vn2 = 0.0;
        for (int32_t i = 0; i < E; ++i) vn2 += v[i] * v[i];
        if (vn2 < 1e-30) { std::memset(out, 0, static_cast<size_t>(E) * sizeof(double)); return; }
        double eps = 1e-6 / std::sqrt(vn2 / static_cast<double>(E));
        for (int32_t e = 0; e < E; ++e) tp[e] = th[e] + eps * v[e];
        lat4_u1_soft_pin_grad_impl(lat, tp.data(), thc, 1.0, lam_unit, n_ape, alpha, nullptr, gp.data());
        for (int32_t e = 0; e < E; ++e) tp[e] = th[e] - eps * v[e];
        lat4_u1_soft_pin_grad_impl(lat, tp.data(), thc, 1.0, lam_unit, n_ape, alpha, nullptr, gm.data());
        double inv2e = 0.5 / eps;
        for (int32_t e = 0; e < E; ++e) out[e] = (gp[e] - gm[e]) * inv2e;
        proj(out);
    };

    {
        Rng rng; rng.seed(seed ^ 0x11223344ULL);
        std::vector<double> x(static_cast<size_t>(E)), y(static_cast<size_t>(E));
        std::vector<double> Hx(static_cast<size_t>(E)), Hy(static_cast<size_t>(E));
        for (int32_t i = 0; i < E; ++i) { x[i] = rng.normal(); y[i] = rng.normal(); }
        proj(x.data()); proj(y.data());
        hess_mv(x.data(), Hx.data()); hess_mv(y.data(), Hy.data());
        double xHy = 0.0, Hxy = 0.0, xn = 0.0, hyn = 0.0;
        for (int32_t i = 0; i < E; ++i) {
            xHy += x[i] * Hy[i]; Hxy += Hx[i] * y[i]; xn += x[i] * x[i]; hyn += Hy[i] * Hy[i];
        }
        res_out->sym_err = std::fabs(xHy - Hxy) / std::max(1e-30, std::sqrt(xn * hyn));
    }

    int32_t n_it = (lanczos_iters > 0) ? lanczos_iters : 45;
    lanczos_symmetric_op(E, hess_mv, proj, n_it, 1e-10, seed,
                         res_out->lam_min_hor, res_out->lam_max_hor,
                         res_out->res_min, res_out->res_max);
    res_out->strictly_convex = ((res_out->lam_min_hor - res_out->res_min) > 0.0) ? 1 : 0;
    (void)compute_theta;

    res_out->wall_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    return 0;
}

/* ============================================================================
 * 4. Zero-MC 4D Infinite-Volume Floquet-Bloch UV Dispersion Solver
 * ============================================================================ */

using Cplx = std::complex<double>;

static void hermitian_eig_zheevd(int32_t n, std::vector<Cplx> &A_colmajor, std::vector<double> &evals, bool need_vecs) {
    evals.resize(static_cast<size_t>(n));
    __LAPACK_int N = n, lda = n, info = 0;
    char jobz = need_vecs ? 'V' : 'N';
    char uplo = 'U';
    __LAPACK_double_complex wkopt{};
    double rwkopt = 0.0;
    __LAPACK_int iwkopt = 0, lwork = -1, lrwork = -1, liwork = -1;
    zheevd_(&jobz, &uplo, &N, reinterpret_cast<__LAPACK_double_complex *>(A_colmajor.data()), &lda,
            evals.data(), &wkopt, &lwork, &rwkopt, &lrwork, &iwkopt, &liwork, &info);
    lwork = static_cast<__LAPACK_int>(std::real(wkopt)) + 1;
    lrwork = static_cast<__LAPACK_int>(rwkopt) + 1;
    liwork = iwkopt + 1;
    std::vector<__LAPACK_double_complex> work(static_cast<size_t>(lwork));
    std::vector<double> rwork(static_cast<size_t>(lrwork));
    std::vector<__LAPACK_int> iwork(static_cast<size_t>(liwork));
    zheevd_(&jobz, &uplo, &N, reinterpret_cast<__LAPACK_double_complex *>(A_colmajor.data()), &lda,
            evals.data(), work.data(), &lwork, rwork.data(), &lrwork, iwork.data(), &liwork, &info);
}

int spec_bloch_uv_dispersion_impl(
    int32_t Nk, int32_t n_ape, double alpha, double lam, ym_bloch_uv_res_t *res_out) {

    if (Nk < 2 || !res_out) return -1;
    auto t0 = std::chrono::steady_clock::now();

    // Build all momenta in [-pi/2, pi/2]^4 (exploit parity symmetry k_mu >= 0 -> 16x fewer points!)
    // On [0, pi/2], grid points k_j = (pi/2) * j / (Nk - 1) for j = 0 .. Nk - 1
    std::vector<std::array<double, 4>> klist;
    klist.reserve(static_cast<size_t>(Nk) * Nk * Nk * Nk);
    for (int i0 = 0; i0 < Nk; ++i0)
      for (int i1 = 0; i1 < Nk; ++i1)
        for (int i2 = 0; i2 < Nk; ++i2)
          for (int i3 = 0; i3 < Nk; ++i3) {
              double s = 1.57079632679489661923 / static_cast<double>(Nk - 1);
              klist.push_back({i0 * s, i1 * s, i2 * s, i3 * s});
          }

    auto &pool = ThreadPool::instance();
    const int nt = pool.num_threads();
    std::vector<double> t_c0(static_cast<size_t>(nt), 1e300);
    std::vector<double> t_ts(static_cast<size_t>(nt), 0.0);
    std::vector<double> t_th(static_cast<size_t>(nt), 0.0);

    pool.parallel_for(static_cast<int64_t>(klist.size()), 4, [&](int tid, int64_t b0, int64_t b1) {
        double loc_c0 = t_c0[tid], loc_ts = t_ts[tid], loc_th = t_th[tid];
        std::vector<Cplx> d_curl(96 * 64), D_nc(15 * 64), S_one(64 * 64), S_tot(64 * 64), S_tmp(64 * 64);
        std::vector<Cplx> B_str(4 * 64), B_k(4 * 64), H(64 * 64), BB(4 * 4);
        std::vector<double> evals64, evals4;

        for (int64_t ki = b0; ki < b1; ++ki) {
            const auto &k4 = klist[ki];
            Cplx ph_up[4], ph_dn[4];
            for (int mu = 0; mu < 4; ++mu) {
                ph_up[mu] = std::polar(1.0, k4[mu]);
                ph_dn[mu] = std::conj(ph_up[mu]);
            }
            auto sh_site = [](int s, int mu) -> int { return s ^ (1 << (3 - mu)); };

            // 1. 96 x 64 curl d_k (row-major [p * 64 + e])
            std::fill(d_curl.begin(), d_curl.end(), Cplx(0.0, 0.0));
            int p = 0;
            for (int s = 0; s < 16; ++s)
                for (int mu = 0; mu < 4; ++mu) {
                    int smu = sh_site(s, mu);
                    for (int nu = mu + 1; nu < 4; ++nu) {
                        int snu = sh_site(s, nu);
                        d_curl[p * 64 + s * 4 + mu] += 1.0;
                        d_curl[p * 64 + smu * 4 + nu] += ph_up[mu];
                        d_curl[p * 64 + snu * 4 + mu] -= ph_up[nu];
                        d_curl[p * 64 + s * 4 + nu] -= 1.0;
                        ++p;
                    }
                }

            // 2. 15 x 64 residual gauge divergence D_nc (sites s = 1..15)
            std::fill(D_nc.begin(), D_nc.end(), Cplx(0.0, 0.0));
            for (int s = 1; s < 16; ++s) {
                for (int mu = 0; mu < 4; ++mu) {
                    int sm = sh_site(s, mu);
                    D_nc[(s - 1) * 64 + s * 4 + mu] += 1.0;
                    D_nc[(s - 1) * 64 + sm * 4 + mu] -= ph_dn[mu];
                }
            }

            // 3. Linearized APE smearing matrix S_tot = (S_one)^n_ape
            std::fill(S_tot.begin(), S_tot.end(), Cplx(0.0, 0.0));
            for (int i = 0; i < 64; ++i) S_tot[i * 64 + i] = 1.0;
            if (n_ape > 0 && alpha > 0.0) {
                std::fill(S_one.begin(), S_one.end(), Cplx(0.0, 0.0));
                double w0 = 1.0 - alpha, w1 = alpha / 6.0;
                for (int s = 0; s < 16; ++s)
                    for (int mu = 0; mu < 4; ++mu) {
                        int e = s * 4 + mu, smu = sh_site(s, mu);
                        S_one[e * 64 + e] += w0;
                        for (int nu = 0; nu < 4; ++nu) {
                            if (nu == mu) continue;
                            int spn = sh_site(s, nu), smn = spn, smu_mn = sh_site(smu, nu);
                            S_one[e * 64 + s * 4 + nu] += w1;
                            S_one[e * 64 + spn * 4 + mu] += w1 * ph_up[nu];
                            S_one[e * 64 + smu * 4 + nu] -= w1 * ph_up[mu];
                            S_one[e * 64 + smn * 4 + nu] -= w1 * ph_dn[nu];
                            S_one[e * 64 + smn * 4 + mu] += w1 * ph_dn[nu];
                            S_one[e * 64 + smu_mn * 4 + nu] += w1 * ph_up[mu] * ph_dn[nu];
                        }
                    }
                for (int st = 0; st < n_ape; ++st) {
                    std::fill(S_tmp.begin(), S_tmp.end(), Cplx(0.0, 0.0));
                    for (int i = 0; i < 64; ++i)
                        for (int k = 0; k < 64; ++k) {
                            Cplx a = S_one[i * 64 + k];
                            if (a == Cplx(0.0, 0.0)) continue;
                            for (int j = 0; j < 64; ++j) S_tmp[i * 64 + j] += a * S_tot[k * 64 + j];
                        }
                    S_tot.swap(S_tmp);
                }
            }

            // 4. Coarse 4 x 64 blocking operator B_k = B_straight * S_tot
            std::fill(B_str.begin(), B_str.end(), Cplx(0.0, 0.0));
            for (int mu = 0; mu < 4; ++mu) {
                int smu = sh_site(0, mu);
                B_str[mu * 64 + mu] = 1.0;
                B_str[mu * 64 + smu * 4 + mu] = ph_up[mu];
            }
            std::fill(B_k.begin(), B_k.end(), Cplx(0.0, 0.0));
            for (int mu = 0; mu < 4; ++mu)
                for (int k = 0; k < 64; ++k) {
                    Cplx a = B_str[mu * 64 + k];
                    if (a == Cplx(0.0, 0.0)) continue;
                    for (int j = 0; j < 64; ++j) B_k[mu * 64 + j] += a * S_tot[k * 64 + j];
                }

            // 5. Hard blocking Jacobian: theta_hard(k) = 1 / lam_min(B_k B_k^*) (4 x 4 Hermitian)
            std::fill(BB.begin(), BB.end(), Cplx(0.0, 0.0));
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 4; ++j) {
                    Cplx s(0.0, 0.0);
                    for (int e = 0; e < 64; ++e) s += B_k[i * 64 + e] * std::conj(B_k[j * 64 + e]);
                    BB[j * 4 + i] = s; // col-major
                }
            hermitian_eig_zheevd(4, BB, evals4, false);
            if (evals4[0] > 1e-14) {
                double th_k = 1.0 / evals4[0];
                if (th_k > loc_th) loc_th = th_k;
            }

            // 6. Full conditional Hessian H = d_k^* d_k + D_nc^* D_nc + lam * B_k^* B_k (64 x 64 col-major)
            // Note: gauge-fixing term D_nc^* D_nc gives exact horizontal spectrum on 15/16 orthogonal complement!
            std::fill(H.begin(), H.end(), Cplx(0.0, 0.0));
            for (int i = 0; i < 64; ++i) {
                for (int j = i; j < 64; ++j) {
                    Cplx s(0.0, 0.0);
                    for (int r = 0; r < 96; ++r) s += std::conj(d_curl[r * 64 + i]) * d_curl[r * 64 + j];
                    for (int r = 0; r < 15; ++r) s += std::conj(D_nc[r * 64 + i]) * D_nc[r * 64 + j];
                    for (int r = 0; r < 4; ++r)  s += lam * std::conj(B_k[r * 64 + i]) * B_k[r * 64 + j];
                    H[j * 64 + i] = s;
                    H[i * 64 + j] = std::conj(s);
                }
            }
            hermitian_eig_zheevd(64, H, evals64, true);
            if (evals64[0] < loc_c0) loc_c0 = evals64[0];

            // 7. Exact soft-pinning Dirichlet factor theta_soft(k) = lam^2 * lam_max(B_k H^{-2} B_k^*) (4 x 4!)
            // Using eigendecomposition H = V diag(evals64) V^* (H[:, m] is eigenvector m):
            // Let M[mu, m] = (B_k V)[mu, m] / evals64[m]. Then B_k H^{-2} B_k^* = M M^*!
            if (evals64[0] > 1e-12) {
                Cplx M[4][64];
                for (int mu = 0; mu < 4; ++mu)
                    for (int m = 0; m < 64; ++m) {
                        Cplx s(0.0, 0.0);
                        for (int e = 0; e < 64; ++e) s += B_k[mu * 64 + e] * H[m * 64 + e];
                        M[mu][m] = s * (lam / evals64[m]);
                    }
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j) {
                        Cplx s(0.0, 0.0);
                        for (int m = 0; m < 64; ++m) s += M[i][m] * std::conj(M[j][m]);
                        BB[j * 4 + i] = s;
                    }
                hermitian_eig_zheevd(4, BB, evals4, false);
                if (evals4[3] > loc_ts) loc_ts = evals4[3];
            }
        }
        t_c0[tid] = loc_c0;
        t_ts[tid] = loc_ts;
        t_th[tid] = loc_th;
    });

    double c0 = 1e300, ts = 0.0, th = 0.0;
    for (int t = 0; t < nt; ++t) {
        if (t_c0[t] < c0) c0 = t_c0[t];
        if (t_ts[t] > ts) ts = t_ts[t];
        if (t_th[t] > th) th = t_th[t];
    }
    res_out->c0_hor = c0;
    res_out->theta_soft_max = ts;
    res_out->theta_hard_max = th;
    res_out->wall_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    return 0;
}

/* ============================================================================
 * 5. Universal Graph Riemannian Submersion Laplacian & W^(2) Dual-Thomson Bloch c_1
 * ============================================================================ */

static inline void w2_qad_conj_mat3(Quat q, double R[9]) {
    double a = q.a, b = -q.b, c = -q.c, d = -q.d;
    R[0] = 1.0 - 2.0 * (c * c + d * d); R[1] = 2.0 * (b * c - a * d);       R[2] = 2.0 * (b * d + a * c);
    R[3] = 2.0 * (b * c + a * d);       R[4] = 1.0 - 2.0 * (b * b + d * d); R[5] = 2.0 * (c * d - a * b);
    R[6] = 2.0 * (b * d - a * c);       R[7] = 2.0 * (c * d + a * b);       R[8] = 1.0 - 2.0 * (b * b + c * c);
}

static inline void w2_L_mat3(double ux, double uy, double uz, double M[9]) {
    double t2 = ux * ux + uy * uy + uz * uz;
    double tcot, c_par;
    if (t2 < 1e-10) {
        tcot = 1.0 - t2 * (1.0 / 3.0 + t2 / 45.0);
        c_par = (1.0 / 3.0) + t2 / 45.0;
    } else {
        double t = std::sqrt(t2);
        tcot = t / std::tan(t);
        c_par = (1.0 - tcot) / t2;
    }
    M[0] = tcot + c_par * ux * ux; M[1] = c_par * ux * uy - uz;     M[2] = c_par * ux * uz + uy;
    M[3] = c_par * uy * ux + uz;   M[4] = tcot + c_par * uy * uy;   M[5] = c_par * uy * uz - ux;
    M[6] = c_par * uz * ux - uy;   M[7] = c_par * uz * uy + ux;     M[8] = tcot + c_par * uz * uz;
}

static inline void w2_mat3_mul(const double A[9], const double B[9], double C[9]) {
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j)
            C[i * 3 + j] = A[i * 3 + 0] * B[0 * 3 + j]
                         + A[i * 3 + 1] * B[1 * 3 + j]
                         + A[i * 3 + 2] * B[2 * 3 + j];
}

// Single-threaded APE forward/backward helpers safe for calling inside ThreadPool worker tasks
static void w2_ape_step_fwd_seq(const Quat *Uin, Quat *Uout, double *inv_r, const ym_lat4_t *lat, double alpha) {
    const int32_t V = lat->V;
    const double w0 = 1.0 - alpha, ws = alpha / 6.0;
    for (int32_t s = 0; s < V; ++s) {
        for (int mu = 0; mu < 4; ++mu) {
            int32_t e = s * 4 + mu, spm = lat->up[e];
            Quat M = qscale(Uin[e], w0);
            for (int nu = 0; nu < 4; ++nu) {
                if (nu == mu) continue;
                int32_t spn = lat->up[s * 4 + nu], smn = lat->dn[s * 4 + nu], spmn = lat->dn[spm * 4 + nu];
                Quat sf = qmul(qmul(Uin[s * 4 + nu], Uin[spn * 4 + mu]), qconj(Uin[spm * 4 + nu]));
                Quat sb = qmul(qmul(qconj(Uin[smn * 4 + nu]), Uin[smn * 4 + mu]), Uin[spmn * 4 + nu]);
                M.a += ws * (sf.a + sb.a); M.b += ws * (sf.b + sb.b);
                M.c += ws * (sf.c + sb.c); M.d += ws * (sf.d + sb.d);
            }
            double r = std::sqrt(qdot(M, M)), ir = (r > 1e-24) ? (1.0 / r) : 1.0;
            inv_r[e] = ir;
            Uout[e] = qscale(M, ir);
        }
    }
}

static void w2_ape_step_bwd_seq(const Quat *Uin, const Quat *Uout, const double *inv_r,
                                const Quat *gW, Quat *gU, const ym_lat4_t *lat, double alpha) {
    const int32_t V = lat->V, E = lat->E;
    const double w0 = 1.0 - alpha, ws = alpha / 6.0;
    std::memset(gU, 0, static_cast<size_t>(E) * sizeof(Quat));
    for (int32_t s = 0; s < V; ++s) {
        for (int mu = 0; mu < 4; ++mu) {
            int32_t e = s * 4 + mu, spm = lat->up[e];
            double dot = qdot(gW[e], Uout[e]), ir = inv_r[e];
            Quat gM{(gW[e].a - dot * Uout[e].a) * ir, (gW[e].b - dot * Uout[e].b) * ir,
                    (gW[e].c - dot * Uout[e].c) * ir, (gW[e].d - dot * Uout[e].d) * ir};
            gU[e] = qadd(gU[e], qscale(gM, w0));
            Quat gS = qscale(gM, ws);
            for (int nu = 0; nu < 4; ++nu) {
                if (nu == mu) continue;
                int32_t spn = lat->up[s * 4 + nu], smn = lat->dn[s * 4 + nu], spmn = lat->dn[spm * 4 + nu];
                int32_t eA = s * 4 + nu, eB = spn * 4 + mu, eC = spm * 4 + nu;
                Quat A = Uin[eA], B = Uin[eB], C = qconj(Uin[eC]);
                gU[eA] = qadd(gU[eA], qmul(gS, qconj(qmul(B, C))));
                gU[eB] = qadd(gU[eB], qmul(qmul(qconj(A), gS), qconj(C)));
                gU[eC] = qadd(gU[eC], qmul(qconj(gS), qmul(A, B)));
                int32_t eA2 = smn * 4 + nu, eB2 = smn * 4 + mu, eC2 = spmn * 4 + nu;
                Quat A2 = qconj(Uin[eA2]), B2 = Uin[eB2], C2 = Uin[eC2];
                gU[eA2] = qadd(gU[eA2], qmul(qmul(B2, C2), qconj(gS)));
                gU[eB2] = qadd(gU[eB2], qmul(qmul(qconj(A2), gS), qconj(C2)));
                gU[eC2] = qadd(gU[eC2], qmul(qconj(qmul(A2, B2)), gS));
            }
        }
    }
}

static void w2_su2_cond_grad_and_h_seq(
    const Quat *U, const Quat *Vc, int32_t n_ape, double alpha, double lam_pin,
    double *grad, double *h_out, double *S_out,
    const ym_lat4_t *lat, Quat *bU, double *bir, Quat *bg0, Quat *bg1) {

    const int32_t E = lat->E, Np = lat->n_plaq;
    std::memset(grad, 0, static_cast<size_t>(E) * 3u * sizeof(double));
    double S = 0.0;
    const int32_t *pe = lat->plq_e.data();
    for (int32_t p = 0; p < Np; ++p) {
        int32_t e0 = pe[p * 4], e1 = pe[p * 4 + 1], e2 = pe[p * 4 + 2], e3 = pe[p * 4 + 3];
        Quat U0 = U[e0], U1 = U[e1], U2 = U[e2], U3 = U[e3];
        Quat A = qmul(U0, U1);
        Quat W = qmul(A, qmul(qconj(U2), qconj(U3)));
        if (S_out) S += W.a;
        double gx, gy, gz;
        qad_conj_vec(U0, W.b, W.c, W.d, gx, gy, gz);
        grad[e0 * 3] -= gx; grad[e0 * 3 + 1] -= gy; grad[e0 * 3 + 2] -= gz;
        qad_conj_vec(A, W.b, W.c, W.d, gx, gy, gz);
        grad[e1 * 3] -= gx; grad[e1 * 3 + 1] -= gy; grad[e1 * 3 + 2] -= gz;
        grad[e2 * 3] += gx; grad[e2 * 3 + 1] += gy; grad[e2 * 3 + 2] += gz;
        qad_conj_vec(U3, W.b, W.c, W.d, gx, gy, gz);
        grad[e3 * 3] += gx; grad[e3 * 3 + 1] += gy; grad[e3 * 3 + 2] += gz;
    }
    if (lam_pin > 0.0 && Vc != nullptr) {
        std::memcpy(bU, U, static_cast<size_t>(E) * sizeof(Quat));
        for (int32_t k = 0; k < n_ape; ++k) {
            w2_ape_step_fwd_seq(bU + static_cast<size_t>(k) * E,
                                bU + static_cast<size_t>(k + 1) * E,
                                bir + static_cast<size_t>(k) * E, lat, alpha);
        }
        const Quat *Uf = bU + static_cast<size_t>(n_ape) * E;
        Quat *gc = bg0, *gn = bg1;
        std::memset(gc, 0, static_cast<size_t>(E) * sizeof(Quat));
        for (int32_t ec = 0; ec < lat->Ec; ++ec) {
            int32_t e1 = lat->blk_e1[ec], e2 = lat->blk_e2[ec];
            Quat U1 = Uf[e1], U2 = Uf[e2], V = Vc[ec];
            Quat Bc = qmul(U1, U2);
            if (S_out) S += lam_pin * qdot(V, Bc);
            if (h_out) {
                Quat pr = qmul(qconj(V), Bc);
                h_out[ec * 3 + 0] = pr.b; h_out[ec * 3 + 1] = pr.c; h_out[ec * 3 + 2] = pr.d;
            }
            Quat lV = qscale(V, lam_pin);
            gc[e1] = qadd(gc[e1], qmul(lV, qconj(U2)));
            gc[e2] = qadd(gc[e2], qmul(qconj(U1), lV));
        }
        for (int32_t k = n_ape - 1; k >= 0; --k) {
            w2_ape_step_bwd_seq(bU + static_cast<size_t>(k) * E,
                                bU + static_cast<size_t>(k + 1) * E,
                                bir + static_cast<size_t>(k) * E, gc, gn, lat, alpha);
            std::swap(gc, gn);
        }
        for (int32_t e = 0; e < E; ++e) {
            Quat pr = qmul(qconj(U[e]), gc[e]);
            grad[e * 3 + 0] += pr.b; grad[e * 3 + 1] += pr.c; grad[e * 3 + 2] += pr.d;
        }
    }
    if (S_out) *S_out = S;
}

static void w2_exact_grad_one(
    const ym_lat4_t *lat, const double *M0_inv, const double *u, const double *v_sl,
    double *g_full, Quat *U_out,
    double *Lm_all, double *LR_all, double *rhs, double *sol, double *D0s, double *Ms) {

    const int32_t V = lat->V, E = lat->E;
    const int32_t N_sym = static_cast<int32_t>(lat->sym_sites.size());
    const int32_t *sym_idx = lat->sym_sites.data();
    const int32_t *site_to_sym = lat->site_to_sym.data();

    for (int32_t e = 0; e < E; ++e) {
        double ux = u[e * 3], uy = u[e * 3 + 1], uz = u[e * 3 + 2];
        U_out[e] = qexp_im(ux, uy, uz);
        double Rm[9];
        w2_L_mat3(ux, uy, uz, Lm_all + e * 9);
        w2_qad_conj_mat3(U_out[e], Rm);
        w2_mat3_mul(Lm_all + e * 9, Rm, LR_all + e * 9);
    }
    std::memset(rhs, 0, sizeof(double) * static_cast<size_t>(N_sym) * 3u);
    for (int32_t s = 0; s < V; ++s) {
        int32_t si = site_to_sym[s];
        if (si < 0) continue;
        double rx = 0.0, ry = 0.0, rz = 0.0;
        for (int mu = 0; mu < 4; ++mu) {
            int32_t eo = s * 4 + mu;
            const double *LR = LR_all + eo * 9;
            double vx = v_sl[eo * 3], vy = v_sl[eo * 3 + 1], vz = v_sl[eo * 3 + 2];
            rx += LR[0] * vx + LR[3] * vy + LR[6] * vz;
            ry += LR[1] * vx + LR[4] * vy + LR[7] * vz;
            rz += LR[2] * vx + LR[5] * vy + LR[8] * vz;

            int32_t ei = lat->dn[eo] * 4 + mu;
            const double *Lm = Lm_all + ei * 9;
            double wx = v_sl[ei * 3], wy = v_sl[ei * 3 + 1], wz = v_sl[ei * 3 + 2];
            rx -= Lm[0] * wx + Lm[3] * wy + Lm[6] * wz;
            ry -= Lm[1] * wx + Lm[4] * wy + Lm[7] * wz;
            rz -= Lm[2] * wx + Lm[5] * wy + Lm[8] * wz;
        }
        rhs[si * 3] = rx; rhs[si * 3 + 1] = ry; rhs[si * 3 + 2] = rz;
    }
    for (int32_t i = 0; i < N_sym; ++i) {
        double sx = 0.0, sy = 0.0, sz = 0.0;
        const double *row = M0_inv + static_cast<size_t>(i) * static_cast<size_t>(N_sym);
        for (int32_t j = 0; j < N_sym; ++j) {
            double mij = row[j];
            sx += mij * rhs[j * 3]; sy += mij * rhs[j * 3 + 1]; sz += mij * rhs[j * 3 + 2];
        }
        sol[i * 3] = sx; sol[i * 3 + 1] = sy; sol[i * 3 + 2] = sz;
    }
    for (int it = 0; it < 8; ++it) {
        for (int32_t s = 0; s < V; ++s) {
            int32_t si = site_to_sym[s];
            for (int mu = 0; mu < 4; ++mu) {
                int32_t e = s * 4 + mu, sn = lat->up[e], sni = site_to_sym[sn];
                double dx = 0.0, dy = 0.0, dz = 0.0;
                if (si >= 0)  { dx += sol[si * 3];  dy += sol[si * 3 + 1];  dz += sol[si * 3 + 2]; }
                if (sni >= 0) { dx -= sol[sni * 3]; dy -= sol[sni * 3 + 1]; dz -= sol[sni * 3 + 2]; }
                D0s[e * 3] = dx; D0s[e * 3 + 1] = dy; D0s[e * 3 + 2] = dz;
            }
        }
        double max_r = 0.0;
        for (int32_t i = 0; i < N_sym; ++i) {
            int32_t s = sym_idx[i];
            double mx = 0.0, my = 0.0, mz = 0.0;
            for (int mu = 0; mu < 4; ++mu) {
                int32_t eo = s * 4 + mu;
                const double *LR = LR_all + eo * 9;
                double vx = D0s[eo * 3], vy = D0s[eo * 3 + 1], vz = D0s[eo * 3 + 2];
                mx += LR[0] * vx + LR[3] * vy + LR[6] * vz;
                my += LR[1] * vx + LR[4] * vy + LR[7] * vz;
                mz += LR[2] * vx + LR[5] * vy + LR[8] * vz;

                int32_t ei = lat->dn[eo] * 4 + mu;
                const double *Lm = Lm_all + ei * 9;
                double wx = D0s[ei * 3], wy = D0s[ei * 3 + 1], wz = D0s[ei * 3 + 2];
                mx -= Lm[0] * wx + Lm[3] * wy + Lm[6] * wz;
                my -= Lm[1] * wx + Lm[4] * wy + Lm[7] * wz;
                mz -= Lm[2] * wx + Lm[5] * wy + Lm[8] * wz;
            }
            double rx = rhs[i * 3] - mx, ry = rhs[i * 3 + 1] - my, rz = rhs[i * 3 + 2] - mz;
            Ms[i * 3] = rx; Ms[i * 3 + 1] = ry; Ms[i * 3 + 2] = rz;
            double m = std::fabs(rx);
            if (std::fabs(ry) > m) m = std::fabs(ry);
            if (std::fabs(rz) > m) m = std::fabs(rz);
            if (m > max_r) max_r = m;
        }
        if (max_r < 1e-15) break;
        for (int32_t i = 0; i < N_sym; ++i) {
            double sx = 0.0, sy = 0.0, sz = 0.0;
            const double *row = M0_inv + static_cast<size_t>(i) * static_cast<size_t>(N_sym);
            for (int32_t j = 0; j < N_sym; ++j) {
                double mij = row[j];
                sx += mij * Ms[j * 3]; sy += mij * Ms[j * 3 + 1]; sz += mij * Ms[j * 3 + 2];
            }
            sol[i * 3] += sx; sol[i * 3 + 1] += sy; sol[i * 3 + 2] += sz;
        }
    }
    for (int32_t s = 0; s < V; ++s) {
        int32_t si = site_to_sym[s];
        for (int mu = 0; mu < 4; ++mu) {
            int32_t e = s * 4 + mu, sn = lat->up[e], sni = site_to_sym[sn];
            double dx = 0.0, dy = 0.0, dz = 0.0;
            if (si >= 0)  { dx += sol[si * 3];  dy += sol[si * 3 + 1];  dz += sol[si * 3 + 2]; }
            if (sni >= 0) { dx -= sol[sni * 3]; dy -= sol[sni * 3 + 1]; dz -= sol[sni * 3 + 2]; }
            double px = v_sl[e * 3] - dx, py = v_sl[e * 3 + 1] - dy, pz = v_sl[e * 3 + 2] - dz;
            const double *Lm = Lm_all + e * 9;
            g_full[e * 3 + 0] = Lm[0] * px + Lm[3] * py + Lm[6] * pz;
            g_full[e * 3 + 1] = Lm[1] * px + Lm[4] * py + Lm[7] * pz;
            g_full[e * 3 + 2] = Lm[2] * px + Lm[5] * py + Lm[8] * pz;
        }
    }
}

int spec_submersion_d_sym_f64_impl(
    const ym_lat4_t *lat, double C_A, double *M0_inv_out, double *d_sym_out) {

    if (!lat || !lat->can_block2) return -1;
    const int32_t N_sym = static_cast<int32_t>(lat->sym_sites.size());
    if (N_sym <= 0) return -2;

    std::vector<double> G(static_cast<size_t>(N_sym) * static_cast<size_t>(N_sym), 0.0);
    for (int32_t i = 0; i < N_sym; ++i) {
        int32_t s = lat->sym_sites[i];
        G[static_cast<size_t>(i) * N_sym + i] = 8.0;
        for (int mu = 0; mu < 4; ++mu) {
            int32_t su = lat->site_to_sym[lat->up[s * 4 + mu]];
            int32_t sd = lat->site_to_sym[lat->dn[s * 4 + mu]];
            if (su >= 0) G[static_cast<size_t>(i) * N_sym + su] -= 1.0;
            if (sd >= 0) G[static_cast<size_t>(i) * N_sym + sd] -= 1.0;
        }
    }
    char uplo = 'U';
    __LAPACK_int N = N_sym, lda = N_sym, info = 0;
    dpotrf_(&uplo, &N, G.data(), &lda, &info);
    if (info != 0) return -3;
    dpotri_(&uplo, &N, G.data(), &lda, &info);
    if (info != 0) return -4;
    // Symmetrize (LAPACK fills upper triangle of col-major == lower triangle of row-major)
    for (int32_t j = 0; j < N_sym; ++j)
        for (int32_t i = 0; i < j; ++i)
            G[static_cast<size_t>(i) * N_sym + j] = G[static_cast<size_t>(j) * N_sym + i];

    if (M0_inv_out) {
        std::memcpy(M0_inv_out, G.data(), G.size() * sizeof(double));
    }
    if (d_sym_out) {
        const double pref = -(C_A / 6.0);
        for (int32_t s = 0; s < lat->V; ++s) {
            int32_t si = lat->site_to_sym[s];
            for (int mu = 0; mu < 4; ++mu) {
                int32_t e = s * 4 + mu;
                int32_t ti = lat->site_to_sym[lat->up[e]];
                double gss = (si >= 0) ? G[static_cast<size_t>(si) * N_sym + si] : 0.0;
                double gtt = (ti >= 0) ? G[static_cast<size_t>(ti) * N_sym + ti] : 0.0;
                double gst = (si >= 0 && ti >= 0) ? G[static_cast<size_t>(si) * N_sym + ti] : 0.0;
                d_sym_out[e] = pref * (1.0 + 2.0 * (gss + gtt + gst));
            }
        }
    }
    return 0;
}

int spec_w2_bloch_eval_c0_impl(
    const ym_lat4_t *lat, int32_t n_ape, double alpha, double lam,
    int32_t NB, const double *u_c0_batch,
    double *gS_c0_out, double *h_xi_out) {

    if (!lat || !lat->can_block2 || NB <= 0 || !u_c0_batch || !gS_c0_out || !h_xi_out) return -1;
    const int32_t E = lat->E, Ec = lat->Ec;
    const double amp_xi = 1.0 / std::sqrt(static_cast<double>(lat->Vc));
    std::vector<Quat> Vc(static_cast<size_t>(Ec), {1.0, 0.0, 0.0, 0.0});

    ThreadPool::instance().parallel_for(NB, 1, [&](int, int64_t b0, int64_t b1) {
        std::vector<Quat> U(static_cast<size_t>(E));
        std::vector<Quat> bU(static_cast<size_t>(n_ape + 1) * static_cast<size_t>(E));
        std::vector<Quat> bg0(static_cast<size_t>(E)), bg1(static_cast<size_t>(E));
        std::vector<double> bir(static_cast<size_t>(std::max(1, n_ape)) * static_cast<size_t>(E));
        std::vector<double> gS(static_cast<size_t>(E) * 3u), h_buf(static_cast<size_t>(Ec) * 3u);

        for (int64_t b = b0; b < b1; ++b) {
            const double *ub = u_c0_batch + static_cast<size_t>(b) * static_cast<size_t>(E);
            for (int32_t e = 0; e < E; ++e) U[e] = qexp_im(ub[e], 0.0, 0.0);
            w2_su2_cond_grad_and_h_seq(U.data(), Vc.data(), n_ape, alpha, lam,
                                       gS.data(), h_buf.data(), nullptr, lat,
                                       bU.data(), bir.data(), bg0.data(), bg1.data());
            double *go = gS_c0_out + static_cast<size_t>(b) * static_cast<size_t>(E);
            for (int32_t e = 0; e < E; ++e) go[e] = gS[e * 3 + 0];
            double hxi = 0.0;
            for (int32_t sc = 0; sc < lat->Vc; ++sc) hxi += amp_xi * h_buf[(sc * 4 + 0) * 3 + 0];
            h_xi_out[b] = hxi;
        }
    });
    return 0;
}

int spec_w2_bloch_c1_terms_impl(
    const ym_lat4_t *lat, int32_t n_ape, double alpha, double lam,
    const double *M0_inv, int32_t n_modes, const double *ev_sc, const double *Q_sc,
    const double *Wstar_sc, const double *vstar_sc,
    double tv, double sv,
    double *c_metric_out, double *c_R0_3_out,
    double *c_metric_c0_out, double *c_metric_ch_out,
    double *c_R0_c0_out, double *c_R0_ch_out) {

    if (!lat || !lat->can_block2 || !M0_inv || n_modes <= 0 || !ev_sc || !Q_sc || !Wstar_sc || !vstar_sc) return -1;
    const int32_t E = lat->E, E3 = E * 3, Ec = lat->Ec;
    const int32_t N_sym = static_cast<int32_t>(lat->sym_sites.size());
    const double amp_xi = 1.0 / std::sqrt(static_cast<double>(lat->Vc));
    std::vector<Quat> Vc(static_cast<size_t>(Ec), {1.0, 0.0, 0.0, 0.0});
    std::vector<double> v_sl(static_cast<size_t>(E3), 0.0);
    double w2 = 0.0;
    for (int32_t e = 0; e < E; ++e) {
        v_sl[e * 3 + 0] = Wstar_sc[e];
        w2 += Wstar_sc[e] * Wstar_sc[e];
    }

    // Compute baseline R0_tvp once
    double R0_tvp = 0.0;
    {
        std::vector<Quat> U(static_cast<size_t>(E));
        std::vector<Quat> bU(static_cast<size_t>(n_ape + 1) * static_cast<size_t>(E));
        std::vector<Quat> bg0(static_cast<size_t>(E)), bg1(static_cast<size_t>(E));
        std::vector<double> bir(static_cast<size_t>(std::max(1, n_ape)) * static_cast<size_t>(E));
        std::vector<double> h_buf(static_cast<size_t>(Ec) * 3u);
        std::vector<double> u(static_cast<size_t>(E3), 0.0), g_full(static_cast<size_t>(E3)), gS(static_cast<size_t>(E3));
        std::vector<double> Lm_all(static_cast<size_t>(E) * 9u), LR_all(static_cast<size_t>(E) * 9u);
        std::vector<double> rhs(static_cast<size_t>(N_sym) * 3u), sol(static_cast<size_t>(N_sym) * 3u);
        std::vector<double> D0s(static_cast<size_t>(E3)), Ms(static_cast<size_t>(N_sym) * 3u);
        for (int32_t e = 0; e < E; ++e) u[e * 3 + 0] = tv * vstar_sc[e];
        w2_exact_grad_one(lat, M0_inv, u.data(), v_sl.data(), g_full.data(), U.data(),
                          Lm_all.data(), LR_all.data(), rhs.data(), sol.data(), D0s.data(), Ms.data());
        w2_su2_cond_grad_and_h_seq(U.data(), Vc.data(), n_ape, alpha, lam,
                                   gS.data(), h_buf.data(), nullptr, lat,
                                   bU.data(), bir.data(), bg0.data(), bg1.data());
        double dot = 0.0;
        for (int32_t i = 0; i < E3; ++i) dot += gS[i] * g_full[i];
        double hxi = 0.0;
        for (int32_t sc = 0; sc < lat->Vc; ++sc) hxi += amp_xi * h_buf[(sc * 4 + 0) * 3 + 0];
        R0_tvp = -dot - lam * hxi;
    }

    auto &pool = ThreadPool::instance();
    const int nt = pool.num_threads();
    std::vector<double> t_cm0(static_cast<size_t>(nt), 0.0), t_cmc(static_cast<size_t>(nt), 0.0);
    std::vector<double> t_cr0(static_cast<size_t>(nt), 0.0), t_crc(static_cast<size_t>(nt), 0.0);
    const double h1 = 1e-3;

    pool.parallel_for(n_modes, 1, [&](int tid, int64_t k0, int64_t k1) {
        std::vector<Quat> U(static_cast<size_t>(E));
        std::vector<Quat> bU(static_cast<size_t>(n_ape + 1) * static_cast<size_t>(E));
        std::vector<Quat> bg0(static_cast<size_t>(E)), bg1(static_cast<size_t>(E));
        std::vector<double> bir(static_cast<size_t>(std::max(1, n_ape)) * static_cast<size_t>(E));
        std::vector<double> h_buf(static_cast<size_t>(Ec) * 3u);
        std::vector<double> u(static_cast<size_t>(E3)), g_full(static_cast<size_t>(E3)), gS(static_cast<size_t>(E3));
        std::vector<double> Lm_all(static_cast<size_t>(E) * 9u), LR_all(static_cast<size_t>(E) * 9u);
        std::vector<double> rhs(static_cast<size_t>(N_sym) * 3u), sol(static_cast<size_t>(N_sym) * 3u);
        std::vector<double> D0s(static_cast<size_t>(E3)), Ms(static_cast<size_t>(N_sym) * 3u);

        double cm0 = 0.0, cmc = 0.0, cr0 = 0.0, crc = 0.0;
        for (int64_t k = k0; k < k1; ++k) {
            const double *qk = Q_sc + static_cast<size_t>(k) * static_cast<size_t>(E);
            double inv_ev = 1.0 / ev_sc[k];
            for (int col = 0; col < 2; ++col) {
                double mult = (col == 0) ? 1.0 : 2.0;
                std::memset(u.data(), 0, sizeof(double) * static_cast<size_t>(E3));
                for (int32_t e = 0; e < E; ++e) u[e * 3 + col] = h1 * qk[e];
                w2_exact_grad_one(lat, M0_inv, u.data(), v_sl.data(), g_full.data(), U.data(),
                                  Lm_all.data(), LR_all.data(), rhs.data(), sol.data(), D0s.data(), Ms.data());
                double n2 = 0.0;
                for (int32_t i = 0; i < E3; ++i) n2 += g_full[i] * g_full[i];
                double dm = ((n2 - w2) / (h1 * h1)) * inv_ev;
                if (col == 0) cm0 += dm; else cmc += mult * dm;

                double Rp = 0.0;
                for (int sgn = -1; sgn <= 1; sgn += 2) {
                    std::memset(u.data(), 0, sizeof(double) * static_cast<size_t>(E3));
                    for (int32_t e = 0; e < E; ++e) {
                        u[e * 3 + 0] += tv * vstar_sc[e];
                        u[e * 3 + col] += static_cast<double>(sgn) * sv * qk[e];
                    }
                    w2_exact_grad_one(lat, M0_inv, u.data(), v_sl.data(), g_full.data(), U.data(),
                                      Lm_all.data(), LR_all.data(), rhs.data(), sol.data(), D0s.data(), Ms.data());
                    w2_su2_cond_grad_and_h_seq(U.data(), Vc.data(), n_ape, alpha, lam,
                                               gS.data(), h_buf.data(), nullptr, lat,
                                               bU.data(), bir.data(), bg0.data(), bg1.data());
                    double d = 0.0;
                    for (int32_t i = 0; i < E3; ++i) d += gS[i] * g_full[i];
                    double hxi = 0.0;
                    for (int32_t sc = 0; sc < lat->Vc; ++sc) hxi += amp_xi * h_buf[(sc * 4 + 0) * 3 + 0];
                    Rp += (-d - lam * hxi);
                }
                Rp -= 2.0 * R0_tvp;
                double dr = (Rp / (tv * sv * sv)) * inv_ev;
                if (col == 0) cr0 += dr; else crc += mult * dr;
            }
        }
        t_cm0[tid] += cm0; t_cmc[tid] += cmc;
        t_cr0[tid] += cr0; t_crc[tid] += crc;
    });

    double cm_c0 = 0.0, cm_ch = 0.0, cr_c0 = 0.0, cr_ch = 0.0;
    for (int t = 0; t < nt; ++t) {
        cm_c0 += t_cm0[t]; cm_ch += t_cmc[t];
        cr_c0 += t_cr0[t]; cr_ch += t_crc[t];
    }
    if (c_metric_c0_out) *c_metric_c0_out = cm_c0;
    if (c_metric_ch_out) *c_metric_ch_out = cm_ch;
    if (c_R0_c0_out)     *c_R0_c0_out = cr_c0;
    if (c_R0_ch_out)     *c_R0_ch_out = cr_ch;
    if (c_metric_out)    *c_metric_out = cm_c0 + cm_ch;
    if (c_R0_3_out)      *c_R0_3_out = cr_c0 + cr_ch;
    return 0;
}

int spec_w2_bloch_cf2_block_impl(
    const ym_lat4_t *lat, int32_t n_ape, double alpha, double lam,
    const double *M0_inv, int32_t n_modes, const double *ev_k, const double *Q_k,
    const double *Wstar_sc, double *cf2_out) {

    if (!lat || !lat->can_block2 || !M0_inv || n_modes <= 0 || !ev_k || !Q_k || !Wstar_sc || !cf2_out) return -1;
    const int32_t E = lat->E, E3 = E * 3, Ec = lat->Ec;
    const int32_t N_sym = static_cast<int32_t>(lat->sym_sites.size());
    const double amp_xi = 1.0 / std::sqrt(static_cast<double>(lat->Vc));
    std::vector<Quat> Vc(static_cast<size_t>(Ec), {1.0, 0.0, 0.0, 0.0});
    std::vector<double> v_sl(static_cast<size_t>(E3), 0.0);
    for (int32_t e = 0; e < E; ++e) v_sl[e * 3 + 0] = Wstar_sc[e];

    std::vector<std::pair<int32_t, int32_t>> pairs;
    pairs.reserve(static_cast<size_t>(n_modes) * static_cast<size_t>(n_modes - 1) / 2u);
    for (int32_t a = 0; a < n_modes; ++a)
        for (int32_t b = a + 1; b < n_modes; ++b)
            pairs.emplace_back(a, b);

    std::vector<double> K12(static_cast<size_t>(n_modes) * static_cast<size_t>(n_modes), 0.0);
    const double eps2 = 1e-3, inv2e2 = 1.0 / (2.0 * eps2 * eps2);

    ThreadPool::instance().parallel_for(static_cast<int64_t>(pairs.size()), 4, [&](int, int64_t p0, int64_t p1) {
        std::vector<Quat> U(static_cast<size_t>(E));
        std::vector<Quat> bU(static_cast<size_t>(n_ape + 1) * static_cast<size_t>(E));
        std::vector<Quat> bg0(static_cast<size_t>(E)), bg1(static_cast<size_t>(E));
        std::vector<double> bir(static_cast<size_t>(std::max(1, n_ape)) * static_cast<size_t>(E));
        std::vector<double> h_buf(static_cast<size_t>(Ec) * 3u);
        std::vector<double> u(static_cast<size_t>(E3)), g_full(static_cast<size_t>(E3)), gS(static_cast<size_t>(E3));
        std::vector<double> Lm_all(static_cast<size_t>(E) * 9u), LR_all(static_cast<size_t>(E) * 9u);
        std::vector<double> rhs(static_cast<size_t>(N_sym) * 3u), sol(static_cast<size_t>(N_sym) * 3u);
        std::vector<double> D0s(static_cast<size_t>(E3)), Ms(static_cast<size_t>(N_sym) * 3u);

        for (int64_t idx = p0; idx < p1; ++idx) {
            int32_t a = pairs[idx].first, b = pairs[idx].second;
            const double *qa = Q_k + static_cast<size_t>(a) * static_cast<size_t>(E);
            const double *qb = Q_k + static_cast<size_t>(b) * static_cast<size_t>(E);

            std::memset(u.data(), 0, sizeof(double) * static_cast<size_t>(E3));
            for (int32_t e = 0; e < E; ++e) { u[e * 3 + 1] = eps2 * qa[e]; u[e * 3 + 2] = eps2 * qb[e]; }
            w2_exact_grad_one(lat, M0_inv, u.data(), v_sl.data(), g_full.data(), U.data(),
                              Lm_all.data(), LR_all.data(), rhs.data(), sol.data(), D0s.data(), Ms.data());
            w2_su2_cond_grad_and_h_seq(U.data(), Vc.data(), n_ape, alpha, lam,
                                       gS.data(), h_buf.data(), nullptr, lat,
                                       bU.data(), bir.data(), bg0.data(), bg1.data());
            double d = 0.0, hxi = 0.0;
            for (int32_t i = 0; i < E3; ++i) d += gS[i] * g_full[i];
            for (int32_t sc = 0; sc < lat->Vc; ++sc) hxi += amp_xi * h_buf[(sc * 4 + 0) * 3 + 0];
            double Rp = -d - lam * hxi;

            for (int32_t e = 0; e < E; ++e) u[e * 3 + 2] = -eps2 * qb[e];
            w2_exact_grad_one(lat, M0_inv, u.data(), v_sl.data(), g_full.data(), U.data(),
                              Lm_all.data(), LR_all.data(), rhs.data(), sol.data(), D0s.data(), Ms.data());
            w2_su2_cond_grad_and_h_seq(U.data(), Vc.data(), n_ape, alpha, lam,
                                       gS.data(), h_buf.data(), nullptr, lat,
                                       bU.data(), bir.data(), bg0.data(), bg1.data());
            d = 0.0; hxi = 0.0;
            for (int32_t i = 0; i < E3; ++i) d += gS[i] * g_full[i];
            for (int32_t sc = 0; sc < lat->Vc; ++sc) hxi += amp_xi * h_buf[(sc * 4 + 0) * 3 + 0];
            double Rm = -d - lam * hxi;

            double val = (Rp - Rm) * inv2e2;
            K12[static_cast<size_t>(a) * n_modes + b] = val;
            K12[static_cast<size_t>(b) * n_modes + a] = -val;
        }
    });

    double cf2 = 0.0;
    for (int32_t a = 0; a < n_modes; ++a)
        for (int32_t b = 0; b < n_modes; ++b) {
            double kab = K12[static_cast<size_t>(a) * n_modes + b];
            double mab = -kab / (ev_k[a] + ev_k[b]);
            cf2 += mab * mab * (1.0 / ev_k[a] + 1.0 / ev_k[b]);
        }
    *cf2_out = cf2;
    return 0;
}

int spec_w2_bloch_cf2_m12_block_impl(
    const ym_lat4_t *lat, int32_t n_ape, double alpha, double lam,
    const double *M0_inv, int32_t n_modes, const double *ev_k, const double *Q_k,
    const double *Wstar_sc, const double *vstar_sc, double tv, double sv,
    double *cf2_out, double *c_R1_m12_out) {

    if (!lat || !lat->can_block2 || !M0_inv || n_modes <= 0 || !ev_k || !Q_k ||
        !Wstar_sc || !vstar_sc || !cf2_out || !c_R1_m12_out) return -1;
    const int32_t E = lat->E, E3 = E * 3, Ec = lat->Ec;
    const int32_t N_sym = static_cast<int32_t>(lat->sym_sites.size());
    const double amp_xi = 1.0 / std::sqrt(static_cast<double>(lat->Vc));
    std::vector<Quat> Vc(static_cast<size_t>(Ec), {1.0, 0.0, 0.0, 0.0});
    std::vector<double> v_sl(static_cast<size_t>(E3), 0.0);
    for (int32_t e = 0; e < E; ++e) v_sl[e * 3 + 0] = Wstar_sc[e];

    std::vector<std::pair<int32_t, int32_t>> pairs;
    pairs.reserve(static_cast<size_t>(n_modes) * static_cast<size_t>(n_modes - 1) / 2u);
    for (int32_t a = 0; a < n_modes; ++a)
        for (int32_t b = a + 1; b < n_modes; ++b)
            pairs.emplace_back(a, b);

    std::vector<double> K12(static_cast<size_t>(n_modes) * static_cast<size_t>(n_modes), 0.0);
    const double eps2 = 1e-3, inv2e2 = 1.0 / (2.0 * eps2 * eps2);

    ThreadPool::instance().parallel_for(static_cast<int64_t>(pairs.size()), 4, [&](int, int64_t p0, int64_t p1) {
        std::vector<Quat> U(static_cast<size_t>(E));
        std::vector<Quat> bU(static_cast<size_t>(n_ape + 1) * static_cast<size_t>(E));
        std::vector<Quat> bg0(static_cast<size_t>(E)), bg1(static_cast<size_t>(E));
        std::vector<double> bir(static_cast<size_t>(std::max(1, n_ape)) * static_cast<size_t>(E));
        std::vector<double> h_buf(static_cast<size_t>(Ec) * 3u);
        std::vector<double> u(static_cast<size_t>(E3)), g_full(static_cast<size_t>(E3)), gS(static_cast<size_t>(E3));
        std::vector<double> Lm_all(static_cast<size_t>(E) * 9u), LR_all(static_cast<size_t>(E) * 9u);
        std::vector<double> rhs(static_cast<size_t>(N_sym) * 3u), sol(static_cast<size_t>(N_sym) * 3u);
        std::vector<double> D0s(static_cast<size_t>(E3)), Ms(static_cast<size_t>(N_sym) * 3u);

        for (int64_t idx = p0; idx < p1; ++idx) {
            int32_t a = pairs[idx].first, b = pairs[idx].second;
            const double *qa = Q_k + static_cast<size_t>(a) * static_cast<size_t>(E);
            const double *qb = Q_k + static_cast<size_t>(b) * static_cast<size_t>(E);

            std::memset(u.data(), 0, sizeof(double) * static_cast<size_t>(E3));
            for (int32_t e = 0; e < E; ++e) { u[e * 3 + 1] = eps2 * qa[e]; u[e * 3 + 2] = eps2 * qb[e]; }
            w2_exact_grad_one(lat, M0_inv, u.data(), v_sl.data(), g_full.data(), U.data(),
                              Lm_all.data(), LR_all.data(), rhs.data(), sol.data(), D0s.data(), Ms.data());
            w2_su2_cond_grad_and_h_seq(U.data(), Vc.data(), n_ape, alpha, lam,
                                       gS.data(), h_buf.data(), nullptr, lat,
                                       bU.data(), bir.data(), bg0.data(), bg1.data());
            double d = 0.0, hxi = 0.0;
            for (int32_t i = 0; i < E3; ++i) d += gS[i] * g_full[i];
            for (int32_t sc = 0; sc < lat->Vc; ++sc) hxi += amp_xi * h_buf[(sc * 4 + 0) * 3 + 0];
            double Rp = -d - lam * hxi;

            for (int32_t e = 0; e < E; ++e) u[e * 3 + 2] = -eps2 * qb[e];
            w2_exact_grad_one(lat, M0_inv, u.data(), v_sl.data(), g_full.data(), U.data(),
                              Lm_all.data(), LR_all.data(), rhs.data(), sol.data(), D0s.data(), Ms.data());
            w2_su2_cond_grad_and_h_seq(U.data(), Vc.data(), n_ape, alpha, lam,
                                       gS.data(), h_buf.data(), nullptr, lat,
                                       bU.data(), bir.data(), bg0.data(), bg1.data());
            d = 0.0; hxi = 0.0;
            for (int32_t i = 0; i < E3; ++i) d += gS[i] * g_full[i];
            for (int32_t sc = 0; sc < lat->Vc; ++sc) hxi += amp_xi * h_buf[(sc * 4 + 0) * 3 + 0];
            double Rm = -d - lam * hxi;

            double val = (Rp - Rm) * inv2e2;
            K12[static_cast<size_t>(a) * n_modes + b] = val;
            K12[static_cast<size_t>(b) * n_modes + a] = -val;
        }
    });

    double cf2 = 0.0;
    std::vector<double> M12(static_cast<size_t>(n_modes) * static_cast<size_t>(n_modes), 0.0);
    for (int32_t a = 0; a < n_modes; ++a)
        for (int32_t b = 0; b < n_modes; ++b) {
            double kab = K12[static_cast<size_t>(a) * n_modes + b];
            double mab = -kab / (ev_k[a] + ev_k[b]);
            M12[static_cast<size_t>(a) * n_modes + b] = mab;
            cf2 += mab * mab * (1.0 / ev_k[a] + 1.0 / ev_k[b]);
        }

    // Exact cubic coupling c_R1_m12 = 2 * sum_a (1/ev_a) * d^3 [R_1 - R_0] / (dt ds^2)
    // where W_1(0, +sv q_a, 0) has slice gradient (0, 0, sv * sum_b M12[a,b] Q_k[b]).
    const int nt = ThreadPool::instance().num_threads();
    std::vector<double> t_cm12(static_cast<size_t>(nt), 0.0);
    ThreadPool::instance().parallel_for(n_modes, 1, [&](int tid, int64_t a0, int64_t a1) {
        std::vector<Quat> U(static_cast<size_t>(E));
        std::vector<Quat> bU(static_cast<size_t>(n_ape + 1) * static_cast<size_t>(E));
        std::vector<Quat> bg0(static_cast<size_t>(E)), bg1(static_cast<size_t>(E));
        std::vector<double> bir(static_cast<size_t>(std::max(1, n_ape)) * static_cast<size_t>(E));
        std::vector<double> h_buf(static_cast<size_t>(Ec) * 3u);
        std::vector<double> u(static_cast<size_t>(E3)), v1_sl(static_cast<size_t>(E3));
        std::vector<double> g_full(static_cast<size_t>(E3)), gS(static_cast<size_t>(E3));
        std::vector<double> Lm_all(static_cast<size_t>(E) * 9u), LR_all(static_cast<size_t>(E) * 9u);
        std::vector<double> rhs(static_cast<size_t>(N_sym) * 3u), sol(static_cast<size_t>(N_sym) * 3u);
        std::vector<double> D0s(static_cast<size_t>(E3)), Ms(static_cast<size_t>(N_sym) * 3u);
        double acc = 0.0;
        for (int64_t a = a0; a < a1; ++a) {
            const double *qa = Q_k + static_cast<size_t>(a) * static_cast<size_t>(E);
            std::memset(v1_sl.data(), 0, sizeof(double) * static_cast<size_t>(E3));
            for (int32_t b = 0; b < n_modes; ++b) {
                double mab = M12[static_cast<size_t>(a) * n_modes + b];
                if (mab == 0.0) continue;
                const double *qb = Q_k + static_cast<size_t>(b) * static_cast<size_t>(E);
                for (int32_t e = 0; e < E; ++e) v1_sl[e * 3 + 2] += mab * qb[e];
            }
            double dp = 0.0, dm = 0.0;
            for (int sg = -1; sg <= 1; sg += 2) {
                std::memset(u.data(), 0, sizeof(double) * static_cast<size_t>(E3));
                for (int32_t e = 0; e < E; ++e) {
                    u[e * 3 + 0] = static_cast<double>(sg) * tv * vstar_sc[e];
                    u[e * 3 + 1] = sv * qa[e];
                }
                w2_exact_grad_one(lat, M0_inv, u.data(), v1_sl.data(), g_full.data(), U.data(),
                                  Lm_all.data(), LR_all.data(), rhs.data(), sol.data(), D0s.data(), Ms.data());
                w2_su2_cond_grad_and_h_seq(U.data(), Vc.data(), n_ape, alpha, lam,
                                           gS.data(), h_buf.data(), nullptr, lat,
                                           bU.data(), bir.data(), bg0.data(), bg1.data());
                double dot = 0.0;
                for (int32_t i = 0; i < E3; ++i) dot += gS[i] * g_full[i];
                if (sg > 0) dp = -dot; else dm = -dot;
            }
            acc += (2.0 / ev_k[a]) * ((dp - dm) / (tv * sv));
        }
        t_cm12[static_cast<size_t>(tid)] += acc;
    });

    double cm12 = 0.0;
    for (int t = 0; t < nt; ++t) cm12 += t_cm12[static_cast<size_t>(t)];
    *cf2_out = cf2;
    *c_R1_m12_out = cm12;
    return 0;
}

int spec_w2_ape_batch_eval_impl(
    const ym_lat4_t *lat, const double *U_batch, const double *Vc_in, const double *xi_in,
    int32_t NB, int32_t n_ape, double alpha, double lam,
    double *S_out, double *gS_out, double *h_xi_out) {

    if (!lat || !lat->can_block2 || NB <= 0 || !U_batch || !Vc_in || !xi_in || !S_out || !gS_out || !h_xi_out) return -1;
    const int32_t E = lat->E, E3 = E * 3, Ec = lat->Ec;
    std::vector<Quat> Vc(static_cast<size_t>(Ec));
    for (int32_t ec = 0; ec < Ec; ++ec) {
        Vc[ec] = {Vc_in[ec * 4 + 0], Vc_in[ec * 4 + 1], Vc_in[ec * 4 + 2], Vc_in[ec * 4 + 3]};
    }

    ThreadPool::instance().parallel_for(NB, 1, [&](int, int64_t b0, int64_t b1) {
        std::vector<Quat> U(static_cast<size_t>(E));
        std::vector<Quat> bU(static_cast<size_t>(n_ape + 1) * static_cast<size_t>(E));
        std::vector<Quat> bg0(static_cast<size_t>(E)), bg1(static_cast<size_t>(E));
        std::vector<double> bir(static_cast<size_t>(std::max(1, n_ape)) * static_cast<size_t>(E));
        std::vector<double> h_buf(static_cast<size_t>(Ec) * 3u);

        for (int64_t b = b0; b < b1; ++b) {
            const double *ub = U_batch + static_cast<size_t>(b) * static_cast<size_t>(E) * 4u;
            for (int32_t e = 0; e < E; ++e) {
                U[e] = {ub[e * 4 + 0], ub[e * 4 + 1], ub[e * 4 + 2], ub[e * 4 + 3]};
            }
            double *go = gS_out + static_cast<size_t>(b) * static_cast<size_t>(E3);
            double S_val = 0.0;
            w2_su2_cond_grad_and_h_seq(U.data(), Vc.data(), n_ape, alpha, lam,
                                       go, h_buf.data(), &S_val, lat,
                                       bU.data(), bir.data(), bg0.data(), bg1.data());
            S_out[b] = S_val;
            double hxi = 0.0;
            for (int32_t i = 0; i < Ec * 3; ++i) hxi += xi_in[i] * h_buf[i];
            h_xi_out[b] = hxi;
        }
    });
    return 0;
}

} // namespace ymcore
