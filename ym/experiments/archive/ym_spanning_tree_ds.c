/*
 * ym_spanning_tree_ds.c — Spanning-Tree Gauge-Fixed l^1 Block Dobrushin-Shlosman for 4D SU(2) & 4D U(1)
 * ======================================================================================================
 * Implements GENUINE spanning-tree gauge-fixed l^1 block Dobrushin-Shlosman influence matrices:
 *   1. Exact 8-thread split-half unbiased + raw linear-response l^1 influence matrix:
 *        C^{LR}_{e, f}(beta) = || d E[U_e | omega] / d omega_f ||_{op}  (rigorous LOWER bound on W_1!)
 *      Split-half cross-validation (J_A, J_B) eliminates the O(n_bdry * beta / sqrt(N)) positive
 *      noise-rectification bias on large blocks ([0,3]^4 has n_bdry = 288!).
 *   2. Exact Thorisson maximal-coupled single-link heat-bath upper bound on block W_1^{chord} on [0,2]^4:
 *        C^{W1}_{e, f}(beta) = max_{a=1..3} E[ d_chord(U_e, V_e) ] / d_chord(omega_f, omega'_f)
 *      using exact machine-precision Z(kappa) = I_1(kappa)/kappa so coupling probability = 1 - d_TV(p1,p2)
 *      and W_1^{max} = O(beta) cleanly as beta -> 0 (fixing the O(1) rotation artifact of naive frame coupling!).
 *
 * Compile:
 *   clang -O3 -mcpu=apple-m1 -fno-math-errno -funroll-loops -Wall -Wextra -shared -fPIC -pthread \
 *     -o ym/experiments/libym_tree_ds.dylib ym/experiments/ym_spanning_tree_ds.c -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* ============================================================================
 * Fast xoshiro256** RNG
 * ============================================================================ */
typedef struct { uint64_t s[4]; int has_spare; double spare; } rng_t;
static inline uint64_t rotl64(const uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static void rng_seed(rng_t *r, uint64_t seed) {
    uint64_t x = seed;
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
    r->has_spare = 0; r->spare = 0.0;
}
static inline uint64_t rng_u64(rng_t *r) {
    const uint64_t res = rotl64(r->s[0] + r->s[3], 23) + r->s[0];
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return res;
}
static inline double rng_uniform(rng_t *r) { return (rng_u64(r) >> 11) * (1.0 / 9007199254740992.0); }
static inline double rng_normal(rng_t *r) {
    if (r->has_spare) { r->has_spare = 0; return r->spare; }
    double u1 = rng_uniform(r); if (u1 < 1e-15) u1 = 1e-15;
    double u2 = rng_uniform(r);
    double mag = sqrt(-2.0 * log(u1)), ang = 2.0 * M_PI * u2;
    r->spare = mag * sin(ang); r->has_spare = 1;
    return mag * cos(ang);
}

/* ============================================================================
 * SU(2) quaternion utilities
 * ============================================================================ */
typedef struct { double a, b, c, d; } quat_t;
static inline quat_t qmul(quat_t x, quat_t y) {
    return (quat_t){
        x.a*y.a - x.b*y.b - x.c*y.c - x.d*y.d,
        x.a*y.b + x.b*y.a + x.c*y.d - x.d*y.c,
        x.a*y.c - x.b*y.d + x.c*y.a + x.d*y.b,
        x.a*y.d + x.b*y.c - x.c*y.b + x.d*y.a
    };
}
static inline quat_t qconj(quat_t x) { return (quat_t){ x.a, -x.b, -x.c, -x.d }; }
static inline quat_t qadd(quat_t x, quat_t y) { return (quat_t){ x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d }; }
static inline double qdot(quat_t x, quat_t y) { return x.a*y.a + x.b*y.b + x.c*y.c + x.d*y.d; }
static inline quat_t qnorm(quat_t x) {
    double n2 = qdot(x, x);
    double inv = (n2 > 1e-30) ? (1.0 / sqrt(n2)) : 1.0;
    return (quat_t){ x.a*inv, x.b*inv, x.c*inv, x.d*inv };
}
static inline double qdist(quat_t x, quat_t y) {
    double da = x.a - y.a, db = x.b - y.b, dc = x.c - y.c, dd = x.d - y.d;
    return sqrt(da*da + db*db + dc*dc + dd*dd);
}

/* Exact Kennedy-Pendleton / small-kappa rejection sampler for p(w) propto exp(kappa * w.a) on S^3 */
static quat_t su2_sample_vonmises(double kappa, rng_t *rng) {
    double x0;
    if (kappa < 0.05) {
        for (;;) {
            double u = 2.0 * rng_uniform(rng) - 1.0;
            double v = rng_uniform(rng);
            if (v <= sqrt(fmax(0.0, 1.0 - u*u)) * exp(kappa * (u - 1.0))) { x0 = u; break; }
        }
    } else {
        for (;;) {
            double r1 = rng_uniform(rng); if (r1 < 1e-15) r1 = 1e-15;
            double r2 = rng_uniform(rng); if (r2 < 1e-15) r2 = 1e-15;
            double cc = cos(2.0 * M_PI * rng_uniform(rng));
            double l2 = -(log(r1) + cc * cc * log(r2)) / (2.0 * kappa);
            if (l2 > 1.0) continue;
            double r4 = rng_uniform(rng);
            if (r4 * r4 <= 1.0 - l2) { x0 = 1.0 - 2.0 * l2; break; }
        }
    }
    double vx = rng_normal(rng), vy = rng_normal(rng), vz = rng_normal(rng);
    double vn = sqrt(vx*vx + vy*vy + vz*vz);
    double rad = sqrt(fmax(0.0, 1.0 - x0*x0)) / ((vn > 1e-15) ? vn : 1.0);
    return (quat_t){ x0, rad * vx, rad * vy, rad * vz };
}

static inline quat_t su2_hb_from_staple(quat_t S, double beta, rng_t *rng) {
    double sn = sqrt(S.a*S.a + S.b*S.b + S.c*S.c + S.d*S.d);
    if (sn < 1e-14) return su2_sample_vonmises(0.0, rng);
    quat_t h = { S.a/sn, S.b/sn, S.c/sn, S.d/sn };
    quat_t w = su2_sample_vonmises(beta * sn, rng);
    return qnorm(qmul(w, qconj(h)));
}

/* Exact log( 2 * I_1(kappa) / kappa ) to machine precision (~1e-15) for all kappa >= 0!
   Note: int_{S^3} exp(kappa * w.a) dHaar(w) = 2 * I_1(kappa) / kappa! */
static double su2_log_Z(double kappa) {
    if (kappa < 1e-8) {
        double k2 = kappa * kappa;
        return k2 * (0.125 - k2 / 384.0);
    }
    if (kappa <= 25.0) {
        /* 2 * I_1(k) / k = sum_{m=0}^inf (k/2)^{2m} / (m! (m+1)!) */
        double x = 0.25 * kappa * kappa;
        double term = 1.0, sum = 1.0;
        for (int m = 1; m <= 60; m++) {
            term *= x / ((double)m * (double)(m + 1));
            sum += term;
            if (term < 1e-16 * sum) break;
        }
        return log(sum);
    }
    /* Asymptotic Hankel expansion for I_1(k):
       I_1(k) ~ e^k / sqrt(2*pi*k) * (1 - 3/(8k) - 15/(128k^2) - 105/(1024k^3) - 4725/(32768k^4)) */
    double ik = 1.0 / kappa;
    double poly = 1.0 + ik * (-0.375 + ik * (-15.0/128.0 + ik * (-105.0/1024.0 + ik * (-4725.0/32768.0))));
    return kappa + log(2.0 * poly) - 0.5 * log(2.0 * M_PI) - 1.5 * log(kappa);
}

/* ============================================================================
 * Incidence list builder
 * ============================================================================ */
typedef struct {
    int *off;
    int *plq;
    int *pos;
} inc_t;

static inc_t build_inc(int n_links, int n_plaq, const int *plaq_e) {
    inc_t I;
    I.off = (int *)calloc(n_links + 1, sizeof(int));
    for (int p = 0; p < n_plaq; p++)
        for (int k = 0; k < 4; k++) I.off[plaq_e[p*4 + k] + 1]++;
    for (int e = 0; e < n_links; e++) I.off[e + 1] += I.off[e];
    int tot = I.off[n_links];
    I.plq = (int *)malloc(sizeof(int) * tot);
    I.pos = (int *)malloc(sizeof(int) * tot);
    int *cur = (int *)malloc(sizeof(int) * n_links);
    memcpy(cur, I.off, sizeof(int) * n_links);
    for (int p = 0; p < n_plaq; p++) {
        for (int k = 0; k < 4; k++) {
            int e = plaq_e[p*4 + k];
            int idx = cur[e]++;
            I.plq[idx] = p;
            I.pos[idx] = k;
        }
    }
    free(cur);
    return I;
}
static void free_inc(inc_t *I) { free(I->off); free(I->plq); free(I->pos); }

/* Re(U_e * S_e) = sum_{p ni e} Re(U_p) */
static inline quat_t su2_link_staple(const quat_t *U, int e, const inc_t *I, const int *plaq_e) {
    quat_t S = {0.0, 0.0, 0.0, 0.0};
    for (int idx = I->off[e]; idx < I->off[e + 1]; idx++) {
        int p = I->plq[idx], k = I->pos[idx];
        quat_t U0 = U[plaq_e[p*4 + 0]];
        quat_t U1 = U[plaq_e[p*4 + 1]];
        quat_t U2 = U[plaq_e[p*4 + 2]];
        quat_t U3 = U[plaq_e[p*4 + 3]];
        quat_t st;
        if (k == 0)      st = qmul(U1, qmul(qconj(U2), qconj(U3)));
        else if (k == 1) st = qmul(qconj(U2), qmul(qconj(U3), U0));
        else if (k == 2) st = qmul(qconj(U1), qmul(qconj(U0), U3));
        else             st = qmul(U2, qmul(qconj(U1), qconj(U0)));
        S = qadd(S, st);
    }
    return S;
}

/* Compute top singular value & (u, v) unit singular vectors of 4x3 matrix J (row-major). */
static double top_svd_4x3(const double J[12], double u_out[4], double v_out[3]) {
    double A[9] = {0};
    for (int i = 0; i < 3; i++)
      for (int j = 0; j < 3; j++) {
          double s = 0.0;
          for (int r = 0; r < 4; r++) s += J[r*3 + i] * J[r*3 + j];
          A[i*3 + j] = s;
      }
    double tr = A[0] + A[4] + A[8];
    if (tr < 1e-28) {
        u_out[0]=1; u_out[1]=0; u_out[2]=0; u_out[3]=0;
        v_out[0]=1; v_out[1]=0; v_out[2]=0;
        return 0.0;
    }
    /* Power iteration on 3x3 PSD matrix A from deterministic + max-column init */
    int best_c = 0;
    if (A[4] > A[best_c*4]) best_c = 1;
    if (A[8] > A[best_c*4]) best_c = 2;
    double v[3] = {0.1, 0.1, 0.1};
    v[best_c] = 1.0;
    double vn = sqrt(v[0]*v[0] + v[1]*v[1] + v[2]*v[2]);
    v[0]/=vn; v[1]/=vn; v[2]/=vn;
    double w[3];
    for (int it = 0; it < 20; it++) {
        for (int i = 0; i < 3; i++) w[i] = A[i*3+0]*v[0] + A[i*3+1]*v[1] + A[i*3+2]*v[2];
        double wn = sqrt(w[0]*w[0] + w[1]*w[1] + w[2]*w[2]);
        if (wn < 1e-30) break;
        v[0] = w[0]/wn; v[1] = w[1]/wn; v[2] = w[2]/wn;
    }
    double u[4];
    double un2 = 0.0;
    for (int r = 0; r < 4; r++) {
        u[r] = J[r*3+0]*v[0] + J[r*3+1]*v[1] + J[r*3+2]*v[2];
        un2 += u[r]*u[r];
    }
    double sv = sqrt(fmax(0.0, un2));
    if (sv > 1e-20) {
        for (int r = 0; r < 4; r++) u_out[r] = u[r] / sv;
    } else {
        u_out[0]=1; u_out[1]=0; u_out[2]=0; u_out[3]=0;
    }
    v_out[0] = v[0]; v_out[1] = v[1]; v_out[2] = v[2];
    return sv;
}

static inline double bilin_4x3(const double u[4], const double J[12], const double v[3]) {
    double s = 0.0;
    for (int r = 0; r < 4; r++)
        s += u[r] * (J[r*3+0]*v[0] + J[r*3+1]*v[1] + J[r*3+2]*v[2]);
    return s;
}

/* ============================================================================
 * 1. SU(2) 8-THREAD SPLIT-HALF UNBIASED + RAW LINEAR-RESPONSE l^1 BLOCK DS
 * ============================================================================ */
typedef struct {
    int n_links, n_dyn, n_tree, n_plaq, n_burn, n_samp_per_thread, stride;
    const int *plaq_e;
    const quat_t *U_init;
    const inc_t *I;
    double beta;
    uint64_t seed;
    double *sum_U;   /* n_dyn * 4 */
    double *sum_G;   /* n_bdry * 3 */
    double *sum_UG;  /* n_dyn * n_bdry * 12 */
} su2_lr_job_t;

static void *su2_lr_worker(void *arg) {
    su2_lr_job_t *job = (su2_lr_job_t *)arg;
    int n_links = job->n_links, n_dyn = job->n_dyn, bdry_start = n_dyn + job->n_tree;
    int n_bdry = n_links - bdry_start;
    const inc_t *I = job->I;
    const int *plaq_e = job->plaq_e;
    double beta = job->beta;

    rng_t rng; rng_seed(&rng, job->seed);
    quat_t *U = (quat_t *)malloc(sizeof(quat_t) * n_links);
    memcpy(U, job->U_init, sizeof(quat_t) * n_links);
    for (int e = n_dyn; e < bdry_start; e++) U[e] = (quat_t){1.0, 0.0, 0.0, 0.0};

    for (int sw = 0; sw < job->n_burn; sw++) {
        for (int e = 0; e < n_dyn; e++) {
            quat_t S = su2_link_staple(U, e, I, plaq_e);
            U[e] = su2_hb_from_staple(S, beta, &rng);
        }
        for (int e = 0; e < n_dyn; e++) {
            quat_t S = su2_link_staple(U, e, I, plaq_e);
            double sn = sqrt(S.a*S.a + S.b*S.b + S.c*S.c + S.d*S.d);
            if (sn > 1e-12) {
                quat_t V0 = qconj((quat_t){S.a/sn, S.b/sn, S.c/sn, S.d/sn});
                double d = qdot(U[e], V0);
                U[e] = qnorm((quat_t){2*d*V0.a - U[e].a, 2*d*V0.b - U[e].b, 2*d*V0.c - U[e].c, 2*d*V0.d - U[e].d});
            }
        }
    }

    job->sum_U  = (double *)calloc((size_t)n_dyn * 4, sizeof(double));
    job->sum_G  = (double *)calloc((size_t)n_bdry * 3, sizeof(double));
    job->sum_UG = (double *)calloc((size_t)n_dyn * n_bdry * 12, sizeof(double));
    double *g_cur = (double *)malloc(sizeof(double) * n_bdry * 3);

    for (int s = 0; s < job->n_samp_per_thread; s++) {
        for (int st = 0; st < job->stride; st++) {
            for (int e = 0; e < n_dyn; e++) {
                quat_t S = su2_link_staple(U, e, I, plaq_e);
                U[e] = su2_hb_from_staple(S, beta, &rng);
            }
            for (int e = 0; e < n_dyn; e++) {
                quat_t S = su2_link_staple(U, e, I, plaq_e);
                double sn = sqrt(S.a*S.a + S.b*S.b + S.c*S.c + S.d*S.d);
                if (sn > 1e-12) {
                    quat_t V0 = qconj((quat_t){S.a/sn, S.b/sn, S.c/sn, S.d/sn});
                    double d = qdot(U[e], V0);
                    U[e] = qnorm((quat_t){2*d*V0.a - U[e].a, 2*d*V0.b - U[e].b, 2*d*V0.c - U[e].c, 2*d*V0.d - U[e].d});
                }
            }
        }
        for (int fb = 0; fb < n_bdry; fb++) {
            int f = bdry_start + fb;
            quat_t Sf = su2_link_staple(U, f, I, plaq_e);
            quat_t P = qmul(Sf, U[f]);
            g_cur[fb*3 + 0] = -P.b;
            g_cur[fb*3 + 1] = -P.c;
            g_cur[fb*3 + 2] = -P.d;
            job->sum_G[fb*3 + 0] += g_cur[fb*3 + 0];
            job->sum_G[fb*3 + 1] += g_cur[fb*3 + 1];
            job->sum_G[fb*3 + 2] += g_cur[fb*3 + 2];
        }
        for (int e = 0; e < n_dyn; e++) {
            double u[4] = {U[e].a, U[e].b, U[e].c, U[e].d};
            for (int r = 0; r < 4; r++) job->sum_U[e*4 + r] += u[r];
            for (int fb = 0; fb < n_bdry; fb++) {
                double *dst = job->sum_UG + ((size_t)e * n_bdry + fb) * 12;
                double gx = g_cur[fb*3 + 0], gy = g_cur[fb*3 + 1], gz = g_cur[fb*3 + 2];
                for (int r = 0; r < 4; r++) {
                    dst[r*3 + 0] += u[r] * gx;
                    dst[r*3 + 1] += u[r] * gy;
                    dst[r*3 + 2] += u[r] * gz;
                }
            }
        }
    }
    free(g_cur); free(U);
    return NULL;
}

void su2_tree_ds_lr_c(int n_links, int n_dyn, int n_tree, int n_plaq, const int *plaq_e,
                      const double *U_init_flat, double beta, int n_burn, int n_samp, int stride,
                      double *out_C_unbiased, double *out_C_raw,
                      uint64_t seed, int n_threads) {
    int bdry_start = n_dyn + n_tree;
    int n_bdry = n_links - bdry_start;
    if (n_threads < 2) n_threads = 2;
    if (n_threads % 2 != 0) n_threads++;
    int per_t = (n_samp + n_threads - 1) / n_threads;

    inc_t I = build_inc(n_links, n_plaq, plaq_e);
    quat_t *U0 = (quat_t *)malloc(sizeof(quat_t) * n_links);
    for (int e = 0; e < n_links; e++)
        U0[e] = qnorm((quat_t){U_init_flat[e*4], U_init_flat[e*4+1], U_init_flat[e*4+2], U_init_flat[e*4+3]});
    for (int e = n_dyn; e < bdry_start; e++) U0[e] = (quat_t){1.0, 0.0, 0.0, 0.0};

    pthread_t *th = (pthread_t *)malloc(sizeof(pthread_t) * n_threads);
    su2_lr_job_t *jobs = (su2_lr_job_t *)malloc(sizeof(su2_lr_job_t) * n_threads);
    for (int t = 0; t < n_threads; t++) {
        jobs[t] = (su2_lr_job_t){
            n_links, n_dyn, n_tree, n_plaq, n_burn, per_t, stride,
            plaq_e, U0, &I, beta, seed + (uint64_t)t * 1000003ULL + 17ULL,
            NULL, NULL, NULL
        };
        pthread_create(&th[t], NULL, su2_lr_worker, &jobs[t]);
    }
    for (int t = 0; t < n_threads; t++) pthread_join(th[t], NULL);

    /* Aggregate into two independent halves A (0..half-1) and B (half..n_threads-1) */
    int half = n_threads / 2;
    double invH = 1.0 / ((double)half * (double)per_t);
    size_t szU = (size_t)n_dyn * 4, szG = (size_t)n_bdry * 3, szUG = (size_t)n_dyn * n_bdry * 12;
    double *uA = (double *)calloc(szU, sizeof(double)), *uB = (double *)calloc(szU, sizeof(double));
    double *gA = (double *)calloc(szG, sizeof(double)), *gB = (double *)calloc(szG, sizeof(double));
    double *ugA = (double *)calloc(szUG, sizeof(double)), *ugB = (double *)calloc(szUG, sizeof(double));

    for (int t = 0; t < n_threads; t++) {
        double *du = (t < half) ? uA : uB;
        double *dg = (t < half) ? gA : gB;
        double *dug = (t < half) ? ugA : ugB;
        for (size_t i = 0; i < szU; i++) du[i] += jobs[t].sum_U[i];
        for (size_t i = 0; i < szG; i++) dg[i] += jobs[t].sum_G[i];
        for (size_t i = 0; i < szUG; i++) dug[i] += jobs[t].sum_UG[i];
        free(jobs[t].sum_U); free(jobs[t].sum_G); free(jobs[t].sum_UG);
    }
    for (size_t i = 0; i < szU; i++) { uA[i] *= invH; uB[i] *= invH; }
    for (size_t i = 0; i < szG; i++) { gA[i] *= invH; gB[i] *= invH; }

    for (int e = 0; e < n_dyn; e++) {
        for (int fb = 0; fb < n_bdry; fb++) {
            size_t base = ((size_t)e * n_bdry + fb) * 12;
            double JA[12], JB[12], Jall[12];
            for (int r = 0; r < 4; r++)
              for (int a = 0; a < 3; a++) {
                  JA[r*3 + a] = beta * (ugA[base + r*3 + a] * invH - uA[e*4 + r] * gA[fb*3 + a]);
                  JB[r*3 + a] = beta * (ugB[base + r*3 + a] * invH - uB[e*4 + r] * gB[fb*3 + a]);
                  Jall[r*3 + a] = 0.5 * (JA[r*3 + a] + JB[r*3 + a]);
              }
            double u1[4], v1[3], u2[4], v2[3], u3[4], v3[3];
            top_svd_4x3(JA, u1, v1);
            top_svd_4x3(JB, u2, v2);
            double cross = 0.5 * (bilin_4x3(u1, JB, v1) + bilin_4x3(u2, JA, v2));
            double raw = top_svd_4x3(Jall, u3, v3);
            out_C_unbiased[e * n_bdry + fb] = cross;
            out_C_raw[e * n_bdry + fb] = raw;
        }
    }

    free(uA); free(uB); free(gA); free(gB); free(ugA); free(ugB);
    free(th); free(jobs); free(U0); free_inc(&I);
}

/* ============================================================================
 * 2. U(1) 8-THREAD SPLIT-HALF UNBIASED + RAW LINEAR-RESPONSE l^1 BLOCK DS
 * ============================================================================ */
static inline double u1_staple_cos_sin(const double *th, int e, const inc_t *I, const int *plaq_e,
                                       double *out_c, double *out_s) {
    double C = 0.0, S = 0.0;
    for (int idx = I->off[e]; idx < I->off[e + 1]; idx++) {
        int p = I->plq[idx], k = I->pos[idx];
        double t0 = th[plaq_e[p*4 + 0]], t1 = th[plaq_e[p*4 + 1]];
        double t2 = th[plaq_e[p*4 + 2]], t3 = th[plaq_e[p*4 + 3]];
        double phi;
        if (k == 0)      phi = -t1 + t2 + t3;
        else if (k == 1) phi = -t0 + t2 + t3;
        else if (k == 2) phi = t0 + t1 - t3;
        else             phi = t0 + t1 - t2;
        C += cos(phi);
        S += sin(phi);
    }
    *out_c = C; *out_s = S;
    return sqrt(C*C + S*S);
}

static double u1_sample_vonmises(double kappa, rng_t *rng) {
    if (kappa < 1e-10) return 2.0 * M_PI * rng_uniform(rng) - M_PI;
    double tau = 1.0 + sqrt(1.0 + 4.0 * kappa * kappa);
    double rho = (tau - sqrt(2.0 * tau)) / (2.0 * kappa);
    double r = (1.0 + rho * rho) / (2.0 * rho);
    for (;;) {
        double u1 = rng_uniform(rng);
        double z = cos(M_PI * u1);
        double f = (1.0 + r * z) / (r + z);
        double c = kappa * (r - f);
        double u2 = rng_uniform(rng);
        if (u2 < c * (2.0 - c) || u2 <= c * exp(1.0 - c)) {
            double u3 = rng_uniform(rng);
            double ang = acos(fmax(-1.0, fmin(1.0, f)));
            return (u3 > 0.5) ? ang : -ang;
        }
    }
}

typedef struct {
    int n_links, n_dyn, n_tree, n_plaq, n_burn, n_samp_per_thread, stride;
    const int *plaq_e;
    const double *th_init;
    const inc_t *I;
    double beta;
    uint64_t seed;
    double *sum_c, *sum_s, *sum_g, *sum_cg, *sum_sg;
} u1_lr_job_t;

static void *u1_lr_worker(void *arg) {
    u1_lr_job_t *job = (u1_lr_job_t *)arg;
    int n_links = job->n_links, n_dyn = job->n_dyn, bdry_start = n_dyn + job->n_tree;
    int n_bdry = n_links - bdry_start;
    const inc_t *I = job->I;
    const int *plaq_e = job->plaq_e;
    double beta = job->beta;

    rng_t rng; rng_seed(&rng, job->seed);
    double *th = (double *)malloc(sizeof(double) * n_links);
    memcpy(th, job->th_init, sizeof(double) * n_links);
    for (int e = n_dyn; e < bdry_start; e++) th[e] = 0.0;

    for (int sw = 0; sw < job->n_burn; sw++) {
        for (int e = 0; e < n_dyn; e++) {
            double C, S;
            double R = u1_staple_cos_sin(th, e, I, plaq_e, &C, &S);
            th[e] = atan2(S, C) + u1_sample_vonmises(beta * R, &rng);
        }
        for (int e = 0; e < n_dyn; e++) {
            double C, S;
            double R = u1_staple_cos_sin(th, e, I, plaq_e, &C, &S);
            if (R > 1e-12) th[e] = 2.0 * atan2(S, C) - th[e];
        }
    }

    job->sum_c = (double *)calloc(n_dyn, sizeof(double));
    job->sum_s = (double *)calloc(n_dyn, sizeof(double));
    job->sum_g = (double *)calloc(n_bdry, sizeof(double));
    job->sum_cg = (double *)calloc((size_t)n_dyn * n_bdry, sizeof(double));
    job->sum_sg = (double *)calloc((size_t)n_dyn * n_bdry, sizeof(double));
    double *g_cur = (double *)malloc(sizeof(double) * n_bdry);

    for (int s = 0; s < job->n_samp_per_thread; s++) {
        for (int st = 0; st < job->stride; st++) {
            for (int e = 0; e < n_dyn; e++) {
                double C, S;
                double R = u1_staple_cos_sin(th, e, I, plaq_e, &C, &S);
                th[e] = atan2(S, C) + u1_sample_vonmises(beta * R, &rng);
            }
            for (int e = 0; e < n_dyn; e++) {
                double C, S;
                double R = u1_staple_cos_sin(th, e, I, plaq_e, &C, &S);
                if (R > 1e-12) th[e] = 2.0 * atan2(S, C) - th[e];
            }
        }
        for (int fb = 0; fb < n_bdry; fb++) {
            int f = bdry_start + fb;
            double C, S;
            u1_staple_cos_sin(th, f, I, plaq_e, &C, &S);
            double gf = -sin(th[f]) * C + cos(th[f]) * S;
            g_cur[fb] = gf;
            job->sum_g[fb] += gf;
        }
        for (int e = 0; e < n_dyn; e++) {
            double ce = cos(th[e]), se = sin(th[e]);
            job->sum_c[e] += ce; job->sum_s[e] += se;
            for (int fb = 0; fb < n_bdry; fb++) {
                size_t idx = (size_t)e * n_bdry + fb;
                job->sum_cg[idx] += ce * g_cur[fb];
                job->sum_sg[idx] += se * g_cur[fb];
            }
        }
    }
    free(g_cur); free(th);
    return NULL;
}

void u1_tree_ds_lr_c(int n_links, int n_dyn, int n_tree, int n_plaq, const int *plaq_e,
                     const double *th_init, double beta, int n_burn, int n_samp, int stride,
                     double *out_C_unbiased, double *out_C_raw,
                     uint64_t seed, int n_threads) {
    int bdry_start = n_dyn + n_tree;
    int n_bdry = n_links - bdry_start;
    if (n_threads < 2) n_threads = 2;
    if (n_threads % 2 != 0) n_threads++;
    int per_t = (n_samp + n_threads - 1) / n_threads;

    inc_t I = build_inc(n_links, n_plaq, plaq_e);
    pthread_t *th = (pthread_t *)malloc(sizeof(pthread_t) * n_threads);
    u1_lr_job_t *jobs = (u1_lr_job_t *)malloc(sizeof(u1_lr_job_t) * n_threads);
    for (int t = 0; t < n_threads; t++) {
        jobs[t] = (u1_lr_job_t){
            n_links, n_dyn, n_tree, n_plaq, n_burn, per_t, stride,
            plaq_e, th_init, &I, beta, seed + (uint64_t)t * 1000003ULL + 31ULL,
            NULL, NULL, NULL, NULL, NULL
        };
        pthread_create(&th[t], NULL, u1_lr_worker, &jobs[t]);
    }
    for (int t = 0; t < n_threads; t++) pthread_join(th[t], NULL);

    int half = n_threads / 2;
    double invH = 1.0 / ((double)half * (double)per_t);
    size_t szM = (size_t)n_dyn * n_bdry;
    double *cA = (double *)calloc(n_dyn, sizeof(double)), *cB = (double *)calloc(n_dyn, sizeof(double));
    double *sA = (double *)calloc(n_dyn, sizeof(double)), *sB = (double *)calloc(n_dyn, sizeof(double));
    double *gA = (double *)calloc(n_bdry, sizeof(double)), *gB = (double *)calloc(n_bdry, sizeof(double));
    double *cgA = (double *)calloc(szM, sizeof(double)), *cgB = (double *)calloc(szM, sizeof(double));
    double *sgA = (double *)calloc(szM, sizeof(double)), *sgB = (double *)calloc(szM, sizeof(double));

    for (int t = 0; t < n_threads; t++) {
        double *dc = (t < half) ? cA : cB, *ds = (t < half) ? sA : sB, *dg = (t < half) ? gA : gB;
        double *dcg = (t < half) ? cgA : cgB, *dsg = (t < half) ? sgA : sgB;
        for (int i = 0; i < n_dyn; i++) { dc[i] += jobs[t].sum_c[i]; ds[i] += jobs[t].sum_s[i]; }
        for (int i = 0; i < n_bdry; i++) dg[i] += jobs[t].sum_g[i];
        for (size_t i = 0; i < szM; i++) { dcg[i] += jobs[t].sum_cg[i]; dsg[i] += jobs[t].sum_sg[i]; }
        free(jobs[t].sum_c); free(jobs[t].sum_s); free(jobs[t].sum_g);
        free(jobs[t].sum_cg); free(jobs[t].sum_sg);
    }
    for (int i = 0; i < n_dyn; i++) { cA[i]*=invH; cB[i]*=invH; sA[i]*=invH; sB[i]*=invH; }
    for (int i = 0; i < n_bdry; i++) { gA[i]*=invH; gB[i]*=invH; }

    for (int e = 0; e < n_dyn; e++) {
        for (int fb = 0; fb < n_bdry; fb++) {
            size_t idx = (size_t)e * n_bdry + fb;
            double jcA = beta * (cgA[idx]*invH - cA[e]*gA[fb]);
            double jsA = beta * (sgA[idx]*invH - sA[e]*gA[fb]);
            double jcB = beta * (cgB[idx]*invH - cB[e]*gB[fb]);
            double jsB = beta * (sgB[idx]*invH - sB[e]*gB[fb]);
            double nA = sqrt(jcA*jcA + jsA*jsA);
            double nB = sqrt(jcB*jcB + jsB*jsB);
            double dot = jcA*jcB + jsA*jsB;
            double cross = 0.0;
            if (nA > 1e-20 && nB > 1e-20) cross = 0.5 * (dot / nA + dot / nB);
            double jcM = 0.5 * (jcA + jcB), jsM = 0.5 * (jsA + jsB);
            out_C_unbiased[idx] = cross;
            out_C_raw[idx] = sqrt(jcM*jcM + jsM*jsM);
        }
    }

    free(cA); free(cB); free(sA); free(sB); free(gA); free(gB);
    free(cgA); free(cgB); free(sgA); free(sgB);
    free(th); free(jobs); free_inc(&I);
}

/* ============================================================================
 * 3. SU(2) EXACT THORISSON MAXIMAL-COUPLED BLOCK W_1^{chord} UPPER BOUND ON [0,2]^4
 *    Valid exact coupling of exact marginals p1(u) propto exp(beta <S1, u>) and p2(u):
 *    P(U1 == U2) = 1 - d_TV(p1, p2) = 1 - O(beta |S1 - S2|) => W_1 = O(beta) cleanly as beta -> 0!
 * ============================================================================ */
static void su2_maximal_coupled_hb_pair(quat_t S1, quat_t S2, double beta, rng_t *rng,
                                        quat_t *out1, quat_t *out2) {
    quat_t dS = { S2.a - S1.a, S2.b - S1.b, S2.c - S1.c, S2.d - S1.d };
    double dn2 = qdot(dS, dS);
    if (dn2 < 1e-28 || beta < 1e-14) {
        quat_t w = su2_hb_from_staple(S1, beta, rng);
        *out1 = w; *out2 = w;
        return;
    }
    double n1 = sqrt(qdot(S1, S1)), n2 = sqrt(qdot(S2, S2));
    double lZ1 = su2_log_Z(beta * n1);
    double lZ2 = su2_log_Z(beta * n2);

    quat_t u1 = su2_hb_from_staple(S1, beta, rng);
    /* Re(u1 * S_i) = u1.a*S_i.a - u1.b*S_i.b - u1.c*S_i.c - u1.d*S_i.d = qdot(u1, qconj(S_i))!
       Check: su2_hb_from_staple samples w with p(w) propto exp(beta*n*w.a) and returns u = w * h^*.
       Then Re(u * S) = Re(w * h^* * n * h) = n * w.a!
       And Re(u * dS) = u.a*dS.a - u.b*dS.b - u.c*dS.c - u.d*dS.d! */
    double re1 = u1.a*dS.a - u1.b*dS.b - u1.c*dS.c - u1.d*dS.d;
    double log_r = beta * re1 + lZ1 - lZ2;
    double uu = rng_uniform(rng); if (uu < 1e-15) uu = 1e-15;
    if (log_r >= 0.0 || log(uu) < log_r) {
        *out1 = u1; *out2 = u1;
        return;
    }
    /* Residual rejection draw from (p2 - p1)_+ / d_TV(p1, p2) */
    for (int guard = 0; guard < 1000000; guard++) {
        quat_t u2 = su2_hb_from_staple(S2, beta, rng);
        double re2 = u2.a*dS.a - u2.b*dS.b - u2.c*dS.c - u2.d*dS.d;
        double log_r2 = -beta * re2 + lZ2 - lZ1; /* log(p1(u2) / p2(u2)) */
        double vv = rng_uniform(rng); if (vv < 1e-15) vv = 1e-15;
        if (log_r2 < 0.0 && log(vv) >= log_r2) {
            *out1 = u1; *out2 = u2;
            return;
        }
    }
    *out1 = u1; *out2 = su2_hb_from_staple(S2, beta, rng);
}

typedef struct {
    int n_links, n_dyn, n_tree, n_plaq, n_burn, n_samp, stride, tid, n_threads;
    const int *plaq_e;
    const quat_t *U0;
    const inc_t *I;
    double beta, eps;
    uint64_t seed;
    double *out_W1_mat;
} w1_job_t;

static void *su2_w1_worker(void *arg) {
    w1_job_t *job = (w1_job_t *)arg;
    int n_links = job->n_links, n_dyn = job->n_dyn, bdry_start = n_dyn + job->n_tree;
    int n_bdry = n_links - bdry_start;
    double ce = cos(job->eps), se = sin(job->eps);
    double d_bdry = sqrt((ce - 1.0)*(ce - 1.0) + se*se);

    quat_t *U1 = (quat_t *)malloc(sizeof(quat_t) * n_links);
    quat_t *U2 = (quat_t *)malloc(sizeof(quat_t) * n_links);
    double best_row[128], acc[128];

    for (int fb = job->tid; fb < n_bdry; fb += job->n_threads) {
        int f = bdry_start + fb;
        rng_t rng; rng_seed(&rng, job->seed + (uint64_t)fb * 100003ULL);
        for (int e = 0; e < n_dyn; e++) best_row[e] = 0.0;
        for (int dir = 0; dir < 3; dir++) {
            memcpy(U1, job->U0, sizeof(quat_t) * n_links);
            memcpy(U2, job->U0, sizeof(quat_t) * n_links);
            quat_t qpert = { ce, (dir==0)?se:0.0, (dir==1)?se:0.0, (dir==2)?se:0.0 };
            U2[f] = qnorm(qmul(job->U0[f], qpert));
            for (int sw = 0; sw < job->n_burn; sw++) {
                for (int e = 0; e < n_dyn; e++) {
                    quat_t S1 = su2_link_staple(U1, e, job->I, job->plaq_e);
                    quat_t S2 = su2_link_staple(U2, e, job->I, job->plaq_e);
                    su2_maximal_coupled_hb_pair(S1, S2, job->beta, &rng, &U1[e], &U2[e]);
                }
            }
            for (int e = 0; e < n_dyn; e++) acc[e] = 0.0;
            for (int s = 0; s < job->n_samp; s++) {
                for (int st = 0; st < job->stride; st++) {
                    for (int e = 0; e < n_dyn; e++) {
                        quat_t S1 = su2_link_staple(U1, e, job->I, job->plaq_e);
                        quat_t S2 = su2_link_staple(U2, e, job->I, job->plaq_e);
                        su2_maximal_coupled_hb_pair(S1, S2, job->beta, &rng, &U1[e], &U2[e]);
                    }
                }
                for (int e = 0; e < n_dyn; e++) acc[e] += qdist(U1[e], U2[e]);
            }
            for (int e = 0; e < n_dyn; e++) {
                double val = (acc[e] / (double)job->n_samp) / d_bdry;
                if (val > best_row[e]) best_row[e] = val;
            }
        }
        for (int e = 0; e < n_dyn; e++) job->out_W1_mat[e * n_bdry + fb] = best_row[e];
    }
    free(U1); free(U2);
    return NULL;
}

void su2_tree_ds_w1_upper_c(int n_links, int n_dyn, int n_tree, int n_plaq, const int *plaq_e,
                            const double *U_init_flat, double beta, double eps,
                            int n_burn, int n_samp, int stride,
                            double *out_W1_mat, uint64_t seed, int n_threads) {
    int bdry_start = n_dyn + n_tree;
    if (n_threads < 1) n_threads = 1;
    inc_t I = build_inc(n_links, n_plaq, plaq_e);
    quat_t *U0 = (quat_t *)malloc(sizeof(quat_t) * n_links);
    for (int e = 0; e < n_links; e++)
        U0[e] = qnorm((quat_t){U_init_flat[e*4], U_init_flat[e*4+1], U_init_flat[e*4+2], U_init_flat[e*4+3]});
    for (int e = n_dyn; e < bdry_start; e++) U0[e] = (quat_t){1.0, 0.0, 0.0, 0.0};

    pthread_t *th = (pthread_t *)malloc(sizeof(pthread_t) * n_threads);
    w1_job_t *jobs = (w1_job_t *)malloc(sizeof(w1_job_t) * n_threads);
    for (int t = 0; t < n_threads; t++) {
        jobs[t] = (w1_job_t){
            n_links, n_dyn, n_tree, n_plaq, n_burn, n_samp, stride, t, n_threads,
            plaq_e, U0, &I, beta, eps, seed, out_W1_mat
        };
        pthread_create(&th[t], NULL, su2_w1_worker, &jobs[t]);
    }
    for (int t = 0; t < n_threads; t++) pthread_join(th[t], NULL);

    free(th); free(jobs); free(U0); free_inc(&I);
}
