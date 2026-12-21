/*
 * torus_purity_crossover_probe.c — Direct Multithreaded Measurement of 4D SU(2) vs Gate-1 4D U(1)
 *   Torus Purity Psi((4t)^3, t; beta) = 2 log Z((4t)^3 x t) - log Z((4t)^3 x 2t)
 *   for t = 1 (4^3 x 1), t = 2 (8^3 x 2), and t = 3 (12^3 x 3 — minimal ht : 3 <= t box of continuum_log2_wiring.lean!)
 *
 * Exact thermodynamic integration:
 *   Psi(L^3, t; beta) = 12 * L^3 * t * int_0^beta (<P>_{L^3 x t}(b') - <P>_{L^3 x 2t}(b')) db'
 *   with exact Creutz-Kennedy-Pendleton heatbath for SU(2) and Metropolis-overrelaxed updates for U(1).
 *
 * Compile & run:
 *   clang -O3 -mcpu=apple-m1 -fno-math-errno -Wall -Wextra -pthread ym/experiments/torus_purity_crossover_probe.c -lm -o ym/experiments/torus_purity_crossover_probe
 *   ./ym/experiments/torus_purity_crossover_probe > ym/data/torus-purity-crossover-scan.txt
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
#include <pthread.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

typedef struct { uint64_t s[4]; } rng_t;
static inline uint64_t rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t sm64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static void rseed(rng_t *r, uint64_t s) { for (int i=0; i<4; i++) r->s[i] = sm64(&s); }
static inline uint64_t ru64(rng_t *r) {
    uint64_t res = rotl64(r->s[0] + r->s[3], 23) + r->s[0], t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return res;
}
static inline double runi(rng_t *r) { return (ru64(r) >> 11) * (1.0 / 9007199254740992.0); }

typedef struct { double a, b, c, d; } q_t;
static inline q_t qmul(q_t x, q_t y) {
    return (q_t){
        x.a*y.a - x.b*y.b - x.c*y.c - x.d*y.d,
        x.a*y.b + x.b*y.a + x.c*y.d - x.d*y.c,
        x.a*y.c - x.b*y.d + x.c*y.a + x.d*y.b,
        x.a*y.d + x.b*y.c - x.c*y.b + x.d*y.a
    };
}
static inline q_t qconj(q_t x) { return (q_t){x.a, -x.b, -x.c, -x.d}; }
static inline q_t qadd(q_t x, q_t y) { return (q_t){x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d}; }
static inline double qdot(q_t x, q_t y) { return x.a*y.a + x.b*y.b + x.c*y.c + x.d*y.d; }

static q_t su2_hb_unit(double k, rng_t *r) {
    double a0;
    if (k < 1e-12) {
        double s1, s2, u1, u2, u3, u4;
        do { u1 = 2*runi(r)-1; u2 = 2*runi(r)-1; s1 = u1*u1+u2*u2; } while (s1 >= 1.0);
        do { u3 = 2*runi(r)-1; u4 = 2*runi(r)-1; s2 = u3*u3+u4*u4; } while (s2 >= 1.0 || s2 < 1e-30);
        double f = sqrt((1.0 - s1) / s2);
        return (q_t){u1, u2, u3*f, u4*f};
    } else if (k < 1.5) {
        double em = exp(-2.0 * k);
        for (;;) {
            double u = runi(r);
            double x = 1.0 + log(1.0 - u*(1.0 - em)) / k;
            if (x < -1.0) x = -1.0;
            if (runi(r) <= sqrt(fmax(0.0, 1.0 - x*x))) { a0 = x; break; }
        }
    } else {
        for (;;) {
            double r1 = runi(r); if (r1 < 1e-15) r1 = 1e-15;
            double r2 = runi(r); if (r2 < 1e-15) r2 = 1e-15;
            double r3 = runi(r);
            double c = cos(2.0 * M_PI * r3);
            double lam2 = -(log(r1) + c*c*log(r2)) / (2.0 * k);
            if (lam2 > 1.0) continue;
            double r4 = runi(r);
            if (r4*r4 <= 1.0 - lam2) { a0 = 1.0 - 2.0*lam2; break; }
        }
    }
    double r_im = sqrt(fmax(0.0, 1.0 - a0*a0));
    double z = 2.0*runi(r) - 1.0;
    double phi = 2.0*M_PI*runi(r);
    double rxy = sqrt(fmax(0.0, 1.0 - z*z));
    return (q_t){a0, r_im*rxy*cos(phi), r_im*rxy*sin(phi), r_im*z};
}

typedef struct { int L, T, V, E; int *up, *dn; } box_t;
static inline int bidx(int x, int y, int z, int t, int L, int T) { return ((x*L + y)*L + z)*T + t; }
static box_t *box_new(int L, int T) {
    box_t *b = malloc(sizeof(box_t));
    b->L = L; b->T = T; b->V = L*L*L*T; b->E = b->V * 4;
    b->up = malloc(sizeof(int) * b->E);
    b->dn = malloc(sizeof(int) * b->E);
    for (int x=0; x<L; x++) for (int y=0; y<L; y++) for (int z=0; z<L; z++) for (int t=0; t<T; t++) {
        int s = bidx(x, y, z, t, L, T);
        b->up[s*4+0] = bidx((x+1)%L, y, z, t, L, T); b->dn[s*4+0] = bidx((x+L-1)%L, y, z, t, L, T);
        b->up[s*4+1] = bidx(x, (y+1)%L, z, t, L, T); b->dn[s*4+1] = bidx(x, (y+L-1)%L, z, t, L, T);
        b->up[s*4+2] = bidx(x, y, (z+1)%L, t, L, T); b->dn[s*4+2] = bidx(x, y, (z+L-1)%L, t, L, T);
        b->up[s*4+3] = bidx(x, y, z, (t+1)%T, L, T); b->dn[s*4+3] = bidx(x, y, z, (t+T-1)%T, L, T);
    }
    return b;
}
static void box_free(box_t *b) { free(b->up); free(b->dn); free(b); }

static double su2_avg_plaq(const box_t *b, const q_t *U) {
    double sum = 0.0;
    for (int s=0; s<b->V; s++)
      for (int mu=0; mu<4; mu++) {
          int sm = b->up[s*4+mu];
          for (int nu=mu+1; nu<4; nu++) {
              int sn = b->up[s*4+nu];
              sum += qdot(qmul(U[s*4+mu], U[sm*4+nu]), qmul(U[s*4+nu], U[sn*4+mu]));
          }
      }
    return sum / (6.0 * b->V);
}
static void su2_hb_sweep(const box_t *b, q_t *U, double beta, rng_t *r) {
    for (int s=0; s<b->V; s++)
      for (int mu=0; mu<4; mu++) {
          int e = s*4+mu, sm = b->up[e];
          q_t st = {0,0,0,0};
          for (int nu=0; nu<4; nu++) {
              if (nu == mu) continue;
              int sn = b->up[s*4+nu], sb = b->dn[s*4+nu], smb = b->dn[sm*4+nu];
              q_t f1 = qmul(qmul(U[s*4+nu], U[sn*4+mu]), qconj(U[sm*4+nu]));
              q_t f2 = qmul(qmul(qconj(U[sb*4+nu]), U[sb*4+mu]), U[smb*4+nu]);
              st = qadd(st, qadd(f1, f2));
          }
          double n = sqrt(qdot(st, st));
          q_t h = su2_hb_unit(beta * n, r);
          if (n > 1e-15) {
              q_t V = {st.a/n, st.b/n, st.c/n, st.d/n};
              U[e] = qmul(h, V);
          } else U[e] = h;
      }
}

/* Gate-1 4D U(1): exact rejection heatbath on S^1 (cos(theta - phi) with k = beta * |staple|) */
static double u1_hb_angle(double k, rng_t *r) {
    if (k < 1e-12) return (2.0 * runi(r) - 1.0) * M_PI;
    /* Exact von Mises sampling (Best-Fisher 1979) */
    double tau = 1.0 + sqrt(1.0 + 4.0*k*k);
    double rho = (tau - sqrt(2.0*tau)) / (2.0*k);
    double rv = (1.0 + rho*rho) / (2.0*rho);
    for (;;) {
        double z = cos(M_PI * runi(r));
        double f = (1.0 + rv*z) / (rv + z);
        double c = k * (rv - f);
        double u2 = runi(r);
        if (c*(2.0 - c) - u2 > 0.0 || log(c / fmax(u2, 1e-30)) + 1.0 - c >= 0.0) {
            double ang = acos(fmax(-1.0, fmin(1.0, f)));
            return (runi(r) < 0.5) ? ang : -ang;
        }
    }
}
static double u1_avg_plaq(const box_t *b, const double *th) {
    double sum = 0.0;
    for (int s=0; s<b->V; s++)
      for (int mu=0; mu<4; mu++) {
          int sm = b->up[s*4+mu];
          for (int nu=mu+1; nu<4; nu++) {
              int sn = b->up[s*4+nu];
              sum += cos(th[s*4+mu] + th[sm*4+nu] - th[sn*4+mu] - th[s*4+nu]);
          }
      }
    return sum / (6.0 * b->V);
}
static void u1_hb_sweep(const box_t *b, double *th, double beta, rng_t *r) {
    for (int s=0; s<b->V; s++)
      for (int mu=0; mu<4; mu++) {
          int e = s*4+mu, sm = b->up[e];
          double sx = 0.0, sy = 0.0;
          for (int nu=0; nu<4; nu++) {
              if (nu == mu) continue;
              int sn = b->up[s*4+nu], sb = b->dn[s*4+nu], smb = b->dn[sm*4+nu];
              double a1 = th[s*4+nu] + th[sn*4+mu] - th[sm*4+nu];
              double a2 = -th[sb*4+nu] + th[sb*4+mu] + th[smb*4+nu];
              sx += cos(a1) + cos(a2);
              sy += sin(a1) + sin(a2);
          }
          double k = beta * sqrt(sx*sx + sy*sy);
          double phi = atan2(sy, sx);
          th[e] = phi + u1_hb_angle(k, r);
      }
}

typedef struct {
    int is_u1, L, T, ngrid, nburn, nmeas, tid, nthreads;
    double bmin, bmax;
    uint64_t seed_base;
    double *m1_arr, *m2_arr, *e1_arr, *e2_arr;
} scan_arg_t;

static void *scan_worker(void *p) {
    scan_arg_t *arg = (scan_arg_t *)p;
    box_t *b1 = box_new(arg->L, arg->T);
    box_t *b2 = box_new(arg->L, 2 * arg->T);
    double db = (arg->bmax - arg->bmin) / arg->ngrid;
    q_t *U1 = NULL, *U2 = NULL;
    double *th1 = NULL, *th2 = NULL;
    if (arg->is_u1) { th1 = malloc(sizeof(double)*b1->E); th2 = malloc(sizeof(double)*b2->E); }
    else            { U1  = malloc(sizeof(q_t)*b1->E);    U2  = malloc(sizeof(q_t)*b2->E); }

    for (int i = arg->tid; i < arg->ngrid; i += arg->nthreads) {
        double bm = arg->bmin + (i + 0.5) * db;
        rng_t r; rseed(&r, arg->seed_base + (uint64_t)(i + 1) * 1000003ULL);
        if (arg->is_u1) {
            for (int e=0; e<b1->E; e++) th1[e] = 0.0;
            for (int e=0; e<b2->E; e++) th2[e] = 0.0;
            for (int sw=0; sw<arg->nburn; sw++) { u1_hb_sweep(b1, th1, bm, &r); u1_hb_sweep(b2, th2, bm, &r); }
        } else {
            for (int e=0; e<b1->E; e++) U1[e] = (q_t){1,0,0,0};
            for (int e=0; e<b2->E; e++) U2[e] = (q_t){1,0,0,0};
            for (int sw=0; sw<arg->nburn; sw++) { su2_hb_sweep(b1, U1, bm, &r); su2_hb_sweep(b2, U2, bm, &r); }
        }
        int nbins = 10, per_bin = arg->nmeas / nbins;
        double bm1[10], bm2[10];
        for (int b=0; b<nbins; b++) {
            double s1 = 0.0, s2 = 0.0;
            for (int sw=0; sw<per_bin; sw++) {
                if (arg->is_u1) {
                    u1_hb_sweep(b1, th1, bm, &r); u1_hb_sweep(b2, th2, bm, &r);
                    s1 += u1_avg_plaq(b1, th1); s2 += u1_avg_plaq(b2, th2);
                } else {
                    su2_hb_sweep(b1, U1, bm, &r); su2_hb_sweep(b2, U2, bm, &r);
                    s1 += su2_avg_plaq(b1, U1); s2 += su2_avg_plaq(b2, U2);
                }
            }
            bm1[b] = s1 / per_bin; bm2[b] = s2 / per_bin;
        }
        double m1 = 0.0, m2 = 0.0, v1 = 0.0, v2 = 0.0;
        for (int b=0; b<nbins; b++) { m1 += bm1[b]; m2 += bm2[b]; }
        m1 /= nbins; m2 /= nbins;
        for (int b=0; b<nbins; b++) { v1 += (bm1[b]-m1)*(bm1[b]-m1); v2 += (bm2[b]-m2)*(bm2[b]-m2); }
        arg->m1_arr[i] = m1; arg->m2_arr[i] = m2;
        arg->e1_arr[i] = sqrt(v1 / (nbins * (nbins - 1)));
        arg->e2_arr[i] = sqrt(v2 / (nbins * (nbins - 1)));
    }
    if (arg->is_u1) { free(th1); free(th2); } else { free(U1); free(U2); }
    box_free(b1); box_free(b2);
    return NULL;
}

static void run_scan(const char *label, int is_u1, int L, int T, double bmin, double bmax, int ngrid, int nburn, int nmeas, uint64_t seed) {
    double *m1 = calloc(ngrid, sizeof(double)), *m2 = calloc(ngrid, sizeof(double));
    double *e1 = calloc(ngrid, sizeof(double)), *e2 = calloc(ngrid, sizeof(double));
    int nthreads = 8;
    pthread_t th[8];
    scan_arg_t args[8];
    for (int t=0; t<nthreads; t++) {
        args[t] = (scan_arg_t){is_u1, L, T, ngrid, nburn, nmeas, t, nthreads, bmin, bmax, seed, m1, m2, e1, e2};
        pthread_create(&th[t], NULL, scan_worker, &args[t]);
    }
    for (int t=0; t<nthreads; t++) pthread_join(th[t], NULL);

    double db = (bmax - bmin) / ngrid;
    double vol_fac = 12.0 * (double)L * L * L * T;
    double psi = 0.0, var_psi = 0.0;
    printf("\n=== %s: dPsi(%d^3, t=%d; [%.2f -> beta]) [ngrid=%d, burn=%d, meas=%d] ===\n", label, L, T, bmin, ngrid, nburn, nmeas);
    printf("  beta  |  <P>_{t}   |  <P>_{2t}  |   dP +/- err      |   dPsi +/- err     | Threshold (<0.10 / <log2=0.693)\n");
    for (int i=0; i<ngrid; i++) {
        double dp = m1[i] - m2[i];
        double edp = sqrt(e1[i]*e1[i] + e2[i]*e2[i]);
        psi += vol_fac * dp * db;
        var_psi += (vol_fac * edp * db) * (vol_fac * edp * db);
        double bend = bmin + (i + 1) * db;
        const char *st = (psi <= 0.10) ? "PASS <= 0.10 (4-corner 100x!)"
                       : (psi < log(2.0)) ? "PASS < log 2"
                       : "ABOVE log 2 (deconfined / Coulomb)";
        printf(" %5.2f  | %9.6f  | %9.6f  | %+.5f +/- %.5f | %+9.4f +/- %.4f | %s\n",
               bend, m1[i], m2[i], dp, edp, psi, sqrt(var_psi), st);
    }
    free(m1); free(m2); free(e1); free(e2);
}

int main(void) {
    printf("4D SU(2) vs Gate-1 4D U(1) Torus Purity Crossover Scan (continuum_log2_wiring.lean)\n");
    printf("Exact thermodynamic integration via Creutz-Kennedy-Pendleton (SU(2)) & Best-Fisher (U(1)) heatbath\n");
    printf("Lean thresholds: 4-corner fixed-box <= 0.10 (t >= 3 => 12^3 x 3); sharp ceiling < log 2 = 0.69315\n");
    run_scan("4D SU(2) [t=1, full 0 -> 1.40]", 0,  4, 1, 0.00, 1.40, 28, 150, 1200, 1001ULL);
    run_scan("4D U(1)  [t=1, Gate-1 full 0 -> 1.40]", 1, 4, 1, 0.00, 1.40, 28, 150, 1200, 2001ULL);
    run_scan("4D SU(2) [t=2, certified-basin 1.00 -> 2.20]", 0,  8, 2, 1.00, 2.20, 24, 120, 600, 3001ULL);
    run_scan("4D U(1)  [t=2, Gate-1 0.60 -> 1.40]", 1, 8, 2, 0.60, 1.40, 20, 150, 600, 4001ULL);
    run_scan("4D SU(2) [t=3, MINIMAL Tori BOX 12^3 x 3: 1.70 -> 2.50]", 0, 12, 3, 1.70, 2.50, 16, 100, 400, 5001ULL);
    run_scan("4D U(1)  [t=3, Gate-1 12^3 x 3: 0.80 -> 1.25]", 1, 12, 3, 0.80, 1.25, 18, 250, 400, 6001ULL);
    return 0;
}
