/*
 * ym_u1_qgk.c — 4D U(1) Gate-1 Negative Control for Exact Quantum Green-Kubo theta_EXACT(beta, lam)
 * =================================================================================================
 * Exact 4D U(1) analog of ym_quantum_greenkubo.c (same Wilson action cos(F), same straight/APE
 * 2-link blocking, same soft pinning lam * cos(B_c - V_c), same global-mean multi-chain Langevin
 * Green-Kubo integral, ZERO classical H_BE^{-2} approximation).
 *
 * Because 4D U(1) is Abelian (Ric_{S^1} = 0, beta_0 = 0, no asymptotic freedom), in the UV
 * (beta = 15, 25, 50) theta_GK^{U(1)}(beta, lam) must show ZERO non-Abelian AF shrinkage
 * (staying >= 4.000 up to positive anharmonic O(1/beta) corrections / finite-size effects),
 * cleanly separating SU(2) 1-loop AF running from any pinning/discretization artifact (Gate 1!).
 *
 * Compile:
 *   clang -O3 -mcpu=apple-m1 -fno-math-errno -funroll-loops -Wall -Wextra -shared -fPIC -pthread \
 *     -o ym/experiments/libym_u1_qgk.dylib ym/experiments/ym_u1_qgk.c -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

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

typedef struct { double re, im; } cpx_t;
static inline cpx_t cmul(cpx_t x, cpx_t y) { return (cpx_t){ x.re*y.re - x.im*y.im, x.re*y.im + x.im*y.re }; }
static inline cpx_t cconj(cpx_t x) { return (cpx_t){ x.re, -x.im }; }
static inline cpx_t cadd(cpx_t x, cpx_t y) { return (cpx_t){ x.re + y.re, x.im + y.im }; }
static inline cpx_t cscale(cpx_t x, double s) { return (cpx_t){ x.re * s, x.im * s }; }
static inline double cdot(cpx_t x, cpx_t y) { return x.re*y.re + x.im*y.im; }
static inline cpx_t cunit(double th) { return (cpx_t){ cos(th), sin(th) }; }

typedef struct {
    int L, V, E, Lc, Vc, Ec;
    int *up, *dn, *plq_e, *blk_e1, *blk_e2;
} lat4_t;
static inline int idx4(int x0, int x1, int x2, int x3, int L) { return ((x0*L+x1)*L+x2)*L+x3; }

static lat4_t *lat4_create(int L) {
    lat4_t *lat = (lat4_t *)malloc(sizeof(lat4_t));
    lat->L = L; lat->V = L*L*L*L; lat->E = lat->V * 4;
    lat->up = (int *)malloc(sizeof(int)*lat->E);
    lat->dn = (int *)malloc(sizeof(int)*lat->E);
    lat->plq_e = (int *)malloc(sizeof(int)*lat->V*6*4);
    for (int x0=0; x0<L; x0++)
      for (int x1=0; x1<L; x1++)
        for (int x2=0; x2<L; x2++)
          for (int x3=0; x3<L; x3++) {
              int s = idx4(x0,x1,x2,x3,L);
              lat->up[s*4+0]=idx4((x0+1)%L,x1,x2,x3,L); lat->up[s*4+1]=idx4(x0,(x1+1)%L,x2,x3,L);
              lat->up[s*4+2]=idx4(x0,x1,(x2+1)%L,x3,L); lat->up[s*4+3]=idx4(x0,x1,x2,(x3+1)%L,L);
              lat->dn[s*4+0]=idx4((x0+L-1)%L,x1,x2,x3,L); lat->dn[s*4+1]=idx4(x0,(x1+L-1)%L,x2,x3,L);
              lat->dn[s*4+2]=idx4(x0,x1,(x2+L-1)%L,x3,L); lat->dn[s*4+3]=idx4(x0,x1,x2,(x3+L-1)%L,L);
          }
    int p = 0;
    for (int s=0; s<lat->V; s++)
      for (int mu=0; mu<4; mu++) {
          int smu = lat->up[s*4+mu];
          for (int nu=mu+1; nu<4; nu++) {
              int snu = lat->up[s*4+nu];
              lat->plq_e[p*4+0]=s*4+mu; lat->plq_e[p*4+1]=smu*4+nu;
              lat->plq_e[p*4+2]=snu*4+mu; lat->plq_e[p*4+3]=s*4+nu;
              p++;
          }
      }
    int Lc = L / 2;
    lat->Lc = Lc; lat->Vc = Lc*Lc*Lc*Lc; lat->Ec = lat->Vc * 4;
    lat->blk_e1 = (int *)malloc(sizeof(int)*lat->Ec);
    lat->blk_e2 = (int *)malloc(sizeof(int)*lat->Ec);
    for (int x0=0; x0<Lc; x0++)
      for (int x1=0; x1<Lc; x1++)
        for (int x2=0; x2<Lc; x2++)
          for (int x3=0; x3<Lc; x3++) {
              int sc = idx4(x0,x1,x2,x3,Lc);
              int sf1 = idx4(2*x0,2*x1,2*x2,2*x3,L);
              for (int mu=0; mu<4; mu++) {
                  int ec = sc*4 + mu;
                  int sf2 = lat->up[sf1*4 + mu];
                  lat->blk_e1[ec] = sf1*4 + mu;
                  lat->blk_e2[ec] = sf2*4 + mu;
              }
          }
    return lat;
}
static void lat4_free(lat4_t *lat) {
    free(lat->up); free(lat->dn); free(lat->plq_e); free(lat->blk_e1); free(lat->blk_e2); free(lat);
}

static void u1_ape_fwd(const cpx_t *Zin, cpx_t *Zout, double *inv_r, const lat4_t *lat, double alpha) {
    int N = lat->V; double w0 = 1.0 - alpha, ws = alpha / 6.0;
    for (int s = 0; s < N; s++)
      for (int mu = 0; mu < 4; mu++) {
          int e = s*4 + mu, spm = lat->up[e];
          cpx_t M = cscale(Zin[e], w0);
          for (int nu = 0; nu < 4; nu++) {
              if (nu == mu) continue;
              int spn = lat->up[s*4+nu], smn = lat->dn[s*4+nu], spmn = lat->dn[spm*4+nu];
              cpx_t sf = cmul(cmul(Zin[s*4+nu], Zin[spn*4+mu]), cconj(Zin[spm*4+nu]));
              cpx_t sb = cmul(cmul(cconj(Zin[smn*4+nu]), Zin[smn*4+mu]), Zin[spmn*4+nu]);
              M.re += ws*(sf.re + sb.re);
              M.im += ws*(sf.im + sb.im);
          }
          double r = sqrt(cdot(M, M)), ir = (r > 1e-24) ? (1.0 / r) : 1.0;
          inv_r[e] = ir;
          Zout[e] = cscale(M, ir);
      }
}

static void u1_ape_bwd(const cpx_t *Zin, const cpx_t *Zout, const double *inv_r,
                       const cpx_t *gW, cpx_t *gZ, const lat4_t *lat, double alpha) {
    int N = lat->V, E = lat->E; double w0 = 1.0 - alpha, ws = alpha / 6.0;
    memset(gZ, 0, sizeof(cpx_t)*E);
    for (int s = 0; s < N; s++)
      for (int mu = 0; mu < 4; mu++) {
          int e = s*4 + mu, spm = lat->up[e];
          double dot = cdot(gW[e], Zout[e]), ir = inv_r[e];
          cpx_t gM = { (gW[e].re - dot*Zout[e].re)*ir, (gW[e].im - dot*Zout[e].im)*ir };
          gZ[e] = cadd(gZ[e], cscale(gM, w0));
          cpx_t gS = cscale(gM, ws);
          for (int nu = 0; nu < 4; nu++) {
              if (nu == mu) continue;
              int spn = lat->up[s*4+nu], smn = lat->dn[s*4+nu], spmn = lat->dn[spm*4+nu];
              int eA=s*4+nu, eB=spn*4+mu, eC=spm*4+nu;
              cpx_t A=Zin[eA], B=Zin[eB], C=cconj(Zin[eC]);
              gZ[eA] = cadd(gZ[eA], cmul(gS, cconj(cmul(B, C))));
              gZ[eB] = cadd(gZ[eB], cmul(cmul(cconj(A), gS), cconj(C)));
              gZ[eC] = cadd(gZ[eC], cmul(cconj(gS), cmul(A, B)));
              int eA2=smn*4+nu, eB2=smn*4+mu, eC2=spmn*4+nu;
              cpx_t A2=cconj(Zin[eA2]), B2=Zin[eB2], C2=Zin[eC2];
              gZ[eA2] = cadd(gZ[eA2], cmul(cmul(B2, C2), cconj(gS)));
              gZ[eB2] = cadd(gZ[eB2], cmul(cmul(cconj(A2), gS), cconj(C2)));
              gZ[eC2] = cadd(gZ[eC2], cmul(cconj(cmul(A2, B2)), gS));
          }
      }
}

/* Computes exact U(1) conditional drift grad[e] = d/d(th[e]) (sum_p cos(F_p) + lam sum_c Re(Vc^* B_c))
   and coarse score h_out[ec] = Im(Vc[ec]^* * B_c(Z))! */
static void u1_cond_grad_and_h(const double *th, const cpx_t *Vc, int n_ape, double alpha,
                               double lam_pin, double *grad, double *h_out, const lat4_t *lat,
                               cpx_t *bZ, double *bir, cpx_t *bg0, cpx_t *bg1) {
    int E = lat->E, Np = lat->V * 6;
    memset(grad, 0, sizeof(double)*E);
    const int *pe = lat->plq_e;
    for (int p = 0; p < Np; p++) {
        int e0=pe[p*4], e1=pe[p*4+1], e2=pe[p*4+2], e3=pe[p*4+3];
        double s = sin(th[e0] + th[e1] - th[e2] - th[e3]);
        grad[e0] -= s; grad[e1] -= s; grad[e2] += s; grad[e3] += s;
    }
    if (n_ape == 0) {
        for (int ec = 0; ec < lat->Ec; ec++) {
            int e1 = lat->blk_e1[ec], e2 = lat->blk_e2[ec];
            cpx_t B = cunit(th[e1] + th[e2]);
            cpx_t pr = cmul(cconj(Vc[ec]), B);
            if (h_out) h_out[ec] = pr.im;
            grad[e1] -= lam_pin * pr.im;
            grad[e2] -= lam_pin * pr.im;
        }
        return;
    }
    for (int e = 0; e < E; e++) bZ[e] = cunit(th[e]);
    for (int k = 0; k < n_ape; k++) u1_ape_fwd(bZ + k*E, bZ + (k+1)*E, bir + k*E, lat, alpha);
    const cpx_t *Zf = bZ + n_ape*E;
    cpx_t *gc = bg0, *gn = bg1;
    memset(gc, 0, sizeof(cpx_t)*E);
    for (int ec = 0; ec < lat->Ec; ec++) {
        int e1 = lat->blk_e1[ec], e2 = lat->blk_e2[ec];
        cpx_t Z1 = Zf[e1], Z2 = Zf[e2], V = Vc[ec];
        if (h_out) {
            cpx_t pr = cmul(cconj(V), cmul(Z1, Z2));
            h_out[ec] = pr.im;
        }
        cpx_t lV = cscale(V, lam_pin);
        gc[e1] = cadd(gc[e1], cmul(lV, cconj(Z2)));
        gc[e2] = cadd(gc[e2], cmul(cconj(Z1), lV));
    }
    for (int k = n_ape - 1; k >= 0; k--) {
        u1_ape_bwd(bZ + k*E, bZ + (k+1)*E, bir + k*E, gc, gn, lat, alpha);
        cpx_t *t = gc; gc = gn; gn = t;
    }
    for (int e = 0; e < E; e++) {
        /* d/d(th) Re(Z^* gc) = Im(Z^* gc) */
        cpx_t pr = cmul(cconj(bZ[e]), gc[e]);
        grad[e] += pr.im;
    }
}

void u1_block_field_c(const double *th_in, int L, int n_ape, double alpha, double *Vc_ang_out) {
    lat4_t *lat = lat4_create(L);
    int E = lat->E;
    cpx_t *bZ = (cpx_t *)malloc(sizeof(cpx_t)*(n_ape+1)*E);
    double *bir = (double *)malloc(sizeof(double)*((n_ape>0?n_ape:1)*E));
    for (int e = 0; e < E; e++) bZ[e] = cunit(th_in[e]);
    for (int k = 0; k < n_ape; k++) u1_ape_fwd(bZ + k*E, bZ + (k+1)*E, bir + k*E, lat, alpha);
    const cpx_t *Zf = bZ + n_ape*E;
    for (int ec = 0; ec < lat->Ec; ec++) {
        cpx_t B = cmul(Zf[lat->blk_e1[ec]], Zf[lat->blk_e2[ec]]);
        Vc_ang_out[ec] = atan2(B.im, B.re);
    }
    free(bZ); free(bir); lat4_free(lat);
}

typedef struct {
    int L, n_ape, n_modes, n_chains, n_burn, n_samp, samp_stride;
    double beta, alpha, lam_pin, dt;
    const double *th_init;
    const cpx_t *Vc;
    const double *Xi; /* n_modes x Ec */
    uint64_t seed_base;
    int tid, n_threads;
    double *Y_all;
} u1_qgk_job_t;

static void *u1_qgk_mode_worker(void *arg) {
    u1_qgk_job_t *job = (u1_qgk_job_t *)arg;
    lat4_t *lat = lat4_create(job->L);
    int E = lat->E, D = lat->Ec, M = job->n_modes;
    int n_samp = job->n_samp, stride = job->samp_stride;
    double beta = job->beta, dt = job->dt, sig = sqrt(2.0 * dt / beta);

    double *th = (double *)malloc(sizeof(double)*E);
    double *g  = (double *)malloc(sizeof(double)*E);
    cpx_t *bZ  = (cpx_t *)malloc(sizeof(cpx_t)*(job->n_ape+1)*E);
    double *bir = (double *)malloc(sizeof(double)*((job->n_ape>0?job->n_ape:1)*E));
    cpx_t *bg0 = (cpx_t *)malloc(sizeof(cpx_t)*E);
    cpx_t *bg1 = (cpx_t *)malloc(sizeof(cpx_t)*E);
    double *h_cur = (double *)malloc(sizeof(double)*D);

    for (int ch = job->tid; ch < job->n_chains; ch += job->n_threads) {
        rng_t rng; rng_seed(&rng, job->seed_base + (uint64_t)ch * 1000003ULL + 193ULL);
        memcpy(th, job->th_init, sizeof(double)*E);
        for (int st = 0; st < job->n_burn; st++) {
            u1_cond_grad_and_h(th, job->Vc, job->n_ape, job->alpha, job->lam_pin, g, NULL, lat, bZ, bir, bg0, bg1);
            for (int e = 0; e < E; e++) th[e] += dt * g[e] + sig * rng_normal(&rng);
        }
        double *Y_ch = job->Y_all + (size_t)ch * n_samp * M;
        for (int t = 0; t < n_samp; t++) {
            for (int st = 0; st < stride; st++) {
                int rec = (st == 0);
                u1_cond_grad_and_h(th, job->Vc, job->n_ape, job->alpha, job->lam_pin, g, rec ? h_cur : NULL, lat, bZ, bir, bg0, bg1);
                if (rec) {
                    double *dst = Y_ch + (size_t)t * M;
                    for (int m = 0; m < M; m++) {
                        const double *xm = job->Xi + (size_t)m * D;
                        double s = 0.0;
                        for (int i = 0; i < D; i++) s += xm[i] * h_cur[i];
                        dst[m] = s;
                    }
                }
                for (int e = 0; e < E; e++) th[e] += dt * g[e] + sig * rng_normal(&rng);
            }
        }
    }
    free(th); free(g); free(bZ); free(bir); free(bg0); free(bg1); free(h_cur);
    lat4_free(lat);
    return NULL;
}

void u1_qgk_modes_eval_c(const double *th_in, const double *Vc_ang_in, int L, double beta, int n_ape, double alpha,
                         double lam_pin, const double *Xi, int n_modes, double dt, int n_burn,
                         int n_samp, int samp_stride, int max_lag, int n_chains,
                         double *out_4m, uint64_t seed, int n_threads) {
    lat4_t *lat = lat4_create(L);
    int Ec = lat->Ec;
    cpx_t *Vc = (cpx_t *)malloc(sizeof(cpx_t)*Ec);
    for (int ec = 0; ec < Ec; ec++) Vc[ec] = cunit(Vc_ang_in[ec]);

    double *Y_all = (double *)malloc(sizeof(double)*(size_t)n_chains * n_samp * n_modes);
    if (n_threads < 1) n_threads = 1;
    if (n_threads > n_chains) n_threads = n_chains;
    pthread_t *th = (pthread_t *)malloc(sizeof(pthread_t)*n_threads);
    u1_qgk_job_t *jobs = (u1_qgk_job_t *)malloc(sizeof(u1_qgk_job_t)*n_threads);
    for (int t = 0; t < n_threads; t++) {
        jobs[t] = (u1_qgk_job_t){
            L, n_ape, n_modes, n_chains, n_burn, n_samp, samp_stride,
            beta, alpha, lam_pin, dt, th_in, Vc, Xi, seed, t, n_threads, Y_all
        };
        pthread_create(&th[t], NULL, u1_qgk_mode_worker, &jobs[t]);
    }
    for (int t = 0; t < n_threads; t++) pthread_join(th[t], NULL);

    double *gmean = (double *)calloc(n_modes, sizeof(double));
    size_t tot_pts = (size_t)n_chains * n_samp;
    for (int ch = 0; ch < n_chains; ch++) {
        const double *Yc = Y_all + (size_t)ch * n_samp * n_modes;
        for (int t = 0; t < n_samp; t++)
          for (int m = 0; m < n_modes; m++) gmean[m] += Yc[(size_t)t * n_modes + m];
    }
    for (int m = 0; m < n_modes; m++) gmean[m] /= (double)tot_pts;

    double dt_samp = dt * (double)samp_stride;
    int n_eff = n_samp - max_lag;
    for (int m = 0; m < n_modes; m++) {
        double sum_gk = 0.0, sq_gk = 0.0, sum_c0 = 0.0, sum_tail = 0.0;
        for (int ch = 0; ch < n_chains; ch++) {
            const double *Yc = Y_all + (size_t)ch * n_samp * n_modes;
            double c0_acc = 0.0, gk_acc = 0.0, tail_acc = 0.0;
            for (int t = 0; t < n_eff; t++) {
                double y0 = Yc[(size_t)t * n_modes + m] - gmean[m];
                c0_acc += y0 * y0;
                double s = 0.5 * y0;
                for (int k = 1; k <= max_lag; k++) s += (Yc[(size_t)(t + k) * n_modes + m] - gmean[m]);
                gk_acc += y0 * s;
                tail_acc += y0 * (Yc[(size_t)(t + max_lag) * n_modes + m] - gmean[m]);
            }
            double gk_ch = (lam_pin * lam_pin * beta * dt_samp) * (gk_acc / (double)n_eff);
            double c0_ch = (lam_pin * beta) * (c0_acc / (double)n_eff);
            double tail_ch = (lam_pin * beta) * (tail_acc / (double)n_eff);
            sum_gk += gk_ch; sq_gk += gk_ch * gk_ch; sum_c0 += c0_ch; sum_tail += tail_ch;
        }
        double mean_gk = sum_gk / (double)n_chains;
        double var_gk  = fmax(0.0, sq_gk / (double)n_chains - mean_gk * mean_gk);
        double se_gk   = sqrt(var_gk / (double)n_chains);
        double mean_c0 = sum_c0 / (double)n_chains;
        double mean_tl = sum_tail / (double)n_chains;
        out_4m[m*4 + 0] = mean_gk;
        out_4m[m*4 + 1] = se_gk;
        out_4m[m*4 + 2] = mean_c0;
        out_4m[m*4 + 3] = (fabs(mean_c0) > 1e-12) ? (mean_tl / mean_c0) : 0.0;
    }

    free(gmean); free(Y_all); free(th); free(jobs); free(Vc);
    lat4_free(lat);
}
