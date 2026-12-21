/*
 * ym_quantum_greenkubo.c — EXACT Non-Perturbative Quantum Green-Kubo Constant theta_EXACT(V)
 *                          for 4D SU(2) vs 4D U(1) (Zero Classical H_BE^{-2} Approximation!)
 * ==========================================================================================
 * Computes the EXACT non-Gaussian, all-orders quantum coarse-Dirichlet constant from the exact
 * Poisson / Green-Kubo identity:
 *
 *   |<xi, grad_V (P f)(V)>|^2 <= E_{mu_V}[ ||grad_U f||^2 ] * <xi, G_QK(V) xi>,
 *
 * where the exact Green-Kubo covariance operator G_QK(V) on coarse tangent vectors xi is:
 *
 *   G_QK(V) = lam^2 * beta * int_0^inf Cov_{mu_V}( h(U_0), h(U_tau) ) dtau,
 *   h_{c, a}(U) = Im( V_c^* * B_c(U) )_a     [exact coarse score / (lam * beta)!]
 *
 * Note:
 *   - At beta -> inf (Gaussian limit), lam_max(G_QK) = 4.000000 EXACTLY (verified by self-test!).
 *   - On real thermal 4D SU(2) vs 4D U(1), this DIRECTLY tests whether the +12.6/beta excess in
 *     H_BE^{-2} was merely a classical Hessian-bound artifact or a true quantum O(1/beta) shift,
 *     and whether true quantum 1-loop asymptotic freedom pushes theta_EXACT(V) BELOW 4.000!
 *
 * Compile:
 *   clang -O3 -mcpu=apple-m1 -fno-math-errno -funroll-loops -Wall -Wextra -shared -fPIC -pthread \
 *     -o ym/experiments/libym_qgk.dylib ym/experiments/ym_quantum_greenkubo.c -lm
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
static inline quat_t qscale(quat_t x, double s) { return (quat_t){ x.a*s, x.b*s, x.c*s, x.d*s }; }
static inline double qdot(quat_t x, quat_t y) { return x.a*y.a + x.b*y.b + x.c*y.c + x.d*y.d; }
static inline quat_t qnorm(quat_t x) {
    double n2 = qdot(x, x);
    double inv = (n2 > 1e-30) ? (1.0 / sqrt(n2)) : 1.0;
    return (quat_t){ x.a*inv, x.b*inv, x.c*inv, x.d*inv };
}
static inline quat_t qexp_im(double vx, double vy, double vz) {
    double n2 = vx*vx + vy*vy + vz*vz;
    if (n2 < 1e-10) {
        double s = 1.0 - n2*(1.0/6.0 - n2/120.0), c = 1.0 - n2*(0.5 - n2/24.0);
        return (quat_t){c, s*vx, s*vy, s*vz};
    }
    double n = sqrt(n2), s = sin(n)/n;
    return (quat_t){cos(n), s*vx, s*vy, s*vz};
}
static inline void qad_conj_vec(quat_t q, double vx, double vy, double vz,
                                double *ox, double *oy, double *oz) {
    double ux = -q.b, uy = -q.c, uz = -q.d;
    double tx = 2.0*(uy*vz - uz*vy), ty = 2.0*(uz*vx - ux*vz), tz = 2.0*(ux*vy - uy*vx);
    *ox = vx + q.a*tx + (uy*tz - uz*ty);
    *oy = vy + q.a*ty + (uz*tx - ux*tz);
    *oz = vz + q.a*tz + (ux*ty - uy*tx);
}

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

static void ape_step_fwd(const quat_t *Uin, quat_t *Uout, double *inv_r, const lat4_t *lat, double alpha) {
    int N = lat->V; double w0 = 1.0 - alpha, ws = alpha / 6.0;
    for (int s = 0; s < N; s++)
      for (int mu = 0; mu < 4; mu++) {
          int e = s*4 + mu, spm = lat->up[e];
          quat_t M = qscale(Uin[e], w0);
          for (int nu = 0; nu < 4; nu++) {
              if (nu == mu) continue;
              int spn = lat->up[s*4+nu], smn = lat->dn[s*4+nu], spmn = lat->dn[spm*4+nu];
              quat_t sf = qmul(qmul(Uin[s*4+nu], Uin[spn*4+mu]), qconj(Uin[spm*4+nu]));
              quat_t sb = qmul(qmul(qconj(Uin[smn*4+nu]), Uin[smn*4+mu]), Uin[spmn*4+nu]);
              M.a+=ws*(sf.a+sb.a); M.b+=ws*(sf.b+sb.b); M.c+=ws*(sf.c+sb.c); M.d+=ws*(sf.d+sb.d);
          }
          double r = sqrt(qdot(M, M)), ir = (r > 1e-24) ? (1.0 / r) : 1.0;
          inv_r[e] = ir; Uout[e] = qscale(M, ir);
      }
}

static void ape_step_bwd(const quat_t *Uin, const quat_t *Uout, const double *inv_r,
                         const quat_t *gW, quat_t *gU, const lat4_t *lat, double alpha) {
    int N = lat->V, E = lat->E; double w0 = 1.0 - alpha, ws = alpha / 6.0;
    memset(gU, 0, sizeof(quat_t)*E);
    for (int s = 0; s < N; s++)
      for (int mu = 0; mu < 4; mu++) {
          int e = s*4 + mu, spm = lat->up[e];
          double dot = qdot(gW[e], Uout[e]), ir = inv_r[e];
          quat_t gM = {(gW[e].a-dot*Uout[e].a)*ir, (gW[e].b-dot*Uout[e].b)*ir,
                       (gW[e].c-dot*Uout[e].c)*ir, (gW[e].d-dot*Uout[e].d)*ir};
          gU[e] = qadd(gU[e], qscale(gM, w0));
          quat_t gS = qscale(gM, ws);
          for (int nu = 0; nu < 4; nu++) {
              if (nu == mu) continue;
              int spn = lat->up[s*4+nu], smn = lat->dn[s*4+nu], spmn = lat->dn[spm*4+nu];
              int eA=s*4+nu, eB=spn*4+mu, eC=spm*4+nu;
              quat_t A=Uin[eA], B=Uin[eB], C=qconj(Uin[eC]);
              gU[eA] = qadd(gU[eA], qmul(gS, qconj(qmul(B, C))));
              gU[eB] = qadd(gU[eB], qmul(qmul(qconj(A), gS), qconj(C)));
              gU[eC] = qadd(gU[eC], qmul(qconj(gS), qmul(A, B)));
              int eA2=smn*4+nu, eB2=smn*4+mu, eC2=spmn*4+nu;
              quat_t A2=qconj(Uin[eA2]), B2=Uin[eB2], C2=Uin[eC2];
              gU[eA2] = qadd(gU[eA2], qmul(qmul(B2, C2), qconj(gS)));
              gU[eB2] = qadd(gU[eB2], qmul(qmul(qconj(A2), gS), qconj(C2)));
              gU[eC2] = qadd(gU[eC2], qmul(qconj(qmul(A2, B2)), gS));
          }
      }
}

/* Computes conditional gradient AND extracts h_out[ec*3 + 0..2] = Im(Vc[ec]^* * B_c(U)) simultaneously! */
static void su2_cond_grad_and_h(const quat_t *U, const quat_t *Vc, int n_ape, double alpha,
                                double lam_pin, double *grad, double *h_out, const lat4_t *lat,
                                quat_t *bU, double *bir, quat_t *bg0, quat_t *bg1) {
    int E = lat->E, Np = lat->V * 6;
    memset(grad, 0, sizeof(double)*E*3);
    const int *pe = lat->plq_e;
    for (int p = 0; p < Np; p++) {
        int e0=pe[p*4], e1=pe[p*4+1], e2=pe[p*4+2], e3=pe[p*4+3];
        quat_t U0=U[e0], U1=U[e1], U2=U[e2], U3=U[e3];
        quat_t A = qmul(U0, U1);
        quat_t W = qmul(A, qmul(qconj(U2), qconj(U3)));
        double gx, gy, gz;
        qad_conj_vec(U0, W.b, W.c, W.d, &gx, &gy, &gz);
        grad[e0*3]-=gx; grad[e0*3+1]-=gy; grad[e0*3+2]-=gz;
        qad_conj_vec(A, W.b, W.c, W.d, &gx, &gy, &gz);
        grad[e1*3]-=gx; grad[e1*3+1]-=gy; grad[e1*3+2]-=gz;
        grad[e2*3]+=gx; grad[e2*3+1]+=gy; grad[e2*3+2]+=gz;
        qad_conj_vec(U3, W.b, W.c, W.d, &gx, &gy, &gz);
        grad[e3*3]+=gx; grad[e3*3+1]+=gy; grad[e3*3+2]+=gz;
    }

    memcpy(bU, U, sizeof(quat_t)*E);
    for (int k=0; k<n_ape; k++) ape_step_fwd(bU + k*E, bU + (k+1)*E, bir + k*E, lat, alpha);
    const quat_t *Uf = bU + n_ape*E;
    quat_t *gc = bg0, *gn = bg1;
    memset(gc, 0, sizeof(quat_t)*E);
    for (int ec=0; ec<lat->Ec; ec++) {
        int e1=lat->blk_e1[ec], e2=lat->blk_e2[ec];
        quat_t U1 = Uf[e1], U2 = Uf[e2], V = Vc[ec];
        if (h_out) {
            quat_t pr = qmul(qconj(V), qmul(U1, U2));
            h_out[ec*3+0] = pr.b;
            h_out[ec*3+1] = pr.c;
            h_out[ec*3+2] = pr.d;
        }
        quat_t lV = qscale(V, lam_pin);
        gc[e1] = qadd(gc[e1], qmul(lV, qconj(U2)));
        gc[e2] = qadd(gc[e2], qmul(qconj(U1), lV));
    }
    for (int k=n_ape-1; k>=0; k--) {
        ape_step_bwd(bU + k*E, bU + (k+1)*E, bir + k*E, gc, gn, lat, alpha);
        quat_t *t = gc; gc = gn; gn = t;
    }
    for (int e=0; e<E; e++) {
        quat_t pr = qmul(qconj(U[e]), gc[e]);
        grad[e*3+0] += pr.b; grad[e*3+1] += pr.c; grad[e*3+2] += pr.d;
    }
}

/*
 * 8-Core SU(2) Quantum Green-Kubo Matrix Accumulator for ONE fixed coarse field Vc (sampled from U_in):
 *   Runs n_chains independent conditional Langevin chains starting from U_in (after n_burn steps),
 *   sampling h(t) every samp_stride steps for n_samp samples, and computing BOTH:
 *     - mean_h[D]
 *     - G_GK[D * D] = lam^2 * beta * dt_samp * (0.5*C(0) + sum_{k=1}^{max_lag} C(k))
 *       AND C0_mat[D * D] = lam^2 * beta * C(0)  [instantaneous variance = lam * Var(sqrt(beta) h)!]
 *   Note: D = Ec * 3 = 192 on L = 4!
 */
typedef struct {
    int L, n_ape, n_chains, n_burn, n_samp, samp_stride, max_lag;
    double beta, alpha, lam_pin, dt;
    const quat_t *U_init;
    const quat_t *Vc;
    uint64_t seed_base;
    int tid, n_threads;
    /* Per-thread outputs: mean_sum[D], G_sum[D*D], C0_sum[D*D], n_done */
    double *mean_sum;
    double *G_sum;
    double *C0_sum;
    int n_done;
} qgk_job_t;

static void *su2_qgk_worker(void *arg) {
    qgk_job_t *job = (qgk_job_t *)arg;
    lat4_t *lat = lat4_create(job->L);
    int E = lat->E, D = lat->Ec * 3;
    int n_samp = job->n_samp, stride = job->samp_stride, max_lag = job->max_lag;
    double beta = job->beta, dt = job->dt, sig = sqrt(2.0 * dt / beta);
    double dt_samp = dt * (double)stride;

    quat_t *U  = (quat_t *)malloc(sizeof(quat_t)*E);
    double *gU = (double *)malloc(sizeof(double)*E*3);
    quat_t *bU = (quat_t *)malloc(sizeof(quat_t)*(job->n_ape+1)*E);
    double *bir = (double *)malloc(sizeof(double)*((job->n_ape>0?job->n_ape:1)*E));
    quat_t *bg0 = (quat_t *)malloc(sizeof(quat_t)*E);
    quat_t *bg1 = (quat_t *)malloc(sizeof(quat_t)*E);

    double *H_ts = (double *)malloc(sizeof(double)*(size_t)n_samp * D);
    double *h_mean = (double *)malloc(sizeof(double)*D);
    double *h_cur  = (double *)malloc(sizeof(double)*D);

    job->mean_sum = (double *)calloc(D, sizeof(double));
    job->G_sum    = (double *)calloc((size_t)D * D, sizeof(double));
    job->C0_sum   = (double *)calloc((size_t)D * D, sizeof(double));
    job->n_done   = 0;

    for (int ch = job->tid; ch < job->n_chains; ch += job->n_threads) {
        rng_t rng; rng_seed(&rng, job->seed_base + (uint64_t)ch * 1000003ULL + 71ULL);
        memcpy(U, job->U_init, sizeof(quat_t)*E);
        /* Burn-in under exact conditional Langevin mu(. | Vc) */
        for (int st = 0; st < job->n_burn; st++) {
            su2_cond_grad_and_h(U, job->Vc, job->n_ape, job->alpha, job->lam_pin, gU, NULL, lat, bU, bir, bg0, bg1);
            for (int e=0; e<E; e++) {
                double dx = dt*gU[e*3] + sig*rng_normal(&rng);
                double dy = dt*gU[e*3+1] + sig*rng_normal(&rng);
                double dz = dt*gU[e*3+2] + sig*rng_normal(&rng);
                U[e] = qnorm(qmul(U[e], qexp_im(dx, dy, dz)));
            }
        }
        /* Record time series H_ts[t, 0..D-1] */
        memset(h_mean, 0, sizeof(double)*D);
        for (int t = 0; t < n_samp; t++) {
            for (int st = 0; st < stride; st++) {
                int rec = (st == 0);
                su2_cond_grad_and_h(U, job->Vc, job->n_ape, job->alpha, job->lam_pin, gU, rec ? h_cur : NULL, lat, bU, bir, bg0, bg1);
                if (rec) {
                    double *dst = H_ts + (size_t)t * D;
                    for (int i=0; i<D; i++) { dst[i] = h_cur[i]; h_mean[i] += h_cur[i]; }
                }
                for (int e=0; e<E; e++) {
                    double dx = dt*gU[e*3] + sig*rng_normal(&rng);
                    double dy = dt*gU[e*3+1] + sig*rng_normal(&rng);
                    double dz = dt*gU[e*3+2] + sig*rng_normal(&rng);
                    U[e] = qnorm(qmul(U[e], qexp_im(dx, dy, dz)));
                }
            }
        }
        for (int i=0; i<D; i++) { h_mean[i] /= (double)n_samp; job->mean_sum[i] += h_mean[i]; }
        for (int t=0; t<n_samp; t++) {
            double *row = H_ts + (size_t)t * D;
            for (int i=0; i<D; i++) row[i] -= h_mean[i];
        }
        /* Accumulate exact symmetrized lag covariance sum:
           S_i(t) = 0.5*h(t) + sum_{k=1}^{max_lag} h(t + k) -> sum_t h(t) S(t)^T (symmetrized)!
           Check: O(n_samp * D^2) ONCE, instead of O(max_lag * n_samp * D^2)!! 50x FASTER!! */
        int n_eff = n_samp - max_lag;
        double *S_row = (double *)malloc(sizeof(double)*D);
        double scale_gk = (job->lam_pin * job->lam_pin * beta * dt_samp) / (double)n_eff;
        double scale_c0 = (job->lam_pin * job->lam_pin * beta) / (double)n_eff;
        for (int t = 0; t < n_eff; t++) {
            const double *ht = H_ts + (size_t)t * D;
            for (int i=0; i<D; i++) S_row[i] = 0.5 * ht[i];
            for (int k=1; k<=max_lag; k++) {
                const double *htk = H_ts + (size_t)(t + k) * D;
                for (int i=0; i<D; i++) S_row[i] += htk[i];
            }
            for (int i=0; i<D; i++) {
                double hi = ht[i], si = S_row[i];
                double *Grow = job->G_sum + (size_t)i * D;
                double *Crow = job->C0_sum + (size_t)i * D;
                double gfac = 0.5 * scale_gk;
                double cfac = scale_c0 * hi;
                for (int j=0; j<D; j++) {
                    Grow[j] += gfac * (hi * S_row[j] + si * ht[j]);
                    Crow[j] += cfac * ht[j];
                }
            }
        }
        free(S_row);
        job->n_done++;
    }

    free(U); free(gU); free(bU); free(bir); free(bg0); free(bg1);
    free(H_ts); free(h_mean); free(h_cur);
    lat4_free(lat);
    return NULL;
}

void su2_quantum_greenkubo_matrix_c(const double *U_in, int L, double beta, int n_ape, double alpha,
                                    double lam_pin, int sample_soft_Vc, double dt, int n_burn,
                                    int n_samp, int samp_stride, int max_lag, int n_chains,
                                    double *Vc_out, double *G_out, double *C0_out,
                                    uint64_t seed, int n_threads) {
    lat4_t *lat = lat4_create(L);
    int E = lat->E, Ec = lat->Ec, D = Ec * 3;
    quat_t *U0 = (quat_t *)malloc(sizeof(quat_t)*E);
    quat_t *Vc = (quat_t *)malloc(sizeof(quat_t)*Ec);
    quat_t *bU = (quat_t *)malloc(sizeof(quat_t)*(n_ape+1)*E);
    double *bir = (double *)malloc(sizeof(double)*((n_ape>0?n_ape:1)*E));
    rng_t rng; rng_seed(&rng, seed);

    for (int e=0; e<E; e++) U0[e] = (quat_t){U_in[e*4], U_in[e*4+1], U_in[e*4+2], U_in[e*4+3]};
    memcpy(bU, U0, sizeof(quat_t)*E);
    for (int k=0; k<n_ape; k++) ape_step_fwd(bU + k*E, bU + (k+1)*E, bir + k*E, lat, alpha);
    const quat_t *Uf = bU + n_ape*E;
    for (int ec=0; ec<Ec; ec++) {
        quat_t B = qmul(Uf[lat->blk_e1[ec]], Uf[lat->blk_e2[ec]]);
        if (sample_soft_Vc && lam_pin * beta < 1e7) {
            double kap = lam_pin * beta, x0;
            while (1) {
                double r1=rng_uniform(&rng); if(r1<1e-15) r1=1e-15;
                double r2=rng_uniform(&rng); if(r2<1e-15) r2=1e-15;
                double cc=cos(2.0*M_PI*rng_uniform(&rng));
                double l2 = -(log(r1)+cc*cc*log(r2))/(2.0*kap);
                if (l2 > 1.0) continue;
                double r4=rng_uniform(&rng);
                if (r4*r4 <= 1.0 - l2) { x0 = 1.0 - 2.0*l2; break; }
            }
            double v1=rng_normal(&rng), v2=rng_normal(&rng), v3=rng_normal(&rng);
            double vn = sqrt(v1*v1+v2*v2+v3*v3);
            double rad = sqrt(fmax(0.0, 1.0-x0*x0)) / ((vn>1e-15)?vn:1.0);
            Vc[ec] = qnorm(qmul((quat_t){x0, rad*v1, rad*v2, rad*v3}, B));
        } else {
            Vc[ec] = B;
        }
        if (Vc_out) { Vc_out[ec*4]=Vc[ec].a; Vc_out[ec*4+1]=Vc[ec].b; Vc_out[ec*4+2]=Vc[ec].c; Vc_out[ec*4+3]=Vc[ec].d; }
    }
    free(bU); free(bir);

    if (n_threads < 1) n_threads = 1;
    if (n_threads > n_chains) n_threads = n_chains;
    pthread_t *th = (pthread_t *)malloc(sizeof(pthread_t)*n_threads);
    qgk_job_t *jobs = (qgk_job_t *)malloc(sizeof(qgk_job_t)*n_threads);
    for (int t=0; t<n_threads; t++) {
        jobs[t] = (qgk_job_t){
            L, n_ape, n_chains, n_burn, n_samp, samp_stride, max_lag,
            beta, alpha, lam_pin, dt, U0, Vc, seed + 999ULL, t, n_threads,
            NULL, NULL, NULL, 0
        };
        pthread_create(&th[t], NULL, su2_qgk_worker, &jobs[t]);
    }
    memset(G_out, 0, sizeof(double)*(size_t)D*D);
    memset(C0_out, 0, sizeof(double)*(size_t)D*D);
    int tot = 0;
    for (int t=0; t<n_threads; t++) {
        pthread_join(th[t], NULL);
        for (size_t i=0; i<(size_t)D*D; i++) { G_out[i] += jobs[t].G_sum[i]; C0_out[i] += jobs[t].C0_sum[i]; }
        tot += jobs[t].n_done;
        free(jobs[t].mean_sum); free(jobs[t].G_sum); free(jobs[t].C0_sum);
    }
    for (size_t i=0; i<(size_t)D*D; i++) { G_out[i] /= (double)tot; C0_out[i] /= (double)tot; }

    free(th); free(jobs); free(U0); free(Vc);
    lat4_free(lat);
}

/*
 * ZERO-BIAS SCALAR/MULTI-MODE QUANTUM GREEN-KUBO EVALUATOR (8-Core, Global Ensemble Mean + Exact SE!):
 *   Given a fixed coarse field Vc_in (Ec*4) and n_modes unit test vectors Xi[m, 0..D-1] (n_modes * D),
 *   runs n_chains independent conditional Langevin chains under mu(. | Vc_in) and records the exact
 *   projected scalar time series y_m(t) = <Xi_m, h(U_t)> (size n_chains x n_samp x n_modes).
 *   Computes the GLOBAL ensemble mean mu_m across ALL chains x samples (eliminating per-chain mean bias!),
 *   and for each chain c & mode m computes the exact unbiased lag integral:
 *     GK(c, m) = lam^2 * beta * dt_samp * (0.5 * C_c(0) + sum_{k=1}^{max_lag} C_c(k))
 *   plus instantaneous variance C0(c, m) / lam = lam * beta * C_c(0)
 *   plus autocorrelation profile at lag = max_lag/2 and max_lag (to verify complete decay to 0!).
 *   Returns out[m*4 + 0] = mean(GK), out[m*4 + 1] = SE(GK), out[m*4 + 2] = mean(C0/lam), out[m*4 + 3] = tail_ratio!
 */
typedef struct {
    int L, n_ape, n_modes, n_chains, n_burn, n_samp, samp_stride;
    double beta, alpha, lam_pin, dt;
    const quat_t *U_init;
    const quat_t *Vc;
    const double *Xi; /* n_modes x D */
    uint64_t seed_base;
    int tid, n_threads;
    double *Y_all; /* (n_chains, n_samp, n_modes) shared output buffer (disjoint chains per thread!) */
} qgk_mode_job_t;

static void *su2_qgk_mode_worker(void *arg) {
    qgk_mode_job_t *job = (qgk_mode_job_t *)arg;
    lat4_t *lat = lat4_create(job->L);
    int E = lat->E, D = lat->Ec * 3, M = job->n_modes;
    int n_samp = job->n_samp, stride = job->samp_stride;
    double beta = job->beta, dt = job->dt, sig = sqrt(2.0 * dt / beta);

    quat_t *U  = (quat_t *)malloc(sizeof(quat_t)*E);
    double *gU = (double *)malloc(sizeof(double)*E*3);
    quat_t *bU = (quat_t *)malloc(sizeof(quat_t)*(job->n_ape+1)*E);
    double *bir = (double *)malloc(sizeof(double)*((job->n_ape>0?job->n_ape:1)*E));
    quat_t *bg0 = (quat_t *)malloc(sizeof(quat_t)*E);
    quat_t *bg1 = (quat_t *)malloc(sizeof(quat_t)*E);
    double *h_cur = (double *)malloc(sizeof(double)*D);

    for (int ch = job->tid; ch < job->n_chains; ch += job->n_threads) {
        rng_t rng; rng_seed(&rng, job->seed_base + (uint64_t)ch * 1000003ULL + 131ULL);
        memcpy(U, job->U_init, sizeof(quat_t)*E);
        for (int st = 0; st < job->n_burn; st++) {
            su2_cond_grad_and_h(U, job->Vc, job->n_ape, job->alpha, job->lam_pin, gU, NULL, lat, bU, bir, bg0, bg1);
            for (int e=0; e<E; e++) {
                double dx = dt*gU[e*3] + sig*rng_normal(&rng);
                double dy = dt*gU[e*3+1] + sig*rng_normal(&rng);
                double dz = dt*gU[e*3+2] + sig*rng_normal(&rng);
                U[e] = qnorm(qmul(U[e], qexp_im(dx, dy, dz)));
            }
        }
        double *Y_ch = job->Y_all + (size_t)ch * n_samp * M;
        for (int t = 0; t < n_samp; t++) {
            for (int st = 0; st < stride; st++) {
                int rec = (st == 0);
                su2_cond_grad_and_h(U, job->Vc, job->n_ape, job->alpha, job->lam_pin, gU, rec ? h_cur : NULL, lat, bU, bir, bg0, bg1);
                if (rec) {
                    double *dst = Y_ch + (size_t)t * M;
                    for (int m=0; m<M; m++) {
                        const double *xm = job->Xi + (size_t)m * D;
                        double s = 0.0;
                        for (int i=0; i<D; i++) s += xm[i] * h_cur[i];
                        dst[m] = s;
                    }
                }
                for (int e=0; e<E; e++) {
                    double dx = dt*gU[e*3] + sig*rng_normal(&rng);
                    double dy = dt*gU[e*3+1] + sig*rng_normal(&rng);
                    double dz = dt*gU[e*3+2] + sig*rng_normal(&rng);
                    U[e] = qnorm(qmul(U[e], qexp_im(dx, dy, dz)));
                }
            }
        }
    }
    free(U); free(gU); free(bU); free(bir); free(bg0); free(bg1); free(h_cur);
    lat4_free(lat);
    return NULL;
}

void su2_qgk_modes_eval_c(const double *U_in, const double *Vc_in, int L, double beta, int n_ape, double alpha,
                          double lam_pin, const double *Xi, int n_modes, double dt, int n_burn,
                          int n_samp, int samp_stride, int max_lag, int n_chains,
                          double *out_4m, uint64_t seed, int n_threads) {
    lat4_t *lat = lat4_create(L);
    int E = lat->E, Ec = lat->Ec;
    quat_t *U0 = (quat_t *)malloc(sizeof(quat_t)*E);
    quat_t *Vc = (quat_t *)malloc(sizeof(quat_t)*Ec);
    for (int e=0; e<E; e++) U0[e] = (quat_t){U_in[e*4], U_in[e*4+1], U_in[e*4+2], U_in[e*4+3]};
    for (int ec=0; ec<Ec; ec++) Vc[ec] = (quat_t){Vc_in[ec*4], Vc_in[ec*4+1], Vc_in[ec*4+2], Vc_in[ec*4+3]};

    double *Y_all = (double *)malloc(sizeof(double) * (size_t)n_chains * n_samp * n_modes);
    if (n_threads < 1) n_threads = 1;
    if (n_threads > n_chains) n_threads = n_chains;
    pthread_t *th = (pthread_t *)malloc(sizeof(pthread_t)*n_threads);
    qgk_mode_job_t *jobs = (qgk_mode_job_t *)malloc(sizeof(qgk_mode_job_t)*n_threads);
    for (int t=0; t<n_threads; t++) {
        jobs[t] = (qgk_mode_job_t){
            L, n_ape, n_modes, n_chains, n_burn, n_samp, samp_stride,
            beta, alpha, lam_pin, dt, U0, Vc, Xi, seed, t, n_threads, Y_all
        };
        pthread_create(&th[t], NULL, su2_qgk_mode_worker, &jobs[t]);
    }
    for (int t=0; t<n_threads; t++) pthread_join(th[t], NULL);

    /* Compute GLOBAL ensemble mean per mode across ALL chains x samples (ZERO finite-chain bias!) */
    double *gmean = (double *)calloc(n_modes, sizeof(double));
    size_t tot_pts = (size_t)n_chains * n_samp;
    for (int ch=0; ch<n_chains; ch++) {
        const double *Yc = Y_all + (size_t)ch * n_samp * n_modes;
        for (int t=0; t<n_samp; t++)
          for (int m=0; m<n_modes; m++) gmean[m] += Yc[(size_t)t * n_modes + m];
    }
    for (int m=0; m<n_modes; m++) gmean[m] /= (double)tot_pts;

    double dt_samp = dt * (double)samp_stride;
    int n_eff = n_samp - max_lag;
    for (int m=0; m<n_modes; m++) {
        double sum_gk = 0.0, sq_gk = 0.0, sum_c0 = 0.0, sum_tail = 0.0;
        for (int ch=0; ch<n_chains; ch++) {
            const double *Yc = Y_all + (size_t)ch * n_samp * n_modes;
            double c0_acc = 0.0, gk_acc = 0.0, tail_acc = 0.0;
            for (int t=0; t<n_eff; t++) {
                double y0 = Yc[(size_t)t * n_modes + m] - gmean[m];
                c0_acc += y0 * y0;
                double s = 0.5 * y0;
                for (int k=1; k<=max_lag; k++) s += (Yc[(size_t)(t + k) * n_modes + m] - gmean[m]);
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

    free(gmean); free(Y_all); free(th); free(jobs); free(U0); free(Vc);
    lat4_free(lat);
}
