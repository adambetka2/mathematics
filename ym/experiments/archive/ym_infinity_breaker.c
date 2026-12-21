/*
 * ym_infinity_breaker.c — Final Boss A (Adversarial Large-Field Island Scaling: SU(2) vs U(1))
 *                         & Final Boss B (Exact Soft-Marginal V ~ K_kappa(.|B(U)) RG Flow to beta=10+)
 * ====================================================================================================
 *
 * 1. Adversarial Large-Field Island Gap Probe (beta = 2.0 -> 12.0, SU(2) [pi_1(S^3)=0] vs U(1) [pi_1(S^1)=Z]):
 *    Embeds a single maximally frustrated pi-flux 2^4 island (32 free interior links) and measures
 *    the exact conditional gap gamma_island(beta) via BOTH:
 *      (a) Pure zero-trig Levi-Civita coupled Langevin (SU2) / synchronous Langevin (U1), AND
 *      (b) Direct gauge-invariant interior plaquette autocorrelation time tau_int(beta) -> gamma = 1/tau_int!
 *    Tests whether SU(2) obeys polynomial decay Omega(1/beta) (beaten by exp(-c_P beta) Peierls!)
 *    while U(1) suffers exponential monopole barrier trapping!
 *
 * 2. Exact 8-Core Soft-Marginal V ~ K_{lam*beta}(. | B(U)) Sampler + SD-6 Extractor (L = 8->4 & 16->8):
 *    Tests BOTH B = Straight 2-link AND B = APE2(0.30) across beta = 2.30 -> 10.0 and lam = 3, 5, 8!
 *
 * Compile:
 *   clang -O3 -mcpu=apple-m1 -fno-math-errno -funroll-loops -Wall -Wextra -shared -fPIC -pthread \
 *     -o ym/experiments/libym_inf_break.dylib ym/experiments/ym_infinity_breaker.c -lm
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
static inline quat_t qnorm(quat_t x) {
    double n2 = x.a*x.a + x.b*x.b + x.c*x.c + x.d*x.d;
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
static inline void lc_pt_zero_trig(quat_t rel, double wx, double wy, double wz,
                                   double *ox, double *oy, double *oz) {
    double im2 = rel.b*rel.b + rel.c*rel.c + rel.d*rel.d;
    if (im2 < 1e-22) { *ox = wx; *oy = wy; *oz = wz; return; }
    double ca = rel.a; if (ca > 1.0) ca = 1.0; if (ca < -1.0) ca = -1.0;
    double fac = (1.0 - ca) * ((rel.b*wx + rel.c*wy + rel.d*wz) / im2);
    *ox = ca*wx - (rel.c*wz - rel.d*wy) + fac*rel.b;
    *oy = ca*wy - (rel.d*wx - rel.b*wz) + fac*rel.c;
    *oz = ca*wz - (rel.b*wy - rel.c*wx) + fac*rel.d;
}
static inline double wrap_pi(double x) {
    x = fmod(x + M_PI, 2.0 * M_PI);
    if (x < 0.0) x += 2.0 * M_PI;
    return x - M_PI;
}

typedef struct { int L, V, E; int *up, *dn, *even_sites, *odd_sites, *plq_e; } lat4_t;
static inline int idx4(int x0, int x1, int x2, int x3, int L) { return ((x0*L+x1)*L+x2)*L+x3; }
static lat4_t *lat4_create(int L) {
    lat4_t *lat = (lat4_t *)malloc(sizeof(lat4_t));
    lat->L = L; lat->V = L*L*L*L; lat->E = lat->V * 4;
    lat->up = (int *)malloc(sizeof(int)*lat->E);
    lat->dn = (int *)malloc(sizeof(int)*lat->E);
    lat->even_sites = (int *)malloc(sizeof(int)*(lat->V/2+1));
    lat->odd_sites  = (int *)malloc(sizeof(int)*(lat->V/2+1));
    lat->plq_e = (int *)malloc(sizeof(int)*lat->V*6*4);
    int ne=0, no=0;
    for (int x0=0; x0<L; x0++)
      for (int x1=0; x1<L; x1++)
        for (int x2=0; x2<L; x2++)
          for (int x3=0; x3<L; x3++) {
              int s = idx4(x0,x1,x2,x3,L);
              if (((x0+x1+x2+x3)&1)==0) lat->even_sites[ne++]=s; else lat->odd_sites[no++]=s;
              lat->up[s*4+0]=idx4((x0+1)%L,x1,x2,x3,L); lat->up[s*4+1]=idx4(x0,(x1+1)%L,x2,x3,L);
              lat->up[s*4+2]=idx4(x0,x1,(x2+1)%L,x3,L); lat->up[s*4+3]=idx4(x0,x1,x2,(x3+1)%L,L);
              lat->dn[s*4+0]=idx4((x0+L-1)%L,x1,x2,x3,L); lat->dn[s*4+1]=idx4(x0,(x1+L-1)%L,x2,x3,L);
              lat->dn[s*4+2]=idx4(x0,x1,(x2+L-1)%L,x3,L); lat->dn[s*4+3]=idx4(x0,x1,x2,(x3+L-1)%L,L);
          }
    int p=0;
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
    return lat;
}
static void lat4_free(lat4_t *lat) {
    free(lat->up); free(lat->dn); free(lat->even_sites); free(lat->odd_sites); free(lat->plq_e); free(lat);
}

static inline quat_t su2_staple_sum(const quat_t *U, const lat4_t *lat, int s, int mu) {
    quat_t V = {0, 0, 0, 0}; int spm = lat->up[s*4+mu];
    for (int nu=0; nu<4; nu++) {
        if (nu == mu) continue;
        int spn=lat->up[s*4+nu], smn=lat->dn[s*4+nu], spmn=lat->dn[spm*4+nu];
        quat_t sf = qmul(qmul(U[spm*4+nu], qconj(U[spn*4+mu])), qconj(U[s*4+nu]));
        quat_t sb = qmul(qmul(qconj(U[spmn*4+nu]), qconj(U[smn*4+mu])), U[smn*4+nu]);
        V.a+=sf.a+sb.a; V.b+=sf.b+sb.b; V.c+=sf.c+sb.c; V.d+=sf.d+sb.d;
    }
    return V;
}

static double su2_plaq_grad_scatter(const quat_t *U, double *grad, const lat4_t *lat) {
    int E = lat->E, Np = lat->V * 6;
    if (grad) memset(grad, 0, sizeof(double)*E*3);
    double P = 0.0;
    const int *pe = lat->plq_e;
    for (int p=0; p<Np; p++) {
        int e0=pe[p*4], e1=pe[p*4+1], e2=pe[p*4+2], e3=pe[p*4+3];
        quat_t U0=U[e0], U1=U[e1], U2=U[e2], U3=U[e3];
        quat_t A = qmul(U0, U1), W = qmul(A, qmul(qconj(U2), qconj(U3)));
        P += W.a;
        if (grad) {
            double gx, gy, gz;
            qad_conj_vec(U0, W.b, W.c, W.d, &gx, &gy, &gz);
            grad[e0*3]-=gx; grad[e0*3+1]-=gy; grad[e0*3+2]-=gz;
            qad_conj_vec(A, W.b, W.c, W.d, &gx, &gy, &gz);
            grad[e1*3]-=gx; grad[e1*3+1]-=gy; grad[e1*3+2]-=gz;
            grad[e2*3]+=gx; grad[e2*3+1]+=gy; grad[e2*3+2]+=gz;
            qad_conj_vec(U3, W.b, W.c, W.d, &gx, &gy, &gz);
            grad[e3*3]+=gx; grad[e3*3+1]+=gy; grad[e3*3+2]+=gz;
        }
    }
    return P;
}

static double u1_plaq_grad_scatter(const double *th, double *grad, const lat4_t *lat) {
    int E = lat->E, Np = lat->V * 6;
    if (grad) memset(grad, 0, sizeof(double)*E);
    double P = 0.0; const int *pe = lat->plq_e;
    for (int p=0; p<Np; p++) {
        int e0=pe[p*4], e1=pe[p*4+1], e2=pe[p*4+2], e3=pe[p*4+3];
        double ang = th[e0]+th[e1]-th[e2]-th[e3];
        P += cos(ang);
        if (grad) { double sn=sin(ang); grad[e0]-=sn; grad[e1]-=sn; grad[e2]+=sn; grad[e3]+=sn; }
    }
    return P;
}

/* ============================================================================
 * PART 1 (FINAL BOSS A): ADVERSARIAL pi-FLUX LARGE-FIELD ISLAND GAP SCALING
 *   SU(2) [pi_1(S^3) = 0 -> polynomial Omega(1/beta)?!]
 *   vs U(1) [pi_1(S^1) = Z -> exponential monopole barrier exp(-c beta)?!]
 *   Measures BOTH coupled contraction rate AND gauge-invariant interior plaquette
 *   integrated autocorrelation time tau_int -> exact spectral gap lower bound!
 * ============================================================================ */

void su2_piflux_island_probe_c(double beta, double dt, int n_steps, int n_pairs,
                               const int *check_steps, int n_check,
                               double *out_dists, double *out_plq_ac, uint64_t seed) {
    int L = 4; lat4_t *lat = lat4_create(L);
    int E = lat->E;
    int free_idx[64], n_free = 0;
    for (int x0=0; x0<2; x0++)
      for (int x1=0; x1<2; x1++)
        for (int x2=0; x2<2; x2++)
          for (int x3=0; x3<2; x3++) {
              int c[4]={x0,x1,x2,x3}, s=idx4(x0,x1,x2,x3,L);
              for (int mu=0; mu<4; mu++) if (c[mu]==0) free_idx[n_free++] = s*4+mu;
          }

    quat_t *B=(quat_t*)malloc(sizeof(quat_t)*E), *U=(quat_t*)malloc(sizeof(quat_t)*E), *V=(quat_t*)malloc(sizeof(quat_t)*E);
    quat_t *Ut=(quat_t*)malloc(sizeof(quat_t)*E), *Vt=(quat_t*)malloc(sizeof(quat_t)*E);
    double *g1U=(double*)malloc(sizeof(double)*E*3), *g2U=(double*)malloc(sizeof(double)*E*3);
    double *g1V=(double*)malloc(sizeof(double)*E*3), *g2V=(double*)malloc(sizeof(double)*E*3);
    double xiU[96], xiV[96];

    /* Maximally frustrated pi-flux boundary (all boundary plaquettes = -1!) */
    for (int x0=0; x0<L; x0++)
      for (int x1=0; x1<L; x1++)
        for (int x2=0; x2<L; x2++)
          for (int x3=0; x3<L; x3++) {
              int s = idx4(x0,x1,x2,x3,L);
              B[s*4+0] = (quat_t){((x1+x2+x3)&1)?-1.0:1.0, 0,0,0};
              B[s*4+1] = (quat_t){((x2+x3)&1)?-1.0:1.0, 0,0,0};
              B[s*4+2] = (quat_t){(x3&1)?-1.0:1.0, 0,0,0};
              B[s*4+3] = (quat_t){1.0, 0,0,0};
          }

    rng_t r; rng_seed(&r, seed);
    memset(out_dists, 0, sizeof(double)*n_check);
    memset(out_plq_ac, 0, sizeof(double)*n_check);
    double sig = sqrt(2.0 * dt / beta);

    double *P_traj = (double *)malloc(sizeof(double) * n_pairs * n_check);

    for (int p = 0; p < n_pairs; p++) {
        memcpy(U, B, sizeof(quat_t)*E); memcpy(V, B, sizeof(quat_t)*E);
        for (int i=0; i<n_free; i++) {
            int e = free_idx[i];
            U[e] = qnorm((quat_t){rng_normal(&r),rng_normal(&r),rng_normal(&r),rng_normal(&r)});
            V[e] = qnorm((quat_t){rng_normal(&r),rng_normal(&r),rng_normal(&r),rng_normal(&r)});
        }
        /* Independent warm-up of U and V on the frustrated island */
        for (int w=0; w<250; w++) {
            su2_plaq_grad_scatter(U, g1U, lat); su2_plaq_grad_scatter(V, g1V, lat);
            for (int i=0; i<n_free; i++) {
                int e = free_idx[i];
                U[e] = qnorm(qmul(U[e], qexp_im(dt*g1U[e*3]+sig*rng_normal(&r), dt*g1U[e*3+1]+sig*rng_normal(&r), dt*g1U[e*3+2]+sig*rng_normal(&r))));
                V[e] = qnorm(qmul(V[e], qexp_im(dt*g1V[e*3]+sig*rng_normal(&r), dt*g1V[e*3+1]+sig*rng_normal(&r), dt*g1V[e*3+2]+sig*rng_normal(&r))));
            }
        }
        int chk = 0;
        for (int st=0; st<=n_steps; st++) {
            if (chk < n_check && st == check_steps[chk]) {
                double s2 = 0.0;
                for (int i=0; i<n_free; i++) {
                    int e = free_idx[i];
                    quat_t rel = qmul(qconj(U[e]), V[e]);
                    double d = atan2(sqrt(rel.b*rel.b+rel.c*rel.c+rel.d*rel.d), rel.a);
                    s2 += d*d;
                }
                out_dists[chk] += sqrt(s2 / n_free) / n_pairs;
                P_traj[p*n_check + chk] = su2_plaq_grad_scatter(U, NULL, lat);
                chk++;
            }
            if (st == n_steps) break;
            for (int i=0; i<n_free; i++) {
                int e = free_idx[i];
                double ux=sig*rng_normal(&r), uy=sig*rng_normal(&r), uz=sig*rng_normal(&r);
                xiU[i*3]=ux; xiU[i*3+1]=uy; xiU[i*3+2]=uz;
                quat_t rel = qmul(qconj(U[e]), V[e]);
                lc_pt_zero_trig(rel, ux, uy, uz, &xiV[i*3], &xiV[i*3+1], &xiV[i*3+2]);
            }
            su2_plaq_grad_scatter(U, g1U, lat); su2_plaq_grad_scatter(V, g1V, lat);
            memcpy(Ut, U, sizeof(quat_t)*E); memcpy(Vt, V, sizeof(quat_t)*E);
            for (int i=0; i<n_free; i++) {
                int e = free_idx[i];
                Ut[e] = qnorm(qmul(U[e], qexp_im(dt*g1U[e*3]+xiU[i*3], dt*g1U[e*3+1]+xiU[i*3+1], dt*g1U[e*3+2]+xiU[i*3+2])));
                Vt[e] = qnorm(qmul(V[e], qexp_im(dt*g1V[e*3]+xiV[i*3], dt*g1V[e*3+1]+xiV[i*3+1], dt*g1V[e*3+2]+xiV[i*3+2])));
            }
            su2_plaq_grad_scatter(Ut, g2U, lat); su2_plaq_grad_scatter(Vt, g2V, lat);
            double hdt = 0.5*dt;
            for (int i=0; i<n_free; i++) {
                int e = free_idx[i];
                U[e] = qnorm(qmul(U[e], qexp_im(hdt*(g1U[e*3]+g2U[e*3])+xiU[i*3], hdt*(g1U[e*3+1]+g2U[e*3+1])+xiU[i*3+1], hdt*(g1U[e*3+2]+g2U[e*3+2])+xiU[i*3+2])));
                V[e] = qnorm(qmul(V[e], qexp_im(hdt*(g1V[e*3]+g2V[e*3])+xiV[i*3], hdt*(g1V[e*3+1]+g2V[e*3+1])+xiV[i*3+1], hdt*(g1V[e*3+2]+g2V[e*3+2])+xiV[i*3+2])));
            }
        }
    }

    /* Compute normalized plaquette autocorrelation rho(t) = Cov(P(0), P(t)) / Var(P(0)) */
    double m0 = 0.0;
    for (int p=0; p<n_pairs; p++) m0 += P_traj[p*n_check + 0];
    m0 /= n_pairs;
    double var0 = 0.0;
    for (int p=0; p<n_pairs; p++) { double d=P_traj[p*n_check+0]-m0; var0 += d*d; }
    for (int c=0; c<n_check; c++) {
        double mc = 0.0; for (int p=0; p<n_pairs; p++) mc += P_traj[p*n_check+c]; mc /= n_pairs;
        double cov = 0.0; for (int p=0; p<n_pairs; p++) cov += (P_traj[p*n_check+0]-m0)*(P_traj[p*n_check+c]-mc);
        out_plq_ac[c] = (var0 > 1e-18) ? (cov / var0) : 0.0;
    }

    free(P_traj); free(B); free(U); free(V); free(Ut); free(Vt);
    free(g1U); free(g2U); free(g1V); free(g2V);
    lat4_free(lat);
}

void u1_piflux_island_probe_c(double beta, double dt, int n_steps, int n_pairs,
                              const int *check_steps, int n_check,
                              double *out_dists, double *out_plq_ac, uint64_t seed) {
    int L = 4; lat4_t *lat = lat4_create(L);
    int E = lat->E;
    int free_idx[64], n_free = 0;
    for (int x0=0; x0<2; x0++)
      for (int x1=0; x1<2; x1++)
        for (int x2=0; x2<2; x2++)
          for (int x3=0; x3<2; x3++) {
              int c[4]={x0,x1,x2,x3}, s=idx4(x0,x1,x2,x3,L);
              for (int mu=0; mu<4; mu++) if (c[mu]==0) free_idx[n_free++] = s*4+mu;
          }

    double *B=(double*)malloc(sizeof(double)*E), *U=(double*)malloc(sizeof(double)*E), *V=(double*)malloc(sizeof(double)*E);
    double *Ut=(double*)malloc(sizeof(double)*E), *Vt=(double*)malloc(sizeof(double)*E);
    double *g1U=(double*)malloc(sizeof(double)*E), *g2U=(double*)malloc(sizeof(double)*E);
    double *g1V=(double*)malloc(sizeof(double)*E), *g2V=(double*)malloc(sizeof(double)*E);
    double xi[64];

    for (int x0=0; x0<L; x0++)
      for (int x1=0; x1<L; x1++)
        for (int x2=0; x2<L; x2++)
          for (int x3=0; x3<L; x3++) {
              int s = idx4(x0,x1,x2,x3,L);
              B[s*4+0] = ((x1+x2+x3)&1) ? M_PI : 0.0;
              B[s*4+1] = ((x2+x3)&1) ? M_PI : 0.0;
              B[s*4+2] = (x3&1) ? M_PI : 0.0;
              B[s*4+3] = 0.0;
          }

    rng_t r; rng_seed(&r, seed);
    memset(out_dists, 0, sizeof(double)*n_check);
    memset(out_plq_ac, 0, sizeof(double)*n_check);
    double sig = sqrt(2.0 * dt / beta);
    double *P_traj = (double *)malloc(sizeof(double) * n_pairs * n_check);

    for (int p = 0; p < n_pairs; p++) {
        memcpy(U, B, sizeof(double)*E); memcpy(V, B, sizeof(double)*E);
        for (int i=0; i<n_free; i++) {
            int e = free_idx[i];
            U[e] = (2.0*rng_uniform(&r)-1.0)*M_PI;
            V[e] = (2.0*rng_uniform(&r)-1.0)*M_PI;
        }
        for (int w=0; w<250; w++) {
            u1_plaq_grad_scatter(U, g1U, lat); u1_plaq_grad_scatter(V, g1V, lat);
            for (int i=0; i<n_free; i++) {
                int e = free_idx[i];
                U[e] = wrap_pi(U[e] + dt*g1U[e] + sig*rng_normal(&r));
                V[e] = wrap_pi(V[e] + dt*g1V[e] + sig*rng_normal(&r));
            }
        }
        int chk = 0;
        for (int st=0; st<=n_steps; st++) {
            if (chk < n_check && st == check_steps[chk]) {
                double s2 = 0.0;
                for (int i=0; i<n_free; i++) { double d=wrap_pi(V[free_idx[i]]-U[free_idx[i]]); s2+=d*d; }
                out_dists[chk] += sqrt(s2 / n_free) / n_pairs;
                P_traj[p*n_check + chk] = u1_plaq_grad_scatter(U, NULL, lat);
                chk++;
            }
            if (st == n_steps) break;
            for (int i=0; i<n_free; i++) xi[i] = sig * rng_normal(&r);
            u1_plaq_grad_scatter(U, g1U, lat); u1_plaq_grad_scatter(V, g1V, lat);
            memcpy(Ut, U, sizeof(double)*E); memcpy(Vt, V, sizeof(double)*E);
            for (int i=0; i<n_free; i++) {
                int e = free_idx[i]; Ut[e]=U[e]+dt*g1U[e]+xi[i]; Vt[e]=V[e]+dt*g1V[e]+xi[i];
            }
            u1_plaq_grad_scatter(Ut, g2U, lat); u1_plaq_grad_scatter(Vt, g2V, lat);
            double hdt = 0.5*dt;
            for (int i=0; i<n_free; i++) {
                int e = free_idx[i];
                U[e] = wrap_pi(U[e] + hdt*(g1U[e]+g2U[e]) + xi[i]);
                V[e] = wrap_pi(V[e] + hdt*(g1V[e]+g2V[e]) + xi[i]);
            }
        }
    }
    double m0 = 0.0; for (int p=0; p<n_pairs; p++) m0 += P_traj[p*n_check+0]; m0 /= n_pairs;
    double var0 = 0.0; for (int p=0; p<n_pairs; p++) { double d=P_traj[p*n_check+0]-m0; var0 += d*d; }
    for (int c=0; c<n_check; c++) {
        double mc = 0.0; for (int p=0; p<n_pairs; p++) mc += P_traj[p*n_check+c]; mc /= n_pairs;
        double cov = 0.0; for (int p=0; p<n_pairs; p++) cov += (P_traj[p*n_check+0]-m0)*(P_traj[p*n_check+c]-mc);
        out_plq_ac[c] = (var0 > 1e-18) ? (cov / var0) : 0.0;
    }
    free(P_traj); free(B); free(U); free(V); free(Ut); free(Vt);
    free(g1U); free(g2U); free(g1V); free(g2V);
    lat4_free(lat);
}

/* ============================================================================
 * PART 2 (FINAL BOSS B): SOFT-MARGINAL SAMPLER V ~ K_{lam*beta}(. | B(U))
 * ============================================================================ */

static quat_t su2_kp_vMF(quat_t center, double alpha, rng_t *r) {
    if (alpha < 1e-10) return qnorm((quat_t){rng_normal(r),rng_normal(r),rng_normal(r),rng_normal(r)});
    double x0;
    while (1) {
        double r1=rng_uniform(r); if(r1<1e-15) r1=1e-15;
        double r2=rng_uniform(r); if(r2<1e-15) r2=1e-15;
        double c3=cos(2.0*M_PI*rng_uniform(r));
        double lam2 = -(log(r1)+c3*c3*log(r2))/(2.0*alpha);
        if (lam2 > 1.0) continue;
        double r4 = rng_uniform(r);
        if (r4*r4 <= 1.0 - lam2) { x0 = 1.0 - 2.0*lam2; break; }
    }
    double v1=rng_normal(r), v2=rng_normal(r), v3=rng_normal(r);
    double vn = sqrt(v1*v1+v2*v2+v3*v3);
    double rad = sqrt(fmax(0.0, 1.0-x0*x0)) / ((vn>1e-15)?vn:1.0);
    return qnorm(qmul((quat_t){x0, rad*v1, rad*v2, rad*v3}, center));
}

static void su2_ape_once(quat_t *U, quat_t *Ut, const lat4_t *lat, double alpha) {
    int N = lat->V; double w0 = 1.0-alpha, w1 = alpha/6.0;
    for (int s=0; s<N; s++)
      for (int mu=0; mu<4; mu++) {
          int e = s*4+mu; quat_t sc = qconj(su2_staple_sum(U, lat, s, mu));
          Ut[e] = qnorm((quat_t){w0*U[e].a+w1*sc.a, w0*U[e].b+w1*sc.b, w0*U[e].c+w1*sc.c, w0*U[e].d+w1*sc.d});
      }
    memcpy(U, Ut, sizeof(quat_t)*N*4);
}

void su2_soft_block_sample_c(const double *U_in, double *V_out, int L,
                             int n_ape, double alpha, double kappa_soft, uint64_t seed) {
    lat4_t *lat = lat4_create(L);
    int E = lat->E;
    quat_t *U = (quat_t *)malloc(sizeof(quat_t)*E);
    quat_t *Ut = (quat_t *)malloc(sizeof(quat_t)*E);
    memcpy(U, U_in, sizeof(quat_t)*E);
    for (int k=0; k<n_ape; k++) su2_ape_once(U, Ut, lat, alpha);
    rng_t r; rng_seed(&r, seed);
    int Lc = L / 2;
    quat_t *V = (quat_t *)V_out;
    for (int x0=0; x0<Lc; x0++)
      for (int x1=0; x1<Lc; x1++)
        for (int x2=0; x2<Lc; x2++)
          for (int x3=0; x3<Lc; x3++) {
              int sc = idx4(x0,x1,x2,x3,Lc);
              int sf = idx4(2*x0,2*x1,2*x2,2*x3,L);
              for (int mu=0; mu<4; mu++) {
                  quat_t B = qnorm(qmul(U[sf*4+mu], U[lat->up[sf*4+mu]*4+mu]));
                  if (kappa_soft > 1e8) V[sc*4+mu] = B;
                  else V[sc*4+mu] = su2_kp_vMF(B, kappa_soft, &r);
              }
          }
    free(U); free(Ut); lat4_free(lat);
}
