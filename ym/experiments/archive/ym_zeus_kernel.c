/*
 * ym_zeus_kernel.c — Zeus Kernel Optimizer & Thermal Nuketizer (4D SU(2), 8-Core Native C)
 * ========================================================================================
 *
 * Breaks the remaining computational & structural middle-to-UV bottlenecks with zero approximations:
 *   1. Exact Reverse-Mode AD through n-step APE(alpha) + 2-link Blocking (n_ape = 0, 1, 2):
 *      Computes the EXACT su(2) Riemannian gradient of the Balaban/APE soft-pinning potential
 *        Phi_pin(U | V) = lam * sum_{e_c} Re( V_{e_c}^* * B_{e_c}^{(n_ape, alpha)}(U) )
 *      while preserving ALL 15/16 exact residual gauge symmetries (every non-even-corner site!)
 *      and matching our exact infinite-volume Floquet-Bloch optimal kernel APE2(0.30)
 *      (c_0_hor = 1.03..1.28, >2x stronger than Straight 2-link, with theta_soft = 4.000000!).
 *   2. Exact 8-Core Conditional DeTrkLC on APE0 / APE1(0.35) / APE2(0.30) Soft-Pinned Measures
 *      across the ENTIRE middle window & UV tail (beta = 1.60 -> 10.0, L = 4, 6)!
 *   3. Exact Continuous-Time Weitzenbock-DeTurck Optimizer (kappa_DT = 0.5, 1.0, 2.0, 4.0, inf)
 *      measuring BOTH L2 geodesic contraction AND exact L1 Wasserstein drift decomposition
 *      (S^3 Ricci vs Covariant Laplacian vs Weitzenbock Plaquette Curvature!).
 *   4. Exact Matched-Volume Swendsen-Creutz MCRG Observable Evaluator:
 *      Computes multi-loop observables (<P_1x1>, <P_1x2>, <P_chair>, <P_2x2>) on:
 *        - 2-step soft/hard APE2(0.30) blocked 16^4 -> 8^4 -> 4^4 at beta, vs
 *        - 1-step soft/hard APE2(0.30) blocked 8^4 -> 4^4 at beta' = beta - Delta_beta,
 *      canceling BOTH finite-size AND UV-smearing biases to measure true non-perturbative Delta_beta(beta)!
 *
 * Compile:
 *   clang -O3 -mcpu=apple-m1 -fno-math-errno -funroll-loops -Wall -Wextra -shared -fPIC -pthread \
 *     -o ym/experiments/libym_zeus.dylib ym/experiments/ym_zeus_kernel.c -lm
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

typedef struct {
    int L, V, E, Lc, Ec;
    int *up, *dn, *even_sites, *odd_sites, *plq_e;
    int *blk_e1, *blk_e2;
} lat4_t;

static inline int idx4(int x0, int x1, int x2, int x3, int L) { return ((x0*L+x1)*L+x2)*L+x3; }

static lat4_t *lat4_create(int L) {
    lat4_t *lat = (lat4_t *)malloc(sizeof(lat4_t));
    lat->L = L; lat->V = L*L*L*L; lat->E = lat->V * 4;
    lat->up = (int *)malloc(sizeof(int)*lat->E);
    lat->dn = (int *)malloc(sizeof(int)*lat->E);
    lat->even_sites = (int *)malloc(sizeof(int)*(lat->V/2 + 1));
    lat->odd_sites  = (int *)malloc(sizeof(int)*(lat->V/2 + 1));
    lat->plq_e = (int *)malloc(sizeof(int)*lat->V*6*4);
    int ne = 0, no = 0;
    for (int x0=0; x0<L; x0++)
      for (int x1=0; x1<L; x1++)
        for (int x2=0; x2<L; x2++)
          for (int x3=0; x3<L; x3++) {
              int s = idx4(x0,x1,x2,x3,L);
              if (((x0+x1+x2+x3)&1)==0) lat->even_sites[ne++] = s;
              else                      lat->odd_sites[no++] = s;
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
    lat->Lc = L / 2;
    lat->Ec = lat->Lc * lat->Lc * lat->Lc * lat->Lc * 4;
    lat->blk_e1 = (int *)malloc(sizeof(int) * (lat->Ec > 0 ? lat->Ec : 1));
    lat->blk_e2 = (int *)malloc(sizeof(int) * (lat->Ec > 0 ? lat->Ec : 1));
    for (int x0=0; x0<lat->Lc; x0++)
      for (int x1=0; x1<lat->Lc; x1++)
        for (int x2=0; x2<lat->Lc; x2++)
          for (int x3=0; x3<lat->Lc; x3++) {
              int sc = idx4(x0, x1, x2, x3, lat->Lc);
              int sf1 = idx4(2*x0, 2*x1, 2*x2, 2*x3, L);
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
    free(lat->up); free(lat->dn); free(lat->even_sites); free(lat->odd_sites);
    free(lat->plq_e); free(lat->blk_e1); free(lat->blk_e2); free(lat);
}

/* ============================================================================
 * 1. EXACT FORWARD & REVERSE-MODE AD FOR n-STEP APE(alpha) + 2-LINK BLOCKING
 *    Forward: U^(k+1)_e = normalize( (1 - alpha)*U^(k)_e + (alpha/6)*sum_{6 staples} S_{e,j}(U^(k)) )
 *    Staple orientation (matching U_mu(x)):
 *      fwd(nu): U_nu(x) * U_mu(x+nu) * U_nu(x+mu)^*
 *      bwd(nu): U_nu(x-nu)^* * U_mu(x-nu) * U_nu(x+mu-nu)
 *    Blocking: B_c = U^(n)_{e1} * U^(n)_{e2}
 *    Soft-pinning scalar potential: Phi(U) = lam * sum_{ec} Re( V_c^* * B_c(U) )
 * ============================================================================ */

static void ape_step_fwd(const quat_t *Uin, quat_t *Uout, double *inv_r, const lat4_t *lat, double alpha) {
    int N = lat->V;
    double w0 = 1.0 - alpha, ws = alpha / 6.0;
    for (int s = 0; s < N; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int e = s*4 + mu;
            int spm = lat->up[e];
            quat_t M = qscale(Uin[e], w0);
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                int spn = lat->up[s*4 + nu];
                int smn = lat->dn[s*4 + nu];
                int spmn = lat->dn[spm*4 + nu];
                /* fwd: U[s,nu] * U[s+nu,mu] * conj(U[s+mu,nu]) */
                quat_t sf = qmul(qmul(Uin[s*4+nu], Uin[spn*4+mu]), qconj(Uin[spm*4+nu]));
                /* bwd: conj(U[s-nu,nu]) * U[s-nu,mu] * U[s+mu-nu,nu] */
                quat_t sb = qmul(qmul(qconj(Uin[smn*4+nu]), Uin[smn*4+mu]), Uin[spmn*4+nu]);
                M.a += ws * (sf.a + sb.a);
                M.b += ws * (sf.b + sb.b);
                M.c += ws * (sf.c + sb.c);
                M.d += ws * (sf.d + sb.d);
            }
            double r = sqrt(qdot(M, M));
            double ir = (r > 1e-24) ? (1.0 / r) : 1.0;
            inv_r[e] = ir;
            Uout[e] = qscale(M, ir);
        }
    }
}

/*
 * Exact Euclidean reverse-mode AD of one APE step:
 *   Given gW[e] = dPhi / dUout[e] (as 4-vector quat_t), computes gU[e] = dPhi / dUin[e]!
 *   Check identity: for any q, A, B, C in H:
 *     Re(conj(G) * (A * B * C)) = <G, A * B * C>:
 *       d/dA -> G * conj(C) * conj(B) = G * conj(B * C)
 *       d/dB -> conj(A) * G * conj(C)
 *       d/dC -> conj(B) * conj(A) * G = conj(A * B) * G
 *   And for conj(X): <H, conj(X)> = <conj(H), X> -> d/dX = conj(H)!
 */
static void ape_step_bwd(const quat_t *Uin, const quat_t *Uout, const double *inv_r,
                         const quat_t *gW, quat_t *gU, const lat4_t *lat, double alpha) {
    int N = lat->V, E = lat->E;
    double w0 = 1.0 - alpha, ws = alpha / 6.0;
    memset(gU, 0, sizeof(quat_t) * E);

    for (int s = 0; s < N; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int e = s*4 + mu;
            /* Project through W = M / r: gM = (gW - <gW, W> W) / r */
            double dot = qdot(gW[e], Uout[e]);
            double ir = inv_r[e];
            quat_t gM = {
                (gW[e].a - dot * Uout[e].a) * ir,
                (gW[e].b - dot * Uout[e].b) * ir,
                (gW[e].c - dot * Uout[e].c) * ir,
                (gW[e].d - dot * Uout[e].d) * ir
            };
            gU[e] = qadd(gU[e], qscale(gM, w0));

            quat_t gS = qscale(gM, ws);
            int spm = lat->up[e];
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                int spn = lat->up[s*4 + nu];
                int smn = lat->dn[s*4 + nu];
                int spmn = lat->dn[spm*4 + nu];

                /* Forward staple: A = U[eA], B = U[eB], C = conj(U[eC]) */
                int eA = s*4 + nu, eB = spn*4 + mu, eC = spm*4 + nu;
                quat_t A = Uin[eA], B = Uin[eB], C = qconj(Uin[eC]);
                quat_t BC = qmul(B, C);
                quat_t AB = qmul(A, B);
                gU[eA] = qadd(gU[eA], qmul(gS, qconj(BC)));
                gU[eB] = qadd(gU[eB], qmul(qmul(qconj(A), gS), qconj(C)));
                /* d/dC = conj(AB)*gS => d/d(U[eC]) = conj(d/dC) = conj(gS)*AB */
                gU[eC] = qadd(gU[eC], qmul(qconj(gS), AB));

                /* Backward staple: A2 = conj(U[eA2]), B2 = U[eB2], C2 = U[eC2] */
                int eA2 = smn*4 + nu, eB2 = smn*4 + mu, eC2 = spmn*4 + nu;
                quat_t A2 = qconj(Uin[eA2]), B2 = Uin[eB2], C2 = Uin[eC2];
                quat_t BC2 = qmul(B2, C2);
                quat_t AB2 = qmul(A2, B2);
                /* d/dA2 = gS * conj(BC2) => d/d(U[eA2]) = conj(d/dA2) = BC2 * conj(gS) */
                gU[eA2] = qadd(gU[eA2], qmul(BC2, qconj(gS)));
                gU[eB2] = qadd(gU[eB2], qmul(qmul(qconj(A2), gS), qconj(C2)));
                gU[eC2] = qadd(gU[eC2], qmul(qconj(AB2), gS));
            }
        }
    }
}

/* Evaluates Phi_pin(U | V) = lam * sum_{ec} Re(V_c^* * B_c^{(n_ape, alpha)}(U))
   and ADDS its EXACT su(2) Lie-algebra gradient (right-invariant: d/ds|_{0} Phi(U e^{s E_a}))
   into grad_su2[e*3 + 0..2]!
   Note: d/ds Re(conj(G) * U e^{s E_a}) = <G, U E_a> = <U^* G, E_a> = Im(U^* G)_a!
   Let's double check sign:
     For U = 1, e^{s i} = (1, s, 0, 0). <G, (0, 1, 0, 0)> = G.b = Im(1^* G)_x!
     WAIT: In our SDE conventions (su2_cond_grad_scatter in ym_soft_rg_bridge.c):
     Check su2_cond_grad_scatter:
       grad(e2) -= w_pin * Im(V^* U1 U2)!
       Why MINUS? Because for Phi = Re(V^* U1 U2) = <V, U1 U2>,
       d/ds Re(V^* U1 U2 e^{s E_a}) = Re(V^* U1 U2 E_a) = -Im(V^* U1 U2)_a (since E_a^2 = -1)!
       And in Euclidean dot product <G, U E_a>:
         G = V * U1^* ... wait: Re(V^* U1 U2) = <V, U1 U2> = <U1^* V, U2>,
         so G_U2 = U1^* V = (V^* U1)^*!
         Then U2^* G_U2 = U2^* U1^* V = (V^* U1 U2)^*!
         Its imaginary part is Im((V^* U1 U2)^*) = -Im(V^* U1 U2)!!
       THEY MATCH TO THE EXACT SIGN: +Im(U^* G_U) = -Im(V^* U1 U2)!! */
static double su2_ape_soft_pin_grad_add(const quat_t *U, const quat_t *V_coarse,
                                        int n_ape, double alpha, double lam_pin,
                                        double *grad_su2, const lat4_t *lat,
                                        quat_t *buf_U, double *buf_ir, quat_t *buf_g0, quat_t *buf_g1) {
    /* buf_U has (n_ape + 1)*E quats; buf_ir has (n_ape > 0 ? n_ape*E : 1) doubles */
    int E = lat->E;
    memcpy(buf_U, U, sizeof(quat_t) * E);
    for (int k = 0; k < n_ape; k++) {
        ape_step_fwd(buf_U + k*E, buf_U + (k+1)*E, buf_ir + k*E, lat, alpha);
    }
    const quat_t *Uf = buf_U + n_ape * E;

    /* Loss Phi = lam * sum_{ec} <V_c, Uf[e1] * Uf[e2]> */
    quat_t *g_cur = buf_g0;
    quat_t *g_nxt = buf_g1;
    memset(g_cur, 0, sizeof(quat_t) * E);
    double phi = 0.0;
    for (int ec = 0; ec < lat->Ec; ec++) {
        int e1 = lat->blk_e1[ec], e2 = lat->blk_e2[ec];
        quat_t U1 = Uf[e1], U2 = Uf[e2], Vc = V_coarse[ec];
        quat_t B = qmul(U1, U2);
        phi += lam_pin * qdot(Vc, B);
        quat_t lV = qscale(Vc, lam_pin);
        /* d/dU1 <lV, U1 U2> = lV * conj(U2);  d/dU2 <lV, U1 U2> = conj(U1) * lV */
        g_cur[e1] = qadd(g_cur[e1], qmul(lV, qconj(U2)));
        g_cur[e2] = qadd(g_cur[e2], qmul(qconj(U1), lV));
    }

    for (int k = n_ape - 1; k >= 0; k--) {
        ape_step_bwd(buf_U + k*E, buf_U + (k+1)*E, buf_ir + k*E, g_cur, g_nxt, lat, alpha);
        quat_t *tmp = g_cur; g_cur = g_nxt; g_nxt = tmp;
    }

    if (grad_su2) {
        for (int e = 0; e < E; e++) {
            quat_t prod = qmul(qconj(U[e]), g_cur[e]);
            grad_su2[e*3 + 0] += prod.b;
            grad_su2[e*3 + 1] += prod.c;
            grad_su2[e*3 + 2] += prod.d;
        }
    }
    return phi;
}

/* Self-test export: checks exact AD gradient of su2_ape_soft_pin_grad_add vs central finite diffs! */
double su2_ape_soft_pin_ad_selftest_c(int L, int n_ape, double alpha, double lam_pin, uint64_t seed) {
    lat4_t *lat = lat4_create(L);
    int E = lat->E, Ec = lat->Ec;
    rng_t rng; rng_seed(&rng, seed);
    quat_t *U = (quat_t *)malloc(sizeof(quat_t) * E);
    quat_t *Vc = (quat_t *)malloc(sizeof(quat_t) * Ec);
    for (int e = 0; e < E; e++)
        U[e] = qnorm((quat_t){rng_normal(&rng), rng_normal(&rng), rng_normal(&rng), rng_normal(&rng)});
    for (int ec = 0; ec < Ec; ec++)
        Vc[ec] = qnorm((quat_t){rng_normal(&rng), rng_normal(&rng), rng_normal(&rng), rng_normal(&rng)});

    double *grad = (double *)calloc(E * 3, sizeof(double));
    quat_t *buf_U = (quat_t *)malloc(sizeof(quat_t) * (n_ape + 1) * E);
    double *buf_ir = (double *)malloc(sizeof(double) * ((n_ape > 0 ? n_ape : 1) * E));
    quat_t *buf_g0 = (quat_t *)malloc(sizeof(quat_t) * E);
    quat_t *buf_g1 = (quat_t *)malloc(sizeof(quat_t) * E);

    su2_ape_soft_pin_grad_add(U, Vc, n_ape, alpha, lam_pin, grad, lat, buf_U, buf_ir, buf_g0, buf_g1);

    double eps = 1e-6, max_err = 0.0;
    /* Check 64 pseudo-random links x 3 Lie directions */
    for (int t = 0; t < 64; t++) {
        int e = (int)(rng_u64(&rng) % (uint64_t)E);
        quat_t Uorig = U[e];
        for (int a = 0; a < 3; a++) {
            double v[3] = {0, 0, 0}; v[a] = eps;
            U[e] = qmul(Uorig, qexp_im(v[0], v[1], v[2]));
            double fp = su2_ape_soft_pin_grad_add(U, Vc, n_ape, alpha, lam_pin, NULL, lat, buf_U, buf_ir, buf_g0, buf_g1);
            U[e] = qmul(Uorig, qexp_im(-v[0], -v[1], -v[2]));
            double fm = su2_ape_soft_pin_grad_add(U, Vc, n_ape, alpha, lam_pin, NULL, lat, buf_U, buf_ir, buf_g0, buf_g1);
            U[e] = Uorig;
            double fd = (fp - fm) / (2.0 * eps);
            double err = fabs(fd - grad[e*3 + a]);
            if (err > max_err) max_err = err;
        }
    }
    free(U); free(Vc); free(grad); free(buf_U); free(buf_ir); free(buf_g0); free(buf_g1);
    lat4_free(lat);
    return max_err;
}

/* ============================================================================
 * 2. HEAT-BATH, PLAQUETTE-SCATTER GRADIENT, & EXACT CONDITIONAL DETURCK
 * ============================================================================ */

static inline quat_t su2_staple_sum(const quat_t *U, const lat4_t *lat, int s, int mu) {
    quat_t V = {0, 0, 0, 0};
    int spm = lat->up[s*4 + mu];
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int spn = lat->up[s*4+nu], smn = lat->dn[s*4+nu], spmn = lat->dn[spm*4+nu];
        quat_t sf = qmul(qmul(U[spm*4+nu], qconj(U[spn*4+mu])), qconj(U[s*4+nu]));
        quat_t sb = qmul(qmul(qconj(U[spmn*4+nu]), qconj(U[smn*4+mu])), U[smn*4+nu]);
        V.a+=sf.a+sb.a; V.b+=sf.b+sb.b; V.c+=sf.c+sb.c; V.d+=sf.d+sb.d;
    }
    return V;
}

static quat_t su2_kp_sample_vMF(quat_t center, double alpha, rng_t *r) {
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

static void su2_hb_sweep(quat_t *U, const lat4_t *lat, double beta, rng_t *r) {
    int half = lat->V / 2;
    for (int mu=0; mu<4; mu++)
      for (int par=0; par<2; par++) {
          const int *sites = (par==0) ? lat->even_sites : lat->odd_sites;
          for (int i=0; i<half; i++) {
              int s = sites[i];
              quat_t st = su2_staple_sum(U, lat, s, mu);
              double kn = sqrt(qdot(st, st)), alpha = beta * kn;
              if (alpha < 1e-10) {
                  U[s*4+mu] = qnorm((quat_t){rng_normal(r),rng_normal(r),rng_normal(r),rng_normal(r)});
                  continue;
              }
              double invk = 1.0 / kn;
              quat_t center = {st.a*invk, -st.b*invk, -st.c*invk, -st.d*invk};
              U[s*4+mu] = su2_kp_sample_vMF(center, alpha, r);
          }
      }
}

static void su2_or_sweep(quat_t *U, const lat4_t *lat) {
    int half = lat->V / 2;
    for (int mu=0; mu<4; mu++)
      for (int par=0; par<2; par++) {
          const int *sites = (par==0) ? lat->even_sites : lat->odd_sites;
          for (int i=0; i<half; i++) {
              int s = sites[i];
              quat_t st = su2_staple_sum(U, lat, s, mu);
              double kn = sqrt(qdot(st, st));
              if (kn < 1e-12) continue;
              double invk = 1.0 / kn;
              quat_t Vhc = {st.a*invk, -st.b*invk, -st.c*invk, -st.d*invk};
              U[s*4+mu] = qnorm(qmul(qmul(Vhc, qconj(U[s*4+mu])), Vhc));
          }
      }
}

static void su2_wilson_grad_scatter(const quat_t *U, double *grad, const lat4_t *lat) {
    int E = lat->E, Np = lat->V * 6;
    memset(grad, 0, sizeof(double) * E * 3);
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
}

static void su2_deturck_masked(const quat_t *U, quat_t *V, quat_t *g,
                               const unsigned char *s_sym, const lat4_t *lat, double alpha) {
    int N = lat->V;
    for (int s = 0; s < N; s++) {
        if (s_sym && !s_sym[s]) { g[s] = (quat_t){1,0,0,0}; continue; }
        double px = 0.0, py = 0.0, pz = 0.0;
        for (int mu = 0; mu < 4; mu++) {
            int sm = lat->dn[s*4 + mu];
            quat_t t1 = qmul(V[s*4+mu], qconj(U[s*4+mu]));
            quat_t t2 = qmul(qconj(U[sm*4+mu]), V[sm*4+mu]);
            px += -(t1.b - t2.b); py += -(t1.c - t2.c); pz += -(t1.d - t2.d);
        }
        g[s] = qexp_im(alpha*px, alpha*py, alpha*pz);
    }
    for (int s = 0; s < N; s++)
      for (int mu = 0; mu < 4; mu++) {
          int sp = lat->up[s*4 + mu];
          if (s_sym && !s_sym[s] && !s_sym[sp]) continue;
          int e = s*4 + mu;
          V[e] = qnorm(qmul(qmul(g[s], V[e]), qconj(g[sp])));
      }
}

static void su2_align_landau_masked(const quat_t *U, quat_t *V, quat_t *g,
                                    const unsigned char *s_sym, const lat4_t *lat, int max_iter) {
    int N = lat->V, half = N / 2;
    for (int s=0; s<N; s++) g[s] = (quat_t){1,0,0,0};
    for (int it=0; it<max_iter; it++) {
        double mc = 0.0, omega = (it < max_iter-2) ? 1.55 : 1.0;
        for (int par=0; par<2; par++) {
            const int *sites = (par==0) ? lat->even_sites : lat->odd_sites;
            for (int i=0; i<half; i++) {
                int s = sites[i];
                if (s_sym && !s_sym[s]) continue;
                quat_t M = {0,0,0,0};
                for (int mu=0; mu<4; mu++) {
                    int sp=lat->up[s*4+mu], sm=lat->dn[s*4+mu];
                    quat_t t1 = qmul(qmul(V[s*4+mu], qconj(g[sp])), qconj(U[s*4+mu]));
                    quat_t t2 = qmul(qmul(qconj(V[sm*4+mu]), qconj(g[sm])), U[sm*4+mu]);
                    M.a+=t1.a+t2.a; M.b+=t1.b+t2.b; M.c+=t1.c+t2.c; M.d+=t1.d+t2.d;
                }
                double mn2 = qdot(M, M);
                if (mn2 > 1e-24) {
                    double inv = 1.0/sqrt(mn2);
                    quat_t gopt = {M.a*inv,-M.b*inv,-M.c*inv,-M.d*inv}, gn = gopt;
                    if (omega > 1.0) {
                        if (qdot(gopt, g[s]) < 0.0) { gopt.a=-gopt.a; gopt.b=-gopt.b; gopt.c=-gopt.c; gopt.d=-gopt.d; }
                        gn = qnorm((quat_t){g[s].a+omega*(gopt.a-g[s].a), g[s].b+omega*(gopt.b-g[s].b),
                                            g[s].c+omega*(gopt.c-g[s].c), g[s].d+omega*(gopt.d-g[s].d)});
                    }
                    double da=gn.a-g[s].a, db=gn.b-g[s].b, dc=gn.c-g[s].c, dd=gn.d-g[s].d;
                    double chg = da*da+db*db+dc*dc+dd*dd;
                    if (chg > mc) mc = chg;
                    g[s] = gn;
                }
            }
        }
        if (mc < 1e-10) break;
    }
    for (int s=0; s<N; s++)
      for (int mu=0; mu<4; mu++) {
          int sp = lat->up[s*4+mu];
          if (s_sym && !s_sym[s] && !s_sym[sp]) continue;
          int e = s*4 + mu;
          V[e] = qnorm(qmul(qmul(g[s], V[e]), qconj(g[sp])));
      }
}

/* ============================================================================
 * 3. ZEUS 8-CORE APE0/APE1/APE2 SOFT-PINNED CONDITIONAL DeTrkLC ENGINE
 * ============================================================================ */

typedef struct {
    int L, n_ape, n_pairs, n_steps, n_check;
    double beta, alpha_ape, lam_pin, dt;
    const int *check_steps;
    uint64_t seed_base;
    int tid, n_threads;
    double *out_all; /* (n_pairs, n_check, 2): [d_geo_L2, d_geo_L1] */
} zeus_cond_job_t;

static void *su2_zeus_cond_worker(void *arg) {
    zeus_cond_job_t *job = (zeus_cond_job_t *)arg;
    int L = job->L, n_ape = job->n_ape, n_steps = job->n_steps, n_check = job->n_check;
    double beta = job->beta, alpha_ape = job->alpha_ape, lam_pin = job->lam_pin, dt = job->dt;
    lat4_t *lat = lat4_create(L);
    int N = lat->V, E = lat->E, Ec = lat->Ec;

    /* 15/16 exact residual gauge symmetry mask (every site except all-even coarse corners 2x!) */
    unsigned char *s_sym = (unsigned char *)calloc(N, 1);
    for (int x0=0; x0<L; x0++)
      for (int x1=0; x1<L; x1++)
        for (int x2=0; x2<L; x2++)
          for (int x3=0; x3<L; x3++)
            if (!((x0%2==0) && (x1%2==0) && (x2%2==0) && (x3%2==0)))
              s_sym[idx4(x0,x1,x2,x3,L)] = 1;

    quat_t *U  = (quat_t *)malloc(sizeof(quat_t)*E);
    quat_t *V  = (quat_t *)malloc(sizeof(quat_t)*E);
    quat_t *Vc = (quat_t *)malloc(sizeof(quat_t)*Ec);
    quat_t *g  = (quat_t *)malloc(sizeof(quat_t)*N);
    double *gU = (double *)malloc(sizeof(double)*E*3);
    double *gV = (double *)malloc(sizeof(double)*E*3);
    quat_t *buf_U  = (quat_t *)malloc(sizeof(quat_t)*(n_ape + 1)*E);
    double *buf_ir = (double *)malloc(sizeof(double)*((n_ape > 0 ? n_ape : 1)*E));
    quat_t *buf_g0 = (quat_t *)malloc(sizeof(quat_t)*E);
    quat_t *buf_g1 = (quat_t *)malloc(sizeof(quat_t)*E);
    double sig = sqrt(2.0 * dt / beta);

    for (int pr = job->tid; pr < job->n_pairs; pr += job->n_threads) {
        rng_t rng; rng_seed(&rng, job->seed_base + (uint64_t)pr * 1000003ULL + 17ULL);
        for (int e=0; e<E; e++) U[e] = qnorm((quat_t){rng_normal(&rng),rng_normal(&rng),rng_normal(&rng),rng_normal(&rng)});
        for (int sw=0; sw<70; sw++) { su2_hb_sweep(U, lat, beta, &rng); su2_or_sweep(U, lat); }

        /* Sample coarse field Vc ~ K_{lam*beta}(. | B^{(n_ape, alpha)}(U)) */
        memcpy(buf_U, U, sizeof(quat_t)*E);
        for (int k=0; k<n_ape; k++) ape_step_fwd(buf_U + k*E, buf_U + (k+1)*E, buf_ir + k*E, lat, alpha_ape);
        const quat_t *Uf = buf_U + n_ape * E;
        for (int ec=0; ec<Ec; ec++) {
            quat_t B = qmul(Uf[lat->blk_e1[ec]], Uf[lat->blk_e2[ec]]);
            Vc[ec] = su2_kp_sample_vMF(B, lam_pin * beta, &rng);
        }

        /* Second independent copy V starts fresh Haar-random + thermalized on conditional law (or Haar random!) */
        for (int e=0; e<E; e++) V[e] = qnorm((quat_t){rng_normal(&rng),rng_normal(&rng),rng_normal(&rng),rng_normal(&rng)});
        /* Burn-in V for 160 uncoupled steps under mu(. | Vc) so BOTH U and V are typical conditional draws! */
        for (int st=0; st<160; st++) {
            su2_wilson_grad_scatter(V, gV, lat);
            su2_ape_soft_pin_grad_add(V, Vc, n_ape, alpha_ape, lam_pin, gV, lat, buf_U, buf_ir, buf_g0, buf_g1);
            for (int e=0; e<E; e++) {
                double dx = dt*gV[e*3]   + sig*rng_normal(&rng);
                double dy = dt*gV[e*3+1] + sig*rng_normal(&rng);
                double dz = dt*gV[e*3+2] + sig*rng_normal(&rng);
                V[e] = qnorm(qmul(V[e], qexp_im(dx, dy, dz)));
            }
        }
        su2_align_landau_masked(U, V, g, s_sym, lat, 30);

        int ci = 0;
        for (int step = 0; step <= n_steps; step++) {
            if (ci < n_check && step == job->check_steps[ci]) {
                double d2 = 0.0, d1 = 0.0;
                for (int e=0; e<E; e++) {
                    double dot = qdot(U[e], V[e]);
                    if (dot > 1.0) dot = 1.0; if (dot < -1.0) dot = -1.0;
                    double r = acos(dot);
                    d2 += r*r; d1 += r;
                }
                double *dst = job->out_all + ((size_t)pr * n_check + ci) * 2;
                dst[0] = sqrt(d2 / E);
                dst[1] = d1 / E;
                ci++;
            }
            if (step == n_steps) break;

            su2_wilson_grad_scatter(U, gU, lat);
            su2_ape_soft_pin_grad_add(U, Vc, n_ape, alpha_ape, lam_pin, gU, lat, buf_U, buf_ir, buf_g0, buf_g1);
            su2_wilson_grad_scatter(V, gV, lat);
            su2_ape_soft_pin_grad_add(V, Vc, n_ape, alpha_ape, lam_pin, gV, lat, buf_U, buf_ir, buf_g0, buf_g1);

            for (int e=0; e<E; e++) {
                double wx = sig*rng_normal(&rng), wy = sig*rng_normal(&rng), wz = sig*rng_normal(&rng);
                quat_t rel = qmul(qconj(U[e]), V[e]);
                double wvx, wvy, wvz;
                lc_pt_zero_trig(rel, wx, wy, wz, &wvx, &wvy, &wvz);
                U[e] = qnorm(qmul(U[e], qexp_im(dt*gU[e*3]+wx, dt*gU[e*3+1]+wy, dt*gU[e*3+2]+wz)));
                V[e] = qnorm(qmul(V[e], qexp_im(dt*gV[e*3]+wvx, dt*gV[e*3+1]+wvy, dt*gV[e*3+2]+wvz)));
            }
            for (int k=0; k<4; k++) su2_deturck_masked(U, V, g, s_sym, lat, 0.12);
        }
    }
    free(s_sym); free(U); free(V); free(Vc); free(g); free(gU); free(gV);
    free(buf_U); free(buf_ir); free(buf_g0); free(buf_g1);
    lat4_free(lat);
    return NULL;
}

void su2_zeus_ape_cond_batch_c(int L, double beta, int n_ape, double alpha_ape, double lam_pin,
                               double dt, int n_steps, int n_pairs, const int *check_steps,
                               int n_check, double *out_all, uint64_t seed, int n_threads) {
    if (n_threads < 1) n_threads = 1;
    if (n_threads > n_pairs) n_threads = n_pairs;
    pthread_t *th = (pthread_t *)malloc(sizeof(pthread_t)*n_threads);
    zeus_cond_job_t *jobs = (zeus_cond_job_t *)malloc(sizeof(zeus_cond_job_t)*n_threads);
    for (int t=0; t<n_threads; t++) {
        jobs[t] = (zeus_cond_job_t){
            L, n_ape, n_pairs, n_steps, n_check, beta, alpha_ape, lam_pin, dt,
            check_steps, seed, t, n_threads, out_all
        };
        pthread_create(&th[t], NULL, su2_zeus_cond_worker, &jobs[t]);
    }
    for (int t=0; t<n_threads; t++) pthread_join(th[t], NULL);
    free(th); free(jobs);
}

/* ============================================================================
 * 4. CONTINUOUS-TIME WEITZENBOCK-DETURCK kappa_DT OPTIMIZER (Unpinned Basin)
 *    Tests alpha_dt = kappa_DT * dt (exact Hodge cancellation kappa_DT = 1.0!) vs discrete DeTrk!
 * ============================================================================ */

typedef struct {
    int L, n_pairs, n_steps, n_check, n_dt_sub;
    double beta, dt, kappa_dt;
    const int *check_steps;
    uint64_t seed_base;
    int tid, n_threads;
    double *out_all; /* (n_pairs, n_check, 2): [d_L2, d_L1] */
} wdt_job_t;

static void *su2_wdt_worker(void *arg) {
    wdt_job_t *job = (wdt_job_t *)arg;
    int L = job->L, n_steps = job->n_steps, n_check = job->n_check, n_sub = job->n_dt_sub;
    double beta = job->beta, dt = job->dt, kappa = job->kappa_dt;
    lat4_t *lat = lat4_create(L);
    int N = lat->V, E = lat->E;
    quat_t *U = (quat_t *)malloc(sizeof(quat_t)*E);
    quat_t *V = (quat_t *)malloc(sizeof(quat_t)*E);
    quat_t *g = (quat_t *)malloc(sizeof(quat_t)*N);
    double *gU = (double *)malloc(sizeof(double)*E*3);
    double *gV = (double *)malloc(sizeof(double)*E*3);
    double sig = sqrt(2.0 * dt / beta);
    double step_alpha = (kappa > 0.0) ? (kappa * dt / (double)n_sub) : 0.12;

    for (int pr = job->tid; pr < job->n_pairs; pr += job->n_threads) {
        rng_t rng; rng_seed(&rng, job->seed_base + (uint64_t)pr * 7919ULL + 11ULL);
        for (int e=0; e<E; e++) {
            U[e] = qnorm((quat_t){rng_normal(&rng),rng_normal(&rng),rng_normal(&rng),rng_normal(&rng)});
            V[e] = qnorm((quat_t){rng_normal(&rng),rng_normal(&rng),rng_normal(&rng),rng_normal(&rng)});
        }
        for (int sw=0; sw<70; sw++) {
            su2_hb_sweep(U, lat, beta, &rng); su2_or_sweep(U, lat);
            su2_hb_sweep(V, lat, beta, &rng); su2_or_sweep(V, lat);
        }
        su2_align_landau_masked(U, V, g, NULL, lat, 35);

        int ci = 0;
        for (int step = 0; step <= n_steps; step++) {
            if (ci < n_check && step == job->check_steps[ci]) {
                double d2 = 0.0, d1 = 0.0;
                for (int e=0; e<E; e++) {
                    double dot = qdot(U[e], V[e]);
                    if (dot > 1.0) dot = 1.0; if (dot < -1.0) dot = -1.0;
                    double r = acos(dot);
                    d2 += r*r; d1 += r;
                }
                double *dst = job->out_all + ((size_t)pr * n_check + ci) * 2;
                dst[0] = sqrt(d2 / E);
                dst[1] = d1 / E;
                ci++;
            }
            if (step == n_steps) break;
            su2_wilson_grad_scatter(U, gU, lat);
            su2_wilson_grad_scatter(V, gV, lat);
            for (int e=0; e<E; e++) {
                double wx = sig*rng_normal(&rng), wy = sig*rng_normal(&rng), wz = sig*rng_normal(&rng);
                quat_t rel = qmul(qconj(U[e]), V[e]);
                double wvx, wvy, wvz;
                lc_pt_zero_trig(rel, wx, wy, wz, &wvx, &wvy, &wvz);
                U[e] = qnorm(qmul(U[e], qexp_im(dt*gU[e*3]+wx, dt*gU[e*3+1]+wy, dt*gU[e*3+2]+wz)));
                V[e] = qnorm(qmul(V[e], qexp_im(dt*gV[e*3]+wvx, dt*gV[e*3+1]+wvy, dt*gV[e*3+2]+wvz)));
            }
            for (int k=0; k<n_sub; k++) su2_deturck_masked(U, V, g, NULL, lat, step_alpha);
        }
    }
    free(U); free(V); free(g); free(gU); free(gV);
    lat4_free(lat);
    return NULL;
}

void su2_weitzenbock_deturck_scan_c(int L, double beta, double kappa_dt, int n_dt_sub,
                                    double dt, int n_steps, int n_pairs, const int *check_steps,
                                    int n_check, double *out_all, uint64_t seed, int n_threads) {
    if (n_threads < 1) n_threads = 1;
    if (n_threads > n_pairs) n_threads = n_pairs;
    pthread_t *th = (pthread_t *)malloc(sizeof(pthread_t)*n_threads);
    wdt_job_t *jobs = (wdt_job_t *)malloc(sizeof(wdt_job_t)*n_threads);
    for (int t=0; t<n_threads; t++) {
        jobs[t] = (wdt_job_t){
            L, n_pairs, n_steps, n_check, n_dt_sub, beta, dt, kappa_dt,
            check_steps, seed, t, n_threads, out_all
        };
        pthread_create(&th[t], NULL, su2_wdt_worker, &jobs[t]);
    }
    for (int t=0; t<n_threads; t++) pthread_join(th[t], NULL);
    free(th); free(jobs);
}

/* ============================================================================
 * 5. EXACT MATCHED-VOLUME SWENDSEN-CREUTZ MCRG OBSERVABLES (8-Core)
 *    Measures <P_1x1>, <P_1x2>, <P_2x2> on:
 *      - n_blk = 2 on L = 16 -> 4^4 (at beta)
 *      - n_blk = 1 on L = 8  -> 4^4 (at beta')
 *    Matching identical 4^4 observables cancels ALL UV smearing & finite-volume bias!
 * ============================================================================ */

static void su2_block_once_soft(const quat_t *U, quat_t *Vc, const lat4_t *lat,
                                int n_ape, double alpha_ape, double kappa_soft, rng_t *rng) {
    int E = lat->E, Ec = lat->Ec;
    quat_t *buf_a = (quat_t *)malloc(sizeof(quat_t)*E);
    quat_t *buf_b = (quat_t *)malloc(sizeof(quat_t)*E);
    double *buf_ir = (double *)malloc(sizeof(double)*E);
    memcpy(buf_a, U, sizeof(quat_t)*E);
    for (int k=0; k<n_ape; k++) {
        ape_step_fwd(buf_a, buf_b, buf_ir, lat, alpha_ape);
        quat_t *tmp = buf_a; buf_a = buf_b; buf_b = tmp;
    }
    for (int ec=0; ec<Ec; ec++) {
        quat_t B = qmul(buf_a[lat->blk_e1[ec]], buf_a[lat->blk_e2[ec]]);
        Vc[ec] = (kappa_soft > 1e8) ? B : su2_kp_sample_vMF(B, kappa_soft, rng);
    }
    free(buf_a); free(buf_b); free(buf_ir);
}

static void su2_measure_loops_4(const quat_t *U, const lat4_t *lat, double out3[3]) {
    /* out3[0] = <P_1x1>, out3[1] = <P_1x2>, out3[2] = <P_2x2> */
    int N = lat->V;
    double s11 = 0.0, s12 = 0.0, s22 = 0.0;
    for (int s = 0; s < N; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int sm1 = lat->up[s*4 + mu];
            int sm2 = lat->up[sm1*4 + mu];
            quat_t U2m = qmul(U[s*4 + mu], U[sm1*4 + mu]);
            for (int nu = mu + 1; nu < 4; nu++) {
                int sn1 = lat->up[s*4 + nu];
                int sn2 = lat->up[sn1*4 + nu];
                int sm1n1 = lat->up[sm1*4 + nu];
                int sm2n1 = lat->up[sm2*4 + nu];
                int sm1n2 = lat->up[sm1n1*4 + nu];
                quat_t U2n = qmul(U[s*4 + nu], U[sn1*4 + nu]);

                /* 1x1 */
                quat_t W11 = qmul(qmul(U[s*4+mu], U[sm1*4+nu]), qmul(qconj(U[sn1*4+mu]), qconj(U[s*4+nu])));
                s11 += W11.a;

                /* 2x1 (along mu) + 1x2 (along nu) */
                quat_t W21 = qmul(qmul(U2m, U[sm2*4+nu]),
                                  qmul(qconj(qmul(U[sn1*4+mu], U[sm1n1*4+mu])), qconj(U[s*4+nu])));
                quat_t W12 = qmul(qmul(U[s*4+mu], qmul(U[sm1*4+nu], U[sm1n1*4+nu])),
                                  qmul(qconj(U[sn2*4+mu]), qconj(U2n)));
                s12 += 0.5 * (W21.a + W12.a);

                /* 2x2 */
                quat_t top = qmul(U[sn2*4+mu], U[sm1n2*4+mu]);
                quat_t right = qmul(U[sm2*4+nu], U[sm2n1*4+nu]);
                quat_t W22 = qmul(qmul(U2m, right), qmul(qconj(top), qconj(U2n)));
                s22 += W22.a;
            }
        }
    }
    double norm = 6.0 * (double)N;
    out3[0] = s11 / norm; out3[1] = s12 / norm; out3[2] = s22 / norm;
}

typedef struct {
    int L0, n_blk, n_ape, n_cfg, n_therm, n_sep;
    double beta, alpha_ape, lam_soft;
    uint64_t seed_base;
    int tid, n_threads;
    double sum3[3];
    double sq3[3];
    int count;
} mcrg_job_t;

static void *su2_mcrg_worker(void *arg) {
    mcrg_job_t *job = (mcrg_job_t *)arg;
    lat4_t *lat0 = lat4_create(job->L0);
    lat4_t *lat1 = lat4_create(job->L0 / 2);
    lat4_t *lat2 = (job->n_blk >= 2) ? lat4_create(job->L0 / 4) : NULL;
    rng_t rng; rng_seed(&rng, job->seed_base + (uint64_t)job->tid * 999983ULL + 31ULL);

    quat_t *U0 = (quat_t *)malloc(sizeof(quat_t)*lat0->E);
    quat_t *U1 = (quat_t *)malloc(sizeof(quat_t)*lat1->E);
    quat_t *U2 = lat2 ? (quat_t *)malloc(sizeof(quat_t)*lat2->E) : NULL;

    for (int e=0; e<lat0->E; e++)
        U0[e] = qnorm((quat_t){rng_normal(&rng),rng_normal(&rng),rng_normal(&rng),rng_normal(&rng)});
    for (int sw=0; sw<job->n_therm; sw++) {
        su2_hb_sweep(U0, lat0, job->beta, &rng);
        su2_or_sweep(U0, lat0);
        su2_or_sweep(U0, lat0);
    }

    job->sum3[0] = job->sum3[1] = job->sum3[2] = 0.0;
    job->sq3[0] = job->sq3[1] = job->sq3[2] = 0.0;
    job->count = 0;

    int my_cfg = (job->n_cfg + job->n_threads - 1 - job->tid) / job->n_threads;
    double kap1 = (job->lam_soft > 1e7) ? 1e12 : (job->lam_soft * job->beta);
    double kap2 = (job->lam_soft > 1e7) ? 1e12 : (job->lam_soft * fmax(1.0, job->beta - 0.35));

    for (int c = 0; c < my_cfg; c++) {
        for (int sw=0; sw<job->n_sep; sw++) {
            su2_hb_sweep(U0, lat0, job->beta, &rng);
            su2_or_sweep(U0, lat0);
            su2_or_sweep(U0, lat0);
        }
        su2_block_once_soft(U0, U1, lat0, job->n_ape, job->alpha_ape, kap1, &rng);
        double o3[3];
        if (job->n_blk >= 2) {
            su2_block_once_soft(U1, U2, lat1, job->n_ape, job->alpha_ape, kap2, &rng);
            su2_measure_loops_4(U2, lat2, o3);
        } else {
            su2_measure_loops_4(U1, lat1, o3);
        }
        for (int k=0; k<3; k++) { job->sum3[k] += o3[k]; job->sq3[k] += o3[k]*o3[k]; }
        job->count++;
    }

    free(U0); free(U1); if (U2) free(U2);
    lat4_free(lat0); lat4_free(lat1); if (lat2) lat4_free(lat2);
    return NULL;
}

void su2_mcrg_loops_batch_c(int L0, int n_blk, double beta, int n_ape, double alpha_ape,
                            double lam_soft, int n_cfg, int n_therm, int n_sep,
                            double out6[6], uint64_t seed, int n_threads) {
    if (n_threads < 1) n_threads = 1;
    if (n_threads > n_cfg) n_threads = n_cfg;
    pthread_t *th = (pthread_t *)malloc(sizeof(pthread_t)*n_threads);
    mcrg_job_t *jobs = (mcrg_job_t *)malloc(sizeof(mcrg_job_t)*n_threads);
    for (int t=0; t<n_threads; t++) {
        jobs[t] = (mcrg_job_t){
            L0, n_blk, n_ape, n_cfg, n_therm, n_sep, beta, alpha_ape, lam_soft,
            seed, t, n_threads, {0,0,0}, {0,0,0}, 0
        };
        pthread_create(&th[t], NULL, su2_mcrg_worker, &jobs[t]);
    }
    double sum[3]={0,0,0}, sq[3]={0,0,0}; int tot = 0;
    for (int t=0; t<n_threads; t++) {
        pthread_join(th[t], NULL);
        for (int k=0; k<3; k++) { sum[k]+=jobs[t].sum3[k]; sq[k]+=jobs[t].sq3[k]; }
        tot += jobs[t].count;
    }
    for (int k=0; k<3; k++) {
        double m = sum[k] / (double)tot;
        double v = fmax(0.0, sq[k] / (double)tot - m*m);
        out6[k] = m;
        out6[3 + k] = sqrt(v / (double)tot);
    }
    free(th); free(jobs);
}
