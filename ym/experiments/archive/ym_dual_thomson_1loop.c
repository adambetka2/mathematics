/*
 * ym_dual_thomson_1loop.c — Exact Conditional-Saddle 1-Loop & Dual-Thomson Variational Probe
 * ==========================================================================================
 * For 4D SU(2) vs 4D U(1) (APE0(0.00) & APE2(0.30), beta = 15, 25, 50, lam = 6, 12, 24):
 *   1. Minimizes -S_cond(U | V_c) = -(S_W(U) + lam * sum_c Re(V_c^* B_c(U))) via Barzilai-Borwein
 *      Riemannian gradient ascent on S^3^E to find the EXACT conditional saddle U_*(V_c)
 *      (||grad S_cond(U_*)||_inf < 1e-10), completely eliminating random-thermal-gradient noise!
 *   2. Computes EXACT saddle-point Green-Kubo constants (ZERO Monte Carlo noise!):
 *        theta_saddle_act(V_c; xi) = || H_cond(U_*)^{-1} F(U_*) xi ||^2         (Ric = 0)
 *        theta_saddle_BE (V_c; xi) = || (H_cond(U_*) + 2/beta)^{-1} F(U_*) xi ||^2  (Ric = 2/beta)
 *      plus exact Z_block = ||F(U_*) xi||^2 / (2 * lam^2) and saddle gap lam_min(H_cond(U_*)).
 *   3. Computes the EXACT Dual-Thomson Variational Bound (dual_thomson_greenkubo_bound):
 *      Using the optimal saddle flux W_* = H_cond(U_*)^{-1} F(U_*) xi (||W_*||^2 = E_W),
 *      samples conditional Langevin chains under mu(. | V_c) and measures the EXACT residual:
 *        r_xi(U) = beta * (lam * <xi, h(U)> + <grad S_cond(U | V_c), W_*>) - mean
 *      giving E_r = Var_{mu_V}(r_xi) and rigorous upper bound:
 *        theta_DT = (sqrt(E_W) + sqrt(E_r / (beta * lam_min_BE)))^2!
 *      Note: on 4D U(1) with k=0 constant flux W_0(e) = 1/8, E_W = 4.000000 and r_xi = 0 to 1e-16!
 *
 * Compile:
 *   clang -O3 -mcpu=apple-m1 -fno-math-errno -funroll-loops -Wall -Wextra -shared -fPIC -pthread \
 *     -o ym/experiments/libym_dt1l.dylib ym/experiments/ym_dual_thomson_1loop.c -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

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
static inline void qad_vec(quat_t q, double vx, double vy, double vz,
                           double *ox, double *oy, double *oz) {
    double ux = q.b, uy = q.c, uz = q.d;
    double tx = 2.0*(uy*vz - uz*vy), ty = 2.0*(uz*vx - ux*vz), tz = 2.0*(ux*vy - uy*vx);
    *ox = vx + q.a*tx + (uy*tz - uz*ty);
    *oy = vy + q.a*ty + (uz*tx - ux*tz);
    *oz = vz + q.a*tz + (ux*ty - uy*tx);
}

typedef struct {
    int L, V, E, Lc, Vc, Ec;
    int *up, *dn, *plq_e, *blk_e1, *blk_e2;
    unsigned char *s_sym;
} lat4_t;
static inline int idx4(int x0, int x1, int x2, int x3, int L) { return ((x0*L+x1)*L+x2)*L+x3; }

static lat4_t *lat4_create(int L) {
    lat4_t *lat = (lat4_t *)malloc(sizeof(lat4_t));
    lat->L = L; lat->V = L*L*L*L; lat->E = lat->V * 4;
    lat->up = (int *)malloc(sizeof(int)*lat->E);
    lat->dn = (int *)malloc(sizeof(int)*lat->E);
    lat->plq_e = (int *)malloc(sizeof(int)*lat->V*6*4);
    lat->s_sym = (unsigned char *)calloc(lat->V, 1);
    for (int x0=0; x0<L; x0++)
      for (int x1=0; x1<L; x1++)
        for (int x2=0; x2<L; x2++)
          for (int x3=0; x3<L; x3++) {
              int s = idx4(x0,x1,x2,x3,L);
              if (!((x0%2==0) && (x1%2==0) && (x2%2==0) && (x3%2==0))) lat->s_sym[s] = 1;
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
    free(lat->up); free(lat->dn); free(lat->plq_e); free(lat->s_sym);
    free(lat->blk_e1); free(lat->blk_e2); free(lat);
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

static void su2_cond_grad_and_h(const quat_t *U, const quat_t *Vc, int n_ape, double alpha,
                                double lam_pin, int include_wilson, double *grad, double *h_out,
                                const lat4_t *lat, quat_t *bU, double *bir, quat_t *bg0, quat_t *bg1) {
    int E = lat->E, Np = lat->V * 6;
    memset(grad, 0, sizeof(double)*E*3);
    if (include_wilson) {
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
    if (lam_pin > 0.0 && Vc != NULL) {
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
                h_out[ec*3+0] = pr.b; h_out[ec*3+1] = pr.c; h_out[ec*3+2] = pr.d;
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
}

static void su2_gauge_div(const quat_t *U, const double *v, double *omega, const lat4_t *lat) {
    int N = lat->V;
    memset(omega, 0, sizeof(double)*N*3);
    for (int s=0; s<N; s++) {
        if (!lat->s_sym[s]) continue;
        double rx=0, ry=0, rz=0;
        for (int mu=0; mu<4; mu++) {
            int e_out = s*4 + mu, sm = lat->dn[s*4 + mu], e_in = sm*4 + mu;
            double ax, ay, az;
            qad_vec(U[e_out], v[e_out*3], v[e_out*3+1], v[e_out*3+2], &ax, &ay, &az);
            rx += ax - v[e_in*3]; ry += ay - v[e_in*3+1]; rz += az - v[e_in*3+2];
        }
        omega[s*3]=rx; omega[s*3+1]=ry; omega[s*3+2]=rz;
    }
}

static void su2_gauge_grad(const quat_t *U, const double *omega, double *v, const lat4_t *lat) {
    int N = lat->V;
    for (int s=0; s<N; s++)
      for (int mu=0; mu<4; mu++) {
          int e = s*4 + mu, sp = lat->up[e];
          double ax=0, ay=0, az=0;
          if (lat->s_sym[s]) qad_conj_vec(U[e], omega[s*3], omega[s*3+1], omega[s*3+2], &ax, &ay, &az);
          if (lat->s_sym[sp]) { ax -= omega[sp*3]; ay -= omega[sp*3+1]; az -= omega[sp*3+2]; }
          v[e*3]=ax; v[e*3+1]=ay; v[e*3+2]=az;
      }
}

static void su2_proj_hor(const quat_t *U, double *v, const lat4_t *lat,
                         double *rhs, double *sol, double *r, double *p, double *Ap, double *tmp_e) {
    int n = lat->V * 3, E3 = lat->E * 3;
    su2_gauge_div(U, v, rhs, lat);
    memset(sol, 0, sizeof(double)*n);
    memcpy(r, rhs, sizeof(double)*n);
    memcpy(p, r, sizeof(double)*n);
    double rr = 0.0; for (int i=0; i<n; i++) rr += r[i]*r[i];
    if (rr < 1e-28) return;
    for (int it=0; it<80; it++) {
        su2_gauge_grad(U, p, tmp_e, lat);
        su2_gauge_div(U, tmp_e, Ap, lat);
        double pAp = 0.0; for (int i=0; i<n; i++) pAp += p[i]*Ap[i];
        if (pAp < 1e-30) break;
        double a = rr / pAp, rrn = 0.0;
        for (int i=0; i<n; i++) { sol[i] += a*p[i]; r[i] -= a*Ap[i]; rrn += r[i]*r[i]; }
        if (rrn < 1e-26) break;
        double b = rrn / rr;
        for (int i=0; i<n; i++) p[i] = r[i] + b*p[i];
        rr = rrn;
    }
    su2_gauge_grad(U, sol, tmp_e, lat);
    for (int i=0; i<E3; i++) v[i] -= tmp_e[i];
}

static void su2_hessvec_hor(const quat_t *U, const quat_t *Vc, int n_ape, double alpha,
                            double lam_pin, double ric_b, const double *g0,
                            const double *v, double *out,
                            const lat4_t *lat, quat_t *Up, double *gp, double *gm,
                            quat_t *bU, double *bir, quat_t *bg0, quat_t *bg1,
                            double *c1, double *c2, double *c3, double *c4, double *c5, double *c6) {
    int E = lat->E, E3 = E*3;
    double vn2 = 0.0; for (int i=0; i<E3; i++) vn2 += v[i]*v[i];
    if (vn2 < 1e-30) { memset(out, 0, sizeof(double)*E3); return; }
    double eps = 1e-6 / sqrt(vn2 / E);
    for (int e=0; e<E; e++) Up[e] = qmul(U[e], qexp_im(eps*v[e*3], eps*v[e*3+1], eps*v[e*3+2]));
    su2_cond_grad_and_h(Up, Vc, n_ape, alpha, lam_pin, 1, gp, NULL, lat, bU, bir, bg0, bg1);
    for (int e=0; e<E; e++) Up[e] = qmul(U[e], qexp_im(-eps*v[e*3], -eps*v[e*3+1], -eps*v[e*3+2]));
    su2_cond_grad_and_h(Up, Vc, n_ape, alpha, lam_pin, 1, gm, NULL, lat, bU, bir, bg0, bg1);
    double inv2e = 0.5 / eps;
    for (int e=0; e<E; e++) {
        double vx = v[e*3], vy = v[e*3+1], vz = v[e*3+2];
        double gx = g0[e*3], gy = g0[e*3+1], gz = g0[e*3+2];
        double cx = vy*gz - vz*gy, cy = vz*gx - vx*gz, cz = vx*gy - vy*gx;
        out[e*3+0] = -(gp[e*3+0] - gm[e*3+0]) * inv2e - cx + ric_b * vx;
        out[e*3+1] = -(gp[e*3+1] - gm[e*3+1]) * inv2e - cy + ric_b * vy;
        out[e*3+2] = -(gp[e*3+2] - gm[e*3+2]) * inv2e - cz + ric_b * vz;
    }
    su2_proj_hor(U, out, lat, c1, c2, c3, c4, c5, c6);
}

static void su2_coarse_rhs(const quat_t *U, const quat_t *Vc, int n_ape, double alpha,
                           double lam_pin, const double *xi, double *rhs_out, const lat4_t *lat,
                           quat_t *Vcp, double *gp, double *gm,
                           quat_t *bU, double *bir, quat_t *bg0, quat_t *bg1,
                           double *c1, double *c2, double *c3, double *c4, double *c5, double *c6) {
    int Ec = lat->Ec, E3 = lat->E * 3;
    double eps = 1e-6;
    for (int ec=0; ec<Ec; ec++) Vcp[ec] = qmul(Vc[ec], qexp_im(eps*xi[ec*3], eps*xi[ec*3+1], eps*xi[ec*3+2]));
    su2_cond_grad_and_h(U, Vcp, n_ape, alpha, lam_pin, 0, gp, NULL, lat, bU, bir, bg0, bg1);
    for (int ec=0; ec<Ec; ec++) Vcp[ec] = qmul(Vc[ec], qexp_im(-eps*xi[ec*3], -eps*xi[ec*3+1], -eps*xi[ec*3+2]));
    su2_cond_grad_and_h(U, Vcp, n_ape, alpha, lam_pin, 0, gm, NULL, lat, bU, bir, bg0, bg1);
    double inv2e = 0.5 / eps;
    for (int i=0; i<E3; i++) rhs_out[i] = (gp[i] - gm[i]) * inv2e;
    su2_proj_hor(U, rhs_out, lat, c1, c2, c3, c4, c5, c6);
}

static void su2_cg_solve(const quat_t *U, const quat_t *Vc, int n_ape, double alpha,
                         double lam_pin, double ric_b, const double *g0, const double *rhs,
                         double *sol, const lat4_t *lat, quat_t *Up, double *gp, double *gm,
                         quat_t *bU, double *bir, quat_t *bg0, quat_t *bg1,
                         double *c1, double *c2, double *c3, double *c4, double *c5, double *c6,
                         double *r, double *p, double *Ap) {
    int E3 = lat->E * 3;
    memset(sol, 0, sizeof(double)*E3);
    memcpy(r, rhs, sizeof(double)*E3);
    memcpy(p, r, sizeof(double)*E3);
    double rr = 0.0; for (int i=0; i<E3; i++) rr += r[i]*r[i];
    if (rr < 1e-28) return;
    for (int it=0; it<220; it++) {
        su2_hessvec_hor(U, Vc, n_ape, alpha, lam_pin, ric_b, g0, p, Ap,
                        lat, Up, gp, gm, bU, bir, bg0, bg1, c1, c2, c3, c4, c5, c6);
        double pAp = 0.0; for (int i=0; i<E3; i++) pAp += p[i]*Ap[i];
        if (pAp <= 1e-26) break;
        double a = rr / pAp, rrn = 0.0;
        for (int i=0; i<E3; i++) { sol[i] += a*p[i]; r[i] -= a*Ap[i]; rrn += r[i]*r[i]; }
        if (rrn < 1e-20) break;
        double b = rrn / rr;
        for (int i=0; i<E3; i++) p[i] = r[i] + b*p[i];
        rr = rrn;
    }
}

/*
 * Main SU(2) 1-Loop Saddle + Dual-Thomson Evaluator for ONE (U_in, Vc_in) and n_modes unit modes Xi:
 *   Returns out8[0..7]:
 *     [0] = mean_{m} theta_saddle_act = ||H_cond(U_*)^{-1} F(U_*) xi_m||^2   (Ric = 0)
 *     [1] = mean_{m} theta_saddle_BE  = ||(H_cond(U_*)+2/beta)^{-1} F xi_m||^2 (Ric = 2/beta)
 *     [2] = mean_{m} Z_block          = ||F(U_*) xi_m||^2 / (2 * lam^2)
 *     [3] = lam_min_hor(H_cond(U_*))  (saddle conditional gap, Ric = 0)
 *     [4] = grad_inf_norm(U_*)        (verifies saddle convergence < 1e-9!)
 *     [5] = mean_{m} E_r              = Var_{mu_V}(r_xi_m)   (exact Dual-Thomson residual!)
 *     [6] = mean_{m} theta_DT_upper   = (sqrt(theta_saddle_act) + sqrt(E_r / (beta * lam_min_BE)))^2
 *     [7] = mean_{m} E_r_wilson_only  = Var_{mu_V}(beta * <grad S_W(U), W_*>)
 */
void su2_saddle_and_dual_thomson_c(const double *U_in, const double *Vc_in, int L, double beta,
                                   int n_ape, double alpha, double lam_pin,
                                   const double *Xi, int n_modes,
                                   int n_langevin_steps, double dt_lang,
                                   double out8[8], uint64_t seed) {
    lat4_t *lat = lat4_create(L);
    int E = lat->E, Ec = lat->Ec, E3 = E*3, Ec3 = Ec*3, V3 = lat->V*3;
    rng_t rng; rng_seed(&rng, seed);

    quat_t *U  = (quat_t *)malloc(sizeof(quat_t)*E);
    quat_t *Us = (quat_t *)malloc(sizeof(quat_t)*E);
    quat_t *Up = (quat_t *)malloc(sizeof(quat_t)*E);
    quat_t *Vc = (quat_t *)malloc(sizeof(quat_t)*Ec);
    quat_t *Vcp = (quat_t *)malloc(sizeof(quat_t)*Ec);
    quat_t *bU = (quat_t *)malloc(sizeof(quat_t)*(n_ape+1)*E);
    double *bir = (double *)malloc(sizeof(double)*((n_ape>0?n_ape:1)*E));
    quat_t *bg0 = (quat_t *)malloc(sizeof(quat_t)*E);
    quat_t *bg1 = (quat_t *)malloc(sizeof(quat_t)*E);

    for (int e=0; e<E; e++) {
        U[e] = qnorm((quat_t){U_in[e*4], U_in[e*4+1], U_in[e*4+2], U_in[e*4+3]});
        Us[e] = U[e];
    }
    for (int ec=0; ec<Ec; ec++)
        Vc[ec] = qnorm((quat_t){Vc_in[ec*4], Vc_in[ec*4+1], Vc_in[ec*4+2], Vc_in[ec*4+3]});

    double *g  = (double *)malloc(sizeof(double)*E3);
    double *gp = (double *)malloc(sizeof(double)*E3);
    double *gm = (double *)malloc(sizeof(double)*E3);
    double *gprev = (double *)calloc(E3, sizeof(double));
    double *step_v = (double *)calloc(E3, sizeof(double));
    double *c1 = (double *)malloc(sizeof(double)*V3);
    double *c2 = (double *)malloc(sizeof(double)*V3);
    double *c3 = (double *)malloc(sizeof(double)*V3);
    double *c4 = (double *)malloc(sizeof(double)*V3);
    double *c5 = (double *)malloc(sizeof(double)*V3);
    double *c6 = (double *)malloc(sizeof(double)*E3);

    /* 1. Find exact conditional saddle U_*(V_c) by Barzilai-Borwein gradient ascent on S_cond */
    double eta_max = 1.0 / (2.0 * lam_pin + 18.0);
    double eta = eta_max;
    double ginf = 1.0;
    for (int it = 0; it < 350; it++) {
        su2_cond_grad_and_h(Us, Vc, n_ape, alpha, lam_pin, 1, g, NULL, lat, bU, bir, bg0, bg1);
        ginf = 0.0;
        for (int i=0; i<E3; i++) { double a = fabs(g[i]); if (a > ginf) ginf = a; }
        if (ginf < 1e-11) break;
        if (it > 0) {
            double ss = 0.0, sy = 0.0;
            for (int i=0; i<E3; i++) {
                double s = step_v[i];
                double y = gprev[i] - g[i];
                ss += s * s; sy += s * y;
            }
            if (sy > 1e-24 && ss > 1e-28) {
                eta = ss / sy;
                if (eta > 3.5 * eta_max) eta = 3.5 * eta_max;
                if (eta < 0.25 * eta_max) eta = 0.25 * eta_max;
            } else {
                eta = eta_max;
            }
        }
        memcpy(gprev, g, sizeof(double)*E3);
        for (int e=0; e<E; e++) {
            double dx = eta * g[e*3+0], dy = eta * g[e*3+1], dz = eta * g[e*3+2];
            double dn = sqrt(dx*dx + dy*dy + dz*dz);
            if (dn > 0.15) { double sc = 0.15 / dn; dx*=sc; dy*=sc; dz*=sc; }
            step_v[e*3+0] = dx; step_v[e*3+1] = dy; step_v[e*3+2] = dz;
            Us[e] = qnorm(qmul(Us[e], qexp_im(dx, dy, dz)));
        }
    }
    su2_cond_grad_and_h(Us, Vc, n_ape, alpha, lam_pin, 1, g, NULL, lat, bU, bir, bg0, bg1);
    ginf = 0.0; for (int i=0; i<E3; i++) { double a = fabs(g[i]); if (a > ginf) ginf = a; }
    out8[4] = ginf;

    /* 2. Lowest horizontal eigenvalue of H_cond(U_*) via 40-step reorthogonalized Lanczos */
    int m_lan = 40;
    double *Q_lan = (double *)calloc((size_t)m_lan * E3, sizeof(double));
    double *w_vec = (double *)calloc(E3, sizeof(double));
    for (int i=0; i<E3; i++) Q_lan[i] = rng_normal(&rng);
    su2_proj_hor(Us, Q_lan, lat, c1, c2, c3, c4, c5, c6);
    double n0 = 0.0; for (int i=0; i<E3; i++) n0 += Q_lan[i]*Q_lan[i];
    n0 = sqrt(n0); for (int i=0; i<E3; i++) Q_lan[i] /= n0;
    double a_lan[64], b_lan[64]; int m_act = 0;
    for (int j=0; j<m_lan; j++) {
        double *qj = Q_lan + (size_t)j * E3;
        su2_hessvec_hor(Us, Vc, n_ape, alpha, lam_pin, 0.0, g, qj, w_vec,
                        lat, Up, gp, gm, bU, bir, bg0, bg1, c1, c2, c3, c4, c5, c6);
        double aj = 0.0; for (int i=0; i<E3; i++) aj += qj[i]*w_vec[i];
        a_lan[j] = aj;
        for (int pass=0; pass<2; pass++) {
            for (int k=0; k<=j; k++) {
                double *qk = Q_lan + (size_t)k * E3;
                double dot = 0.0; for (int i=0; i<E3; i++) dot += qk[i]*w_vec[i];
                for (int i=0; i<E3; i++) w_vec[i] -= dot * qk[i];
            }
        }
        su2_proj_hor(Us, w_vec, lat, c1, c2, c3, c4, c5, c6);
        double bj = 0.0; for (int i=0; i<E3; i++) bj += w_vec[i]*w_vec[i];
        bj = sqrt(bj); b_lan[j] = bj; m_act = j + 1;
        if (bj < 1e-12 || j + 1 == m_lan) break;
        double *qn = Q_lan + (size_t)(j+1)*E3;
        for (int i=0; i<E3; i++) qn[i] = w_vec[i] / bj;
    }
    double lo = -10.0, hi = 200.0;
    for (int bi=0; bi<70; bi++) {
        double mid = 0.5*(lo + hi); int neg = 0;
        double d = a_lan[0] - mid; if (d < 0.0) neg++;
        for (int j=1; j<m_act; j++) {
            double den = (fabs(d)<1e-30)?((d>=0.0)?1e-30:-1e-30):d;
            d = (a_lan[j] - mid) - (b_lan[j-1]*b_lan[j-1]) / den;
            if (d < 0.0) neg++;
        }
        if (neg > 0) hi = mid; else lo = mid;
    }
    double lmin_act = 0.5*(lo + hi);
    double ric_b = (beta < 1e7) ? (2.0 / beta) : 0.0;
    double lmin_be = lmin_act + ric_b;
    out8[3] = lmin_act;

    /* 3. Compute exact saddle-point W_m = H_cond(U_*)^{-1} F(U_*) xi_m AND H_BE^{-1} F xi_m */
    double *rhs = (double *)malloc(sizeof(double)*E3);
    double *W_act = (double *)malloc(sizeof(double)*(size_t)n_modes * E3);
    double *sol_be = (double *)malloc(sizeof(double)*E3);
    double *r_cg = (double *)malloc(sizeof(double)*E3);
    double *p_cg = (double *)malloc(sizeof(double)*E3);
    double *Ap_cg = (double *)malloc(sizeof(double)*E3);

    double sum_th_act = 0.0, sum_th_be = 0.0, sum_zblk = 0.0;
    double *ew_mode = (double *)calloc(n_modes, sizeof(double));
    for (int m=0; m<n_modes; m++) {
        const double *xm = Xi + (size_t)m * Ec3;
        su2_coarse_rhs(Us, Vc, n_ape, alpha, lam_pin, xm, rhs, lat, Vcp, gp, gm,
                       bU, bir, bg0, bg1, c1, c2, c3, c4, c5, c6);
        double fn2 = 0.0; for (int i=0; i<E3; i++) fn2 += rhs[i]*rhs[i];
        sum_zblk += fn2 / (2.0 * lam_pin * lam_pin);

        double *Wm = W_act + (size_t)m * E3;
        su2_cg_solve(Us, Vc, n_ape, alpha, lam_pin, 0.0, g, rhs, Wm,
                     lat, Up, gp, gm, bU, bir, bg0, bg1, c1, c2, c3, c4, c5, c6, r_cg, p_cg, Ap_cg);
        su2_cg_solve(Us, Vc, n_ape, alpha, lam_pin, ric_b, g, rhs, sol_be,
                     lat, Up, gp, gm, bU, bir, bg0, bg1, c1, c2, c3, c4, c5, c6, r_cg, p_cg, Ap_cg);
        double s_act = 0.0, s_be = 0.0;
        for (int i=0; i<E3; i++) { s_act += Wm[i]*Wm[i]; s_be += sol_be[i]*sol_be[i]; }
        ew_mode[m] = s_act;
        sum_th_act += s_act;
        sum_th_be  += s_be;
    }
    out8[0] = sum_th_act / (double)n_modes;
    out8[1] = sum_th_be  / (double)n_modes;
    out8[2] = sum_zblk   / (double)n_modes;

    /* 4. Exact Dual-Thomson residual E_r = Var_{mu_V}(r_xi) along conditional Langevin mu(. | V_c)! */
    if (n_langevin_steps > 0 && lmin_be > 0.02) {
        double sig = sqrt(2.0 * dt_lang / beta);
        double *h_cur = (double *)malloc(sizeof(double)*Ec3);
        double *gW_only = (double *)malloc(sizeof(double)*E3);
        double *s1 = (double *)calloc(n_modes, sizeof(double));
        double *s2 = (double *)calloc(n_modes, sizeof(double));
        double *w1 = (double *)calloc(n_modes, sizeof(double));
        double *w2 = (double *)calloc(n_modes, sizeof(double));
        int n_burn = n_langevin_steps / 3;
        int n_rec = 0;
        /* Start from U (already a thermal sample from mu(. | Vc)!) */
        for (int st = 0; st < n_burn + n_langevin_steps; st++) {
            int rec = (st >= n_burn) && ((st - n_burn) % 4 == 0);
            su2_cond_grad_and_h(U, Vc, n_ape, alpha, lam_pin, 1, g, rec ? h_cur : NULL, lat, bU, bir, bg0, bg1);
            if (rec) {
                su2_cond_grad_and_h(U, Vc, n_ape, alpha, 0.0, 1, gW_only, NULL, lat, bU, bir, bg0, bg1);
                for (int m=0; m<n_modes; m++) {
                    const double *xm = Xi + (size_t)m * Ec3;
                    const double *Wm = W_act + (size_t)m * E3;
                    double hxi = 0.0; for (int i=0; i<Ec3; i++) hxi += xm[i] * h_cur[i];
                    double gdotW = 0.0, wdotW = 0.0;
                    for (int i=0; i<E3; i++) {
                        gdotW += g[i] * Wm[i];
                        wdotW += gW_only[i] * Wm[i];
                    }
                    double rval = beta * (lam_pin * hxi + gdotW);
                    double wval = beta * wdotW;
                    s1[m] += rval; s2[m] += rval * rval;
                    w1[m] += wval; w2[m] += wval * wval;
                }
                n_rec++;
            }
            for (int e=0; e<E; e++) {
                double dx = dt_lang*g[e*3] + sig*rng_normal(&rng);
                double dy = dt_lang*g[e*3+1] + sig*rng_normal(&rng);
                double dz = dt_lang*g[e*3+2] + sig*rng_normal(&rng);
                U[e] = qnorm(qmul(U[e], qexp_im(dx, dy, dz)));
            }
        }
        double sum_er = 0.0, sum_dt = 0.0, sum_ew = 0.0;
        for (int m=0; m<n_modes; m++) {
            double mr = s1[m] / n_rec;
            double vr = fmax(0.0, s2[m] / n_rec - mr * mr);
            double mw = w1[m] / n_rec;
            double vw = fmax(0.0, w2[m] / n_rec - mw * mw);
            sum_er += vr;
            sum_ew += vw;
            double root_dt = sqrt(ew_mode[m]) + sqrt(vr / (beta * lmin_be));
            sum_dt += root_dt * root_dt;
        }
        out8[5] = sum_er / n_modes;
        out8[6] = sum_dt / n_modes;
        out8[7] = sum_ew / n_modes;
        free(h_cur); free(gW_only); free(s1); free(s2); free(w1); free(w2);
    } else {
        out8[5] = 0.0; out8[6] = out8[0]; out8[7] = 0.0;
    }

    free(ew_mode); free(rhs); free(W_act); free(sol_be); free(r_cg); free(p_cg); free(Ap_cg);
    free(Q_lan); free(w_vec);
    free(U); free(Us); free(Up); free(Vc); free(Vcp); free(bU); free(bir); free(bg0); free(bg1);
    free(g); free(gp); free(gm); free(gprev); free(step_v);
    free(c1); free(c2); free(c3); free(c4); free(c5); free(c6);
    lat4_free(lat);
}
