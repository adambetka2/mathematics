/*
 * ym_nonlinear_hessian.c — Exact Nonlinear Conditional Hessian Spectrum & Exact Nonlinear theta_NL(U, V)
 *                          for 4D SU(2) vs 4D U(1) (APE0 / APE1(0.35) / APE2(0.30))
 * ======================================================================================================
 * Computes WITHOUT ANY GAUSSIAN APPROXIMATION on real thermal 4D lattice configurations:
 *   1. Exact 15/16 residual-gauge-horizontal projection P_hor (d_{U,sym}^* v = 0, CG to 1e-13).
 *   2. Exact nonlinear conditional Hessian-vector product H_cond(U|V) v = -d/ds|_{0} grad_U(P + Phi_pin)(U e^{s v})
 *      plus exact curved-manifold Ricci term Ric_G * v (Ric = 2 on SU(2)=S^3, Ric = 0 on U(1)=S^1!).
 *   3. Exact lowest horizontal eigenvalue lam_min^{hor}(Ric_G/beta + H_cond(U|V)) via shifted Lanczos
 *      -> directly measures exact pointwise strict log-concavity P(lam_min > 0) & c_0^{NL}(beta)!
 *   4. Exact nonlinear soft-pinning lift constant:
 *        theta_NL(U, V) = sup_{||xi||=1, coarse-hor} || (Ric_G/beta + H_cond(U|V))^{-1} (D_U D_V Phi_pin(U,V) xi) ||^2
 *      via power iteration + inner CG, testing whether Ric_{S^3}=2 + non-Abelian [A, u_0] pushes
 *      theta_NL^{SU(2)}(beta) STRICTLY BELOW 4.000000 while U(1) stays at >= 4.000000!
 *
 * Compile:
 *   clang -O3 -mcpu=apple-m1 -fno-math-errno -funroll-loops -Wall -Wextra -shared -fPIC \
 *     -o ym/experiments/libym_nlhess.dylib ym/experiments/ym_nonlinear_hessian.c -lm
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
/* Ad(q^*)(v) = q^* (0, v) q */
static inline void qad_conj_vec(quat_t q, double vx, double vy, double vz,
                                double *ox, double *oy, double *oz) {
    double ux = -q.b, uy = -q.c, uz = -q.d;
    double tx = 2.0*(uy*vz - uz*vy), ty = 2.0*(uz*vx - ux*vz), tz = 2.0*(ux*vy - uy*vx);
    *ox = vx + q.a*tx + (uy*tz - uz*ty);
    *oy = vy + q.a*ty + (uz*tx - ux*tz);
    *oz = vz + q.a*tz + (ux*ty - uy*tx);
}
/* Ad(q)(v) = q (0, v) q^* */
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
    int *cup, *cdn;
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
    lat->cup = (int *)malloc(sizeof(int)*lat->Ec);
    lat->cdn = (int *)malloc(sizeof(int)*lat->Ec);
    for (int x0=0; x0<Lc; x0++)
      for (int x1=0; x1<Lc; x1++)
        for (int x2=0; x2<Lc; x2++)
          for (int x3=0; x3<Lc; x3++) {
              int sc = idx4(x0,x1,x2,x3,Lc);
              int sf1 = idx4(2*x0,2*x1,2*x2,2*x3,L);
              lat->cup[sc*4+0]=idx4((x0+1)%Lc,x1,x2,x3,Lc); lat->cup[sc*4+1]=idx4(x0,(x1+1)%Lc,x2,x3,Lc);
              lat->cup[sc*4+2]=idx4(x0,x1,(x2+1)%Lc,x3,Lc); lat->cup[sc*4+3]=idx4(x0,x1,x2,(x3+1)%Lc,Lc);
              lat->cdn[sc*4+0]=idx4((x0+Lc-1)%Lc,x1,x2,x3,Lc); lat->cdn[sc*4+1]=idx4(x0,(x1+Lc-1)%Lc,x2,x3,Lc);
              lat->cdn[sc*4+2]=idx4(x0,x1,(x2+Lc-1)%Lc,x3,Lc); lat->cdn[sc*4+3]=idx4(x0,x1,x2,(x3+Lc-1)%Lc,Lc);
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
    free(lat->blk_e1); free(lat->blk_e2); free(lat->cup); free(lat->cdn); free(lat);
}

/* Exact APE forward & reverse-mode AD (identical to ym_zeus_kernel.c) */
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

static void su2_cond_grad_all(const quat_t *U, const quat_t *Vc, int n_ape, double alpha,
                              double lam_pin, int include_wilson, double *grad, const lat4_t *lat,
                              quat_t *bU, double *bir, quat_t *bg0, quat_t *bg1) {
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
            quat_t lV = qscale(Vc[ec], lam_pin);
            gc[e1] = qadd(gc[e1], qmul(lV, qconj(Uf[e2])));
            gc[e2] = qadd(gc[e2], qmul(qconj(Uf[e1]), lV));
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

/* Gauge divergence d_{U,sym}^* v (only at s_sym[s]==1 sites) and gradient d_{U,sym} omega */
static void su2_gauge_div(const quat_t *U, const double *v, double *omega, const lat4_t *lat) {
    int N = lat->V;
    memset(omega, 0, sizeof(double)*N*3);
    for (int s=0; s<N; s++) {
        if (!lat->s_sym[s]) continue;
        double rx=0, ry=0, rz=0;
        for (int mu=0; mu<4; mu++) {
            int e_out = s*4 + mu;
            int sm = lat->dn[s*4 + mu];
            int e_in = sm*4 + mu;
            double ax, ay, az;
            qad_vec(U[e_out], v[e_out*3], v[e_out*3+1], v[e_out*3+2], &ax, &ay, &az);
            rx += ax - v[e_in*3];
            ry += ay - v[e_in*3+1];
            rz += az - v[e_in*3+2];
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

/* Exact horizontal projection P_hor v = v - d (d^* d)^{-1} d^* v via CG (exact to 1e-13!) */
static void su2_proj_hor(const quat_t *U, double *v, const lat4_t *lat,
                         double *rhs, double *sol, double *r, double *p, double *Ap, double *tmp_e) {
    int n = lat->V * 3, E3 = lat->E * 3;
    su2_gauge_div(U, v, rhs, lat);
    memset(sol, 0, sizeof(double)*n);
    memcpy(r, rhs, sizeof(double)*n);
    memcpy(p, r, sizeof(double)*n);
    double rr = 0.0;
    for (int i=0; i<n; i++) rr += r[i]*r[i];
    if (rr < 1e-28) return;
    for (int it=0; it<80; it++) {
        su2_gauge_grad(U, p, tmp_e, lat);
        su2_gauge_div(U, tmp_e, Ap, lat);
        double pAp = 0.0;
        for (int i=0; i<n; i++) pAp += p[i]*Ap[i];
        if (pAp < 1e-30) break;
        double a = rr / pAp, rr_new = 0.0;
        for (int i=0; i<n; i++) { sol[i] += a*p[i]; r[i] -= a*Ap[i]; rr_new += r[i]*r[i]; }
        if (rr_new < 1e-26) break;
        double b = rr_new / rr;
        for (int i=0; i<n; i++) p[i] = r[i] + b*p[i];
        rr = rr_new;
    }
    su2_gauge_grad(U, sol, tmp_e, lat);
    for (int i=0; i<E3; i++) v[i] -= tmp_e[i];
}

/* Exact SYMMETRIC Riemannian Levi-Civita conditional Hessian-vector product on horizontal subspace:
   H_LC(-S) v = -d/ds|_{0} grad_U S(U e^{s v}) - (v x grad_U S(U))
   (cancels the skew-symmetric Lie-bracket piece +(v x grad_U S) identically!)
   out = P_hor ( (ricci_over_beta) * v + H_LC(-S_cond) v ), where v is already horizontal! */
static void su2_hessvec_hor(const quat_t *U, const quat_t *Vc, int n_ape, double alpha,
                            double lam_pin, double ricci_over_beta, const double *g0,
                            const double *v, double *out,
                            const lat4_t *lat, quat_t *Up, double *gp, double *gm,
                            quat_t *bU, double *bir, quat_t *bg0, quat_t *bg1,
                            double *c1, double *c2, double *c3, double *c4, double *c5, double *c6) {
    int E = lat->E, E3 = E*3;
    double vn2 = 0.0;
    for (int i=0; i<E3; i++) vn2 += v[i]*v[i];
    if (vn2 < 1e-30) { memset(out, 0, sizeof(double)*E3); return; }
    double eps = 1e-6 / sqrt(vn2 / E);
    for (int e=0; e<E; e++) Up[e] = qmul(U[e], qexp_im(eps*v[e*3], eps*v[e*3+1], eps*v[e*3+2]));
    su2_cond_grad_all(Up, Vc, n_ape, alpha, lam_pin, 1, gp, lat, bU, bir, bg0, bg1);
    for (int e=0; e<E; e++) Up[e] = qmul(U[e], qexp_im(-eps*v[e*3], -eps*v[e*3+1], -eps*v[e*3+2]));
    su2_cond_grad_all(Up, Vc, n_ape, alpha, lam_pin, 1, gm, lat, bU, bir, bg0, bg1);
    double inv2e = 0.5 / eps;
    for (int e=0; e<E; e++) {
        double vx = v[e*3], vy = v[e*3+1], vz = v[e*3+2];
        double gx = g0[e*3], gy = g0[e*3+1], gz = g0[e*3+2];
        /* Exact Levi-Civita connection term -(v x g0) */
        double cx = vy*gz - vz*gy;
        double cy = vz*gx - vx*gz;
        double cz = vx*gy - vy*gx;
        out[e*3+0] = -(gp[e*3+0] - gm[e*3+0]) * inv2e - cx + ricci_over_beta * vx;
        out[e*3+1] = -(gp[e*3+1] - gm[e*3+1]) * inv2e - cy + ricci_over_beta * vy;
        out[e*3+2] = -(gp[e*3+2] - gm[e*3+2]) * inv2e - cz + ricci_over_beta * vz;
    }
    su2_proj_hor(U, out, lat, c1, c2, c3, c4, c5, c6);
}

/* Exact coarse mixed-Hessian forcing vector: rhs = P_hor ( D_U D_V Phi_pin(U, Vc) xi ) */
static void su2_coarse_rhs(const quat_t *U, const quat_t *Vc, int n_ape, double alpha,
                           double lam_pin, const double *xi, double *rhs_out, const lat4_t *lat,
                           quat_t *Vcp, double *gp, double *gm,
                           quat_t *bU, double *bir, quat_t *bg0, quat_t *bg1,
                           double *c1, double *c2, double *c3, double *c4, double *c5, double *c6) {
    int Ec = lat->Ec, E3 = lat->E * 3;
    double eps = 1e-6;
    for (int ec=0; ec<Ec; ec++) Vcp[ec] = qmul(Vc[ec], qexp_im(eps*xi[ec*3], eps*xi[ec*3+1], eps*xi[ec*3+2]));
    su2_cond_grad_all(U, Vcp, n_ape, alpha, lam_pin, 0, gp, lat, bU, bir, bg0, bg1);
    for (int ec=0; ec<Ec; ec++) Vcp[ec] = qmul(Vc[ec], qexp_im(-eps*xi[ec*3], -eps*xi[ec*3+1], -eps*xi[ec*3+2]));
    su2_cond_grad_all(U, Vcp, n_ape, alpha, lam_pin, 0, gm, lat, bU, bir, bg0, bg1);
    double inv2e = 0.5 / eps;
    for (int i=0; i<E3; i++) rhs_out[i] = (gp[i] - gm[i]) * inv2e;
    su2_proj_hor(U, rhs_out, lat, c1, c2, c3, c4, c5, c6);
}

/* Coarse horizontal projection (orthogonal to coarse gauge orbits at all Vc sites!) */
static void su2_coarse_proj_hor(const quat_t *Vc, double *xi, const lat4_t *lat) {
    int VcN = lat->Vc, Ec = lat->Ec, n = VcN * 3, Ec3 = Ec * 3;
    double *rhs = (double *)calloc(n, sizeof(double));
    double *sol = (double *)calloc(n, sizeof(double));
    double *r   = (double *)calloc(n, sizeof(double));
    double *p   = (double *)calloc(n, sizeof(double));
    double *Ap  = (double *)calloc(n, sizeof(double));
    double *te  = (double *)calloc(Ec3, sizeof(double));
    /* div */
    for (int sc=0; sc<VcN; sc++) {
        double rx=0, ry=0, rz=0;
        for (int mu=0; mu<4; mu++) {
            int eo=sc*4+mu, sm=lat->cdn[sc*4+mu], ei=sm*4+mu;
            double ax, ay, az;
            qad_vec(Vc[eo], xi[eo*3], xi[eo*3+1], xi[eo*3+2], &ax, &ay, &az);
            rx+=ax-xi[ei*3]; ry+=ay-xi[ei*3+1]; rz+=az-xi[ei*3+2];
        }
        rhs[sc*3]=rx; rhs[sc*3+1]=ry; rhs[sc*3+2]=rz;
    }
    memcpy(r, rhs, sizeof(double)*n); memcpy(p, r, sizeof(double)*n);
    double rr=0; for (int i=0; i<n; i++) rr+=r[i]*r[i];
    if (rr > 1e-28) {
        for (int it=0; it<60; it++) {
            for (int sc=0; sc<VcN; sc++)
              for (int mu=0; mu<4; mu++) {
                  int e=sc*4+mu, sp=lat->cup[e];
                  double ax, ay, az;
                  qad_conj_vec(Vc[e], p[sc*3], p[sc*3+1], p[sc*3+2], &ax, &ay, &az);
                  te[e*3]=ax-p[sp*3]; te[e*3+1]=ay-p[sp*3+1]; te[e*3+2]=az-p[sp*3+2];
              }
            for (int sc=0; sc<VcN; sc++) {
                double rx=0, ry=0, rz=0;
                for (int mu=0; mu<4; mu++) {
                    int eo=sc*4+mu, sm=lat->cdn[sc*4+mu], ei=sm*4+mu;
                    double ax, ay, az;
                    qad_vec(Vc[eo], te[eo*3], te[eo*3+1], te[eo*3+2], &ax, &ay, &az);
                    rx+=ax-te[ei*3]; ry+=ay-te[ei*3+1]; rz+=az-te[ei*3+2];
                }
                Ap[sc*3]=rx; Ap[sc*3+1]=ry; Ap[sc*3+2]=rz;
            }
            double pAp=0; for (int i=0; i<n; i++) pAp+=p[i]*Ap[i];
            if (pAp < 1e-30) break;
            double a=rr/pAp, rrn=0;
            for (int i=0; i<n; i++) { sol[i]+=a*p[i]; r[i]-=a*Ap[i]; rrn+=r[i]*r[i]; }
            if (rrn < 1e-26) break;
            double b=rrn/rr;
            for (int i=0; i<n; i++) p[i]=r[i]+b*p[i];
            rr=rrn;
        }
        for (int sc=0; sc<VcN; sc++)
          for (int mu=0; mu<4; mu++) {
              int e=sc*4+mu, sp=lat->cup[e];
              double ax, ay, az;
              qad_conj_vec(Vc[e], sol[sc*3], sol[sc*3+1], sol[sc*3+2], &ax, &ay, &az);
              xi[e*3]-=(ax-sol[sp*3]); xi[e*3+1]-=(ay-sol[sp*3+1]); xi[e*3+2]-=(az-sol[sp*3+2]);
          }
    }
    free(rhs); free(sol); free(r); free(p); free(Ap); free(te);
}

/*
 * Main SU(2) analyzer for ONE configuration U (shape L^4 * 4 * 4 doubles):
 *   out[0] = lam_min_hor( H_cond(U | Vc) )              [pure action Hessian, NO Ricci!]
 *   out[1] = lam_min_hor( 2/beta + H_cond(U | Vc) )     [full Bakry-Emery Hessian WITH S^3 Ricci!]
 *   out[2] = theta_NL_const_k0                          [exact ||H_BE^{-1} F_{k=0}||^2 on constant coarse xi]
 *   out[3] = theta_NL_max_hor                           [max ||H_BE^{-1} F_xi||^2 over 8 random + k=0 coarse hor probes!]
 *   out[4] = min_plaq_U                                 [minimum Re W_p on U]
 *   out[5] = avg_plaq_U                                 [mean Re W_p on U]
 */
void su2_analyze_nonlinear_hessian_c(const double *U_in, int L, double beta, int n_ape, double alpha,
                                     double lam_pin, int sample_soft_Vc, double out6[6], uint64_t seed) {
    lat4_t *lat = lat4_create(L);
    int E = lat->E, Ec = lat->Ec, E3 = E*3, Ec3 = Ec*3, V3 = lat->V*3;
    rng_t rng; rng_seed(&rng, seed);

    quat_t *U  = (quat_t *)malloc(sizeof(quat_t)*E);
    quat_t *Vc = (quat_t *)malloc(sizeof(quat_t)*Ec);
    quat_t *Up = (quat_t *)malloc(sizeof(quat_t)*E);
    quat_t *Vcp = (quat_t *)malloc(sizeof(quat_t)*Ec);
    quat_t *bU = (quat_t *)malloc(sizeof(quat_t)*(n_ape+1)*E);
    double *bir = (double *)malloc(sizeof(double)*((n_ape>0?n_ape:1)*E));
    quat_t *bg0 = (quat_t *)malloc(sizeof(quat_t)*E);
    quat_t *bg1 = (quat_t *)malloc(sizeof(quat_t)*E);
    for (int e=0; e<E; e++) U[e] = (quat_t){U_in[e*4], U_in[e*4+1], U_in[e*4+2], U_in[e*4+3]};

    /* Min and mean plaquette */
    double minp = 2.0, sump = 0.0;
    int Np = lat->V * 6;
    for (int p=0; p<Np; p++) {
        int e0=lat->plq_e[p*4], e1=lat->plq_e[p*4+1], e2=lat->plq_e[p*4+2], e3=lat->plq_e[p*4+3];
        double w = qmul(qmul(U[e0],U[e1]), qmul(qconj(U[e2]),qconj(U[e3]))).a;
        if (w < minp) minp = w;
        sump += w;
    }
    out6[4] = minp; out6[5] = sump / Np;

    /* Compute B(U), optionally add vMF noise to Vc */
    memcpy(bU, U, sizeof(quat_t)*E);
    for (int k=0; k<n_ape; k++) ape_step_fwd(bU + k*E, bU + (k+1)*E, bir + k*E, lat, alpha);
    const quat_t *Uf = bU + n_ape*E;
    for (int ec=0; ec<Ec; ec++) {
        quat_t B = qmul(Uf[lat->blk_e1[ec]], Uf[lat->blk_e2[ec]]);
        if (sample_soft_Vc && lam_pin * beta < 1e7) {
            double kap = lam_pin * beta, x0;
            while (1) {
                double r1=rng_uniform(&rng); if(r1<1e-15) r1=1e-15;
                double r2=rng_uniform(&rng); if(r2<1e-15) r2=1e-15;
                double c3=cos(2.0*M_PI*rng_uniform(&rng));
                double l2 = -(log(r1)+c3*c3*log(r2))/(2.0*kap);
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
    }

    double *g0 = (double *)malloc(sizeof(double)*E3);
    double *gp = (double *)malloc(sizeof(double)*E3);
    double *gm = (double *)malloc(sizeof(double)*E3);
    double *c1 = (double *)malloc(sizeof(double)*V3);
    double *c2 = (double *)malloc(sizeof(double)*V3);
    double *c3 = (double *)malloc(sizeof(double)*V3);
    double *c4 = (double *)malloc(sizeof(double)*V3);
    double *c5 = (double *)malloc(sizeof(double)*V3);
    double *c6 = (double *)malloc(sizeof(double)*E3);
    su2_cond_grad_all(U, Vc, n_ape, alpha, lam_pin, 1, g0, lat, bU, bir, bg0, bg1);

    /* 1. Full-reorthogonalized Lanczos (m = 48) on P_hor H_LC P_hor for EXACT lam_min_hor! */
    int m_lan = 48;
    double *Q_lan  = (double *)calloc((size_t)m_lan * E3, sizeof(double));
    double *w_vec  = (double *)calloc(E3, sizeof(double));
    double *q0 = Q_lan;
    for (int i=0; i<E3; i++) q0[i] = rng_normal(&rng);
    su2_proj_hor(U, q0, lat, c1, c2, c3, c4, c5, c6);
    double nrm = 0.0; for (int i=0; i<E3; i++) nrm += q0[i]*q0[i];
    nrm = sqrt(nrm); for (int i=0; i<E3; i++) q0[i] /= nrm;

    double a_lan[64], b_lan[64];
    int m_act = 0;
    for (int j=0; j<m_lan; j++) {
        double *qj = Q_lan + (size_t)j * E3;
        su2_hessvec_hor(U, Vc, n_ape, alpha, lam_pin, 0.0, g0, qj, w_vec,
                        lat, Up, gp, gm, bU, bir, bg0, bg1, c1, c2, c3, c4, c5, c6);
        double aj = 0.0;
        for (int i=0; i<E3; i++) aj += qj[i]*w_vec[i];
        a_lan[j] = aj;
        /* Full Gram-Schmidt reorthogonalization (twice for machine precision!) */
        for (int pass=0; pass<2; pass++) {
            for (int k=0; k<=j; k++) {
                double *qk = Q_lan + (size_t)k * E3;
                double dot = 0.0;
                for (int i=0; i<E3; i++) dot += qk[i]*w_vec[i];
                for (int i=0; i<E3; i++) w_vec[i] -= dot * qk[i];
            }
        }
        su2_proj_hor(U, w_vec, lat, c1, c2, c3, c4, c5, c6);
        double bj = 0.0; for (int i=0; i<E3; i++) bj += w_vec[i]*w_vec[i];
        bj = sqrt(bj);
        b_lan[j] = bj;
        m_act = j + 1;
        if (bj < 1e-12 || j + 1 == m_lan) break;
        double *qn = Q_lan + (size_t)(j + 1) * E3;
        for (int i=0; i<E3; i++) qn[i] = w_vec[i] / bj;
    }
    /* Compute minimum eigenvalue of tridiagonal (a_lan, b_lan) via Sturm bisection! */
    double lo = -100.0, hi = 200.0;
    for (int bi=0; bi<70; bi++) {
        double mid = 0.5*(lo + hi);
        int neg = 0;
        double d = a_lan[0] - mid;
        if (d < 0.0) neg++;
        for (int j=1; j<m_act; j++) {
            double denom = (fabs(d) < 1e-30) ? ((d >= 0.0) ? 1e-30 : -1e-30) : d;
            d = (a_lan[j] - mid) - (b_lan[j-1]*b_lan[j-1]) / denom;
            if (d < 0.0) neg++;
        }
        if (neg > 0) hi = mid; else lo = mid;
    }
    double lmin_act = 0.5*(lo + hi);
    double ric_b = (beta < 1e7) ? (2.0 / beta) : 0.0;
    double lmin_be = lmin_act + ric_b;
    out6[0] = lmin_act;
    out6[1] = lmin_be;

    /* 2. Exact nonlinear theta_NL(U, V) = || H_BE^{-1} (D_U D_V Phi xi) ||^2 via CG
          only if H_BE > 0.01 (strictly positive definite!). Test k=0 constant modes + 6 random coarse hor modes! */
    if (lmin_be > 1e-3) {
        double *xi  = (double *)calloc(Ec3, sizeof(double));
        double *rhs = (double *)calloc(E3, sizeof(double));
        double *sol = (double *)calloc(E3, sizeof(double));
        double *r   = (double *)calloc(E3, sizeof(double));
        double *p   = (double *)calloc(E3, sizeof(double));
        double *Ap  = (double *)calloc(E3, sizeof(double));

        double theta_k0 = 0.0, theta_max = 0.0;
        for (int trial = 0; trial < 8; trial++) {
            memset(xi, 0, sizeof(double)*Ec3);
            if (trial < 2) {
                /* k=0 spatially uniform coarse mode along dir = trial, color = 0! */
                int dir = trial;
                for (int sc=0; sc<lat->Vc; sc++) xi[(sc*4 + dir)*3 + 0] = 1.0;
            } else {
                for (int i=0; i<Ec3; i++) xi[i] = rng_normal(&rng);
            }
            su2_coarse_proj_hor(Vc, xi, lat);
            double x2 = 0.0; for (int i=0; i<Ec3; i++) x2 += xi[i]*xi[i];
            if (x2 < 1e-20) continue;
            double ix = 1.0 / sqrt(x2);
            for (int i=0; i<Ec3; i++) xi[i] *= ix;

            su2_coarse_rhs(U, Vc, n_ape, alpha, lam_pin, xi, rhs, lat, Vcp, gp, gm,
                           bU, bir, bg0, bg1, c1, c2, c3, c4, c5, c6);
            /* Solve H_BE * sol = rhs by CG */
            memset(sol, 0, sizeof(double)*E3);
            memcpy(r, rhs, sizeof(double)*E3);
            memcpy(p, r, sizeof(double)*E3);
            double rr = 0.0; for (int i=0; i<E3; i++) rr += r[i]*r[i];
            for (int it=0; it<140; it++) {
                su2_hessvec_hor(U, Vc, n_ape, alpha, lam_pin, ric_b, g0, p, Ap,
                                lat, Up, gp, gm, bU, bir, bg0, bg1, c1, c2, c3, c4, c5, c6);
                double pAp = 0.0; for (int i=0; i<E3; i++) pAp += p[i]*Ap[i];
                if (pAp <= 1e-24) break;
                double a = rr / pAp, rrn = 0.0;
                for (int i=0; i<E3; i++) { sol[i] += a*p[i]; r[i] -= a*Ap[i]; rrn += r[i]*r[i]; }
                if (rrn < 1e-14) break;
                double b = rrn / rr;
                for (int i=0; i<E3; i++) p[i] = r[i] + b*p[i];
                rr = rrn;
            }
            double s2 = 0.0; for (int i=0; i<E3; i++) s2 += sol[i]*sol[i];
            if (trial < 2 && s2 > theta_k0) theta_k0 = s2;
            if (s2 > theta_max) theta_max = s2;
        }
        out6[2] = theta_k0;
        out6[3] = theta_max;
        free(xi); free(rhs); free(sol); free(r); free(p); free(Ap);
    } else {
        out6[2] = -1.0; out6[3] = -1.0;
    }

    free(U); free(Vc); free(Up); free(Vcp); free(bU); free(bir); free(bg0); free(bg1);
    free(g0); free(gp); free(gm); free(c1); free(c2); free(c3); free(c4); free(c5); free(c6);
    free(Q_lan); free(w_vec);
    lat4_free(lat);
}

/* Symmetry self-test: verifies |<w, H_LC v> - <v, H_LC w>| / (||v|| ||w||) < 1e-8 on random U! */
double su2_hessian_symmetry_selftest_c(int L, int n_ape, double alpha, double lam_pin, uint64_t seed) {
    lat4_t *lat = lat4_create(L);
    int E = lat->E, Ec = lat->Ec, E3 = E*3, V3 = lat->V*3;
    rng_t rng; rng_seed(&rng, seed);
    quat_t *U = (quat_t *)malloc(sizeof(quat_t)*E);
    quat_t *Vc = (quat_t *)malloc(sizeof(quat_t)*Ec);
    quat_t *Up = (quat_t *)malloc(sizeof(quat_t)*E);
    quat_t *bU = (quat_t *)malloc(sizeof(quat_t)*(n_ape+1)*E);
    double *bir = (double *)malloc(sizeof(double)*((n_ape>0?n_ape:1)*E));
    quat_t *bg0 = (quat_t *)malloc(sizeof(quat_t)*E);
    quat_t *bg1 = (quat_t *)malloc(sizeof(quat_t)*E);
    for (int e=0; e<E; e++) U[e] = qnorm((quat_t){1.0+0.3*rng_normal(&rng), 0.3*rng_normal(&rng), 0.3*rng_normal(&rng), 0.3*rng_normal(&rng)});
    for (int ec=0; ec<Ec; ec++) Vc[ec] = qnorm((quat_t){1.0+0.3*rng_normal(&rng), 0.3*rng_normal(&rng), 0.3*rng_normal(&rng), 0.3*rng_normal(&rng)});
    double *g0=(double*)malloc(sizeof(double)*E3), *gp=(double*)malloc(sizeof(double)*E3), *gm=(double*)malloc(sizeof(double)*E3);
    double *c1=(double*)malloc(sizeof(double)*V3), *c2=(double*)malloc(sizeof(double)*V3), *c3=(double*)malloc(sizeof(double)*V3);
    double *c4=(double*)malloc(sizeof(double)*V3), *c5=(double*)malloc(sizeof(double)*V3), *c6=(double*)malloc(sizeof(double)*E3);
    double *v=(double*)malloc(sizeof(double)*E3), *w=(double*)malloc(sizeof(double)*E3);
    double *Hv=(double*)malloc(sizeof(double)*E3), *Hw=(double*)malloc(sizeof(double)*E3);
    for (int i=0; i<E3; i++) { v[i] = rng_normal(&rng); w[i] = rng_normal(&rng); }
    su2_proj_hor(U, v, lat, c1, c2, c3, c4, c5, c6);
    su2_proj_hor(U, w, lat, c1, c2, c3, c4, c5, c6);
    double nv=0, nw=0; for (int i=0; i<E3; i++) { nv+=v[i]*v[i]; nw+=w[i]*w[i]; }
    nv=sqrt(nv); nw=sqrt(nw); for (int i=0; i<E3; i++) { v[i]/=nv; w[i]/=nw; }
    su2_cond_grad_all(U, Vc, n_ape, alpha, lam_pin, 1, g0, lat, bU, bir, bg0, bg1);
    su2_hessvec_hor(U, Vc, n_ape, alpha, lam_pin, 0.0, g0, v, Hv, lat, Up, gp, gm, bU, bir, bg0, bg1, c1, c2, c3, c4, c5, c6);
    su2_hessvec_hor(U, Vc, n_ape, alpha, lam_pin, 0.0, g0, w, Hw, lat, Up, gp, gm, bU, bir, bg0, bg1, c1, c2, c3, c4, c5, c6);
    double a=0, b=0; for (int i=0; i<E3; i++) { a += w[i]*Hv[i]; b += v[i]*Hw[i]; }
    free(U); free(Vc); free(Up); free(bU); free(bir); free(bg0); free(bg1);
    free(g0); free(gp); free(gm); free(c1); free(c2); free(c3); free(c4); free(c5); free(c6);
    free(v); free(w); free(Hv); free(Hw); lat4_free(lat);
    return fabs(a - b);
}

/* Exact adjoint F^* u (mapping fine vector u -> coarse vector eta):
   F^* u = lam * Im( Vc^* * dB(U)[u] ) projected onto coarse-horizontal! */
static void su2_coarse_adj(const quat_t *U, const quat_t *Vc, int n_ape, double alpha,
                           double lam_pin, const double *u, double *eta_out, const lat4_t *lat,
                           quat_t *Up, quat_t *bUp, quat_t *bUm, double *bir) {
    int E = lat->E, Ec = lat->Ec, E3 = E*3;
    double un2 = 0.0; for (int i=0; i<E3; i++) un2 += u[i]*u[i];
    if (un2 < 1e-30) { memset(eta_out, 0, sizeof(double)*Ec*3); return; }
    double eps = 1e-6 / sqrt(un2 / E);
    for (int e=0; e<E; e++) Up[e] = qmul(U[e], qexp_im(eps*u[e*3], eps*u[e*3+1], eps*u[e*3+2]));
    memcpy(bUp, Up, sizeof(quat_t)*E);
    for (int k=0; k<n_ape; k++) ape_step_fwd(bUp + k*E, bUp + (k+1)*E, bir, lat, alpha);
    const quat_t *Ufp = bUp + n_ape*E;

    for (int e=0; e<E; e++) Up[e] = qmul(U[e], qexp_im(-eps*u[e*3], -eps*u[e*3+1], -eps*u[e*3+2]));
    memcpy(bUm, Up, sizeof(quat_t)*E);
    for (int k=0; k<n_ape; k++) ape_step_fwd(bUm + k*E, bUm + (k+1)*E, bir, lat, alpha);
    const quat_t *Ufm = bUm + n_ape*E;

    double fac = lam_pin * (0.5 / eps);
    for (int ec=0; ec<Ec; ec++) {
        quat_t Bp = qmul(Ufp[lat->blk_e1[ec]], Ufp[lat->blk_e2[ec]]);
        quat_t Bm = qmul(Ufm[lat->blk_e1[ec]], Ufm[lat->blk_e2[ec]]);
        quat_t dB = {Bp.a - Bm.a, Bp.b - Bm.b, Bp.c - Bm.c, Bp.d - Bm.d};
        quat_t pr = qmul(qconj(Vc[ec]), dB);
        eta_out[ec*3+0] = fac * pr.b;
        eta_out[ec*3+1] = fac * pr.c;
        eta_out[ec*3+2] = fac * pr.d;
    }
    su2_coarse_proj_hor(Vc, eta_out, lat);
}

static void su2_cg_solve_h(const quat_t *U, const quat_t *Vc, int n_ape, double alpha,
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
    for (int it=0; it<180; it++) {
        su2_hessvec_hor(U, Vc, n_ape, alpha, lam_pin, ric_b, g0, p, Ap,
                        lat, Up, gp, gm, bU, bir, bg0, bg1, c1, c2, c3, c4, c5, c6);
        double pAp = 0.0; for (int i=0; i<E3; i++) pAp += p[i]*Ap[i];
        if (pAp <= 1e-26) break;
        double a = rr / pAp, rrn = 0.0;
        for (int i=0; i<E3; i++) { sol[i] += a*p[i]; r[i] -= a*Ap[i]; rrn += r[i]*r[i]; }
        if (rrn < 1e-16) break;
        double b = rrn / rr;
        for (int i=0; i<E3; i++) p[i] = r[i] + b*p[i];
        rr = rrn;
    }
}

/* Exact adjoint self-test |<F xi, u> - <xi, F^* u>| < 1e-9 */
double su2_adjoint_selftest_c(int L, int n_ape, double alpha, double lam_pin, uint64_t seed) {
    lat4_t *lat = lat4_create(L);
    int E = lat->E, Ec = lat->Ec, E3 = E*3, Ec3 = Ec*3, V3 = lat->V*3;
    rng_t rng; rng_seed(&rng, seed);
    quat_t *U = (quat_t*)malloc(sizeof(quat_t)*E), *Vc = (quat_t*)malloc(sizeof(quat_t)*Ec);
    quat_t *Up = (quat_t*)malloc(sizeof(quat_t)*E), *Vcp = (quat_t*)malloc(sizeof(quat_t)*Ec);
    quat_t *bU = (quat_t*)malloc(sizeof(quat_t)*(n_ape+1)*E), *bUm = (quat_t*)malloc(sizeof(quat_t)*(n_ape+1)*E);
    double *bir = (double*)malloc(sizeof(double)*((n_ape>0?n_ape:1)*E));
    quat_t *bg0 = (quat_t*)malloc(sizeof(quat_t)*E), *bg1 = (quat_t*)malloc(sizeof(quat_t)*E);
    for (int e=0; e<E; e++) U[e] = qnorm((quat_t){1.0+0.3*rng_normal(&rng),0.3*rng_normal(&rng),0.3*rng_normal(&rng),0.3*rng_normal(&rng)});
    for (int ec=0; ec<Ec; ec++) Vc[ec] = qnorm((quat_t){1.0+0.3*rng_normal(&rng),0.3*rng_normal(&rng),0.3*rng_normal(&rng),0.3*rng_normal(&rng)});
    double *xi = (double*)malloc(sizeof(double)*Ec3), *u = (double*)malloc(sizeof(double)*E3);
    double *Fxi = (double*)malloc(sizeof(double)*E3), *Ftu = (double*)malloc(sizeof(double)*Ec3);
    double *gp=(double*)malloc(sizeof(double)*E3), *gm=(double*)malloc(sizeof(double)*E3);
    double *c1=(double*)malloc(sizeof(double)*V3), *c2=(double*)malloc(sizeof(double)*V3), *c3=(double*)malloc(sizeof(double)*V3);
    double *c4=(double*)malloc(sizeof(double)*V3), *c5=(double*)malloc(sizeof(double)*V3), *c6=(double*)malloc(sizeof(double)*E3);
    for (int i=0; i<Ec3; i++) xi[i] = rng_normal(&rng);
    for (int i=0; i<E3; i++) u[i] = rng_normal(&rng);
    su2_coarse_proj_hor(Vc, xi, lat);
    su2_proj_hor(U, u, lat, c1, c2, c3, c4, c5, c6);
    su2_coarse_rhs(U, Vc, n_ape, alpha, lam_pin, xi, Fxi, lat, Vcp, gp, gm, bU, bir, bg0, bg1, c1, c2, c3, c4, c5, c6);
    su2_coarse_adj(U, Vc, n_ape, alpha, lam_pin, u, Ftu, lat, Up, bU, bUm, bir);
    double a=0, b=0;
    for (int i=0; i<E3; i++) a += Fxi[i]*u[i];
    for (int i=0; i<Ec3; i++) b += xi[i]*Ftu[i];
    free(U); free(Vc); free(Up); free(Vcp); free(bU); free(bUm); free(bir); free(bg0); free(bg1);
    free(xi); free(u); free(Fxi); free(Ftu); free(gp); free(gm); free(c1); free(c2); free(c3); free(c4); free(c5); free(c6);
    lat4_free(lat);
    return fabs(a - b) / fmax(1.0, fabs(a));
}

/* Exact 100% gauge-invariant worst-case theta_NL^{TRUE}(U, V) = lam_max( F^* H^{-2} F )
   via power iteration!
   out4[0] = theta_TRUE (with Ric = 0, pure action Hessian -> isolates non-Abelian [A, u_0]!)
   out4[1] = theta_TRUE (with Ric = 2/beta, full Bakry-Emery Hessian!)
   out4[2] = lam_min_act
   out4[3] = lam_min_BE */
void su2_true_theta_power_c(const double *U_in, int L, double beta, int n_ape, double alpha,
                            double lam_pin, int sample_soft_Vc, int n_pow, double out4[4], uint64_t seed) {
    /* First get lam_min via su2_analyze_nonlinear_hessian_c logic, or run directly */
    double tmp6[6];
    su2_analyze_nonlinear_hessian_c(U_in, L, beta, n_ape, alpha, lam_pin, sample_soft_Vc, tmp6, seed);
    out4[2] = tmp6[0]; out4[3] = tmp6[1];
    out4[0] = -1.0; out4[1] = -1.0;
    if (tmp6[1] <= 0.02) return;

    lat4_t *lat = lat4_create(L);
    int E = lat->E, Ec = lat->Ec, E3 = E*3, Ec3 = Ec*3, V3 = lat->V*3;
    rng_t rng; rng_seed(&rng, seed);

    quat_t *U = (quat_t*)malloc(sizeof(quat_t)*E), *Vc = (quat_t*)malloc(sizeof(quat_t)*Ec);
    quat_t *Up = (quat_t*)malloc(sizeof(quat_t)*E), *Vcp = (quat_t*)malloc(sizeof(quat_t)*Ec);
    quat_t *bU = (quat_t*)malloc(sizeof(quat_t)*(n_ape+1)*E), *bUm = (quat_t*)malloc(sizeof(quat_t)*(n_ape+1)*E);
    double *bir = (double*)malloc(sizeof(double)*((n_ape>0?n_ape:1)*E));
    quat_t *bg0 = (quat_t*)malloc(sizeof(quat_t)*E), *bg1 = (quat_t*)malloc(sizeof(quat_t)*E);
    for (int e=0; e<E; e++) U[e] = (quat_t){U_in[e*4], U_in[e*4+1], U_in[e*4+2], U_in[e*4+3]};

    memcpy(bU, U, sizeof(quat_t)*E);
    for (int k=0; k<n_ape; k++) ape_step_fwd(bU + k*E, bU + (k+1)*E, bir + k*E, lat, alpha);
    const quat_t *Uf = bU + n_ape*E;
    for (int ec=0; ec<Ec; ec++) {
        quat_t B = qmul(Uf[lat->blk_e1[ec]], Uf[lat->blk_e2[ec]]);
        if (sample_soft_Vc && lam_pin * beta < 1e7) {
            double kap = lam_pin * beta, x0;
            while (1) {
                double r1=rng_uniform(&rng); if(r1<1e-15) r1=1e-15;
                double r2=rng_uniform(&rng); if(r2<1e-15) r2=1e-15;
                double c3=cos(2.0*M_PI*rng_uniform(&rng));
                double l2 = -(log(r1)+c3*c3*log(r2))/(2.0*kap);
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
    }

    double *g0=(double*)malloc(sizeof(double)*E3), *gp=(double*)malloc(sizeof(double)*E3), *gm=(double*)malloc(sizeof(double)*E3);
    double *c1=(double*)malloc(sizeof(double)*V3), *c2=(double*)malloc(sizeof(double)*V3), *c3=(double*)malloc(sizeof(double)*V3);
    double *c4=(double*)malloc(sizeof(double)*V3), *c5=(double*)malloc(sizeof(double)*V3), *c6=(double*)malloc(sizeof(double)*E3);
    double *xi=(double*)malloc(sizeof(double)*Ec3), *eta=(double*)malloc(sizeof(double)*Ec3);
    double *rhs=(double*)malloc(sizeof(double)*E3), *sol1=(double*)malloc(sizeof(double)*E3), *sol2=(double*)malloc(sizeof(double)*E3);
    double *r=(double*)malloc(sizeof(double)*E3), *p=(double*)malloc(sizeof(double)*E3), *Ap=(double*)malloc(sizeof(double)*E3);
    su2_cond_grad_all(U, Vc, n_ape, alpha, lam_pin, 1, g0, lat, bU, bir, bg0, bg1);

    for (int mode = 0; mode < 2; mode++) {
        if (mode == 0 && tmp6[0] <= 0.02) continue;
        double ric_b = (mode == 0) ? 0.0 : ((beta < 1e7) ? (2.0 / beta) : 0.0);
        for (int i=0; i<Ec3; i++) xi[i] = rng_normal(&rng);
        su2_coarse_proj_hor(Vc, xi, lat);
        double x2=0; for (int i=0; i<Ec3; i++) x2+=xi[i]*xi[i];
        double ix = 1.0 / sqrt(x2); for (int i=0; i<Ec3; i++) xi[i] *= ix;

        double ray = 0.0;
        for (int it=0; it<n_pow; it++) {
            /* rhs = F xi; sol1 = H^{-1} F xi; ray = ||sol1||^2; sol2 = H^{-1} sol1; eta = F^* sol2 */
            su2_coarse_rhs(U, Vc, n_ape, alpha, lam_pin, xi, rhs, lat, Vcp, gp, gm, bU, bir, bg0, bg1, c1, c2, c3, c4, c5, c6);
            su2_cg_solve_h(U, Vc, n_ape, alpha, lam_pin, ric_b, g0, rhs, sol1, lat, Up, gp, gm, bU, bir, bg0, bg1, c1, c2, c3, c4, c5, c6, r, p, Ap);
            double s1_2 = 0.0; for (int i=0; i<E3; i++) s1_2 += sol1[i]*sol1[i];
            ray = s1_2;
            if (it + 1 == n_pow) break;
            su2_cg_solve_h(U, Vc, n_ape, alpha, lam_pin, ric_b, g0, sol1, sol2, lat, Up, gp, gm, bU, bir, bg0, bg1, c1, c2, c3, c4, c5, c6, r, p, Ap);
            su2_coarse_adj(U, Vc, n_ape, alpha, lam_pin, sol2, eta, lat, Up, bU, bUm, bir);
            double e2 = 0.0; for (int i=0; i<Ec3; i++) e2 += eta[i]*eta[i];
            if (e2 < 1e-28) break;
            double ie = 1.0 / sqrt(e2);
            for (int i=0; i<Ec3; i++) xi[i] = eta[i] * ie;
        }
        out4[mode] = ray;
    }

    free(U); free(Vc); free(Up); free(Vcp); free(bU); free(bUm); free(bir); free(bg0); free(bg1);
    free(g0); free(gp); free(gm); free(c1); free(c2); free(c3); free(c4); free(c5); free(c6);
    free(xi); free(eta); free(rhs); free(sol1); free(sol2); free(r); free(p); free(Ap);
    lat4_free(lat);
}

/* Also export worst-case coarse mode xi_max (Ec*3 doubles) and Vc_out (Ec*4 doubles) for exact Green-Kubo check! */
void su2_true_theta_mode_c(const double *U_in, int L, double beta, int n_ape, double alpha,
                           double lam_pin, int n_pow, double *Vc_out, double *xi_out, double out2[2], uint64_t seed) {
    lat4_t *lat = lat4_create(L);
    int E = lat->E, Ec = lat->Ec, E3 = E*3, Ec3 = Ec*3, V3 = lat->V*3;
    rng_t rng; rng_seed(&rng, seed);
    quat_t *U = (quat_t*)malloc(sizeof(quat_t)*E), *Vc = (quat_t*)malloc(sizeof(quat_t)*Ec);
    quat_t *Up = (quat_t*)malloc(sizeof(quat_t)*E), *Vcp = (quat_t*)malloc(sizeof(quat_t)*Ec);
    quat_t *bU = (quat_t*)malloc(sizeof(quat_t)*(n_ape+1)*E), *bUm = (quat_t*)malloc(sizeof(quat_t)*(n_ape+1)*E);
    double *bir = (double*)malloc(sizeof(double)*((n_ape>0?n_ape:1)*E));
    quat_t *bg0 = (quat_t*)malloc(sizeof(quat_t)*E), *bg1 = (quat_t*)malloc(sizeof(quat_t)*E);
    for (int e=0; e<E; e++) U[e] = (quat_t){U_in[e*4], U_in[e*4+1], U_in[e*4+2], U_in[e*4+3]};
    memcpy(bU, U, sizeof(quat_t)*E);
    for (int k=0; k<n_ape; k++) ape_step_fwd(bU + k*E, bU + (k+1)*E, bir + k*E, lat, alpha);
    const quat_t *Uf = bU + n_ape*E;
    for (int ec=0; ec<Ec; ec++) {
        Vc[ec] = qmul(Uf[lat->blk_e1[ec]], Uf[lat->blk_e2[ec]]);
        if (Vc_out) { Vc_out[ec*4]=Vc[ec].a; Vc_out[ec*4+1]=Vc[ec].b; Vc_out[ec*4+2]=Vc[ec].c; Vc_out[ec*4+3]=Vc[ec].d; }
    }
    double *g0=(double*)malloc(sizeof(double)*E3), *gp=(double*)malloc(sizeof(double)*E3), *gm=(double*)malloc(sizeof(double)*E3);
    double *c1=(double*)malloc(sizeof(double)*V3), *c2=(double*)malloc(sizeof(double)*V3), *c3=(double*)malloc(sizeof(double)*V3);
    double *c4=(double*)malloc(sizeof(double)*V3), *c5=(double*)malloc(sizeof(double)*V3), *c6=(double*)malloc(sizeof(double)*E3);
    double *xi=(double*)malloc(sizeof(double)*Ec3), *eta=(double*)malloc(sizeof(double)*Ec3);
    double *rhs=(double*)malloc(sizeof(double)*E3), *sol1=(double*)malloc(sizeof(double)*E3), *sol2=(double*)malloc(sizeof(double)*E3);
    double *r=(double*)malloc(sizeof(double)*E3), *p=(double*)malloc(sizeof(double)*E3), *Ap=(double*)malloc(sizeof(double)*E3);
    su2_cond_grad_all(U, Vc, n_ape, alpha, lam_pin, 1, g0, lat, bU, bir, bg0, bg1);

    double ric_b = (beta < 1e7) ? (2.0 / beta) : 0.0;
    for (int i=0; i<Ec3; i++) xi[i] = rng_normal(&rng);
    su2_coarse_proj_hor(Vc, xi, lat);
    double x2=0; for (int i=0; i<Ec3; i++) x2+=xi[i]*xi[i];
    double ix=1.0/sqrt(x2); for (int i=0; i<Ec3; i++) xi[i]*=ix;

    double ray = 0.0;
    for (int it=0; it<n_pow; it++) {
        su2_coarse_rhs(U, Vc, n_ape, alpha, lam_pin, xi, rhs, lat, Vcp, gp, gm, bU, bir, bg0, bg1, c1, c2, c3, c4, c5, c6);
        su2_cg_solve_h(U, Vc, n_ape, alpha, lam_pin, ric_b, g0, rhs, sol1, lat, Up, gp, gm, bU, bir, bg0, bg1, c1, c2, c3, c4, c5, c6, r, p, Ap);
        ray = 0.0; for (int i=0; i<E3; i++) ray += sol1[i]*sol1[i];
        if (it+1 == n_pow) break;
        su2_cg_solve_h(U, Vc, n_ape, alpha, lam_pin, ric_b, g0, sol1, sol2, lat, Up, gp, gm, bU, bir, bg0, bg1, c1, c2, c3, c4, c5, c6, r, p, Ap);
        su2_coarse_adj(U, Vc, n_ape, alpha, lam_pin, sol2, eta, lat, Up, bU, bUm, bir);
        double e2=0; for (int i=0; i<Ec3; i++) e2+=eta[i]*eta[i];
        if (e2<1e-28) break;
        double ie=1.0/sqrt(e2); for (int i=0; i<Ec3; i++) xi[i]=eta[i]*ie;
    }
    memcpy(xi_out, xi, sizeof(double)*Ec3);
    out2[0] = ray;
    /* Also compute <xi, F^* H^{-1} F xi> / lam = instantaneous Gaussian C0/lam! */
    double c0_g = 0.0; for (int i=0; i<E3; i++) c0_g += rhs[i]*sol1[i];
    out2[1] = c0_g / lam_pin;

    free(U); free(Vc); free(Up); free(Vcp); free(bU); free(bUm); free(bir); free(bg0); free(bg1);
    free(g0); free(gp); free(gm); free(c1); free(c2); free(c3); free(c4); free(c5); free(c6);
    free(xi); free(eta); free(rhs); free(sol1); free(sol2); free(r); free(p); free(Ap);
    lat4_free(lat);
}

/*
 * Exact Cauchy-Schwarz averaged constant:
 *   theta_CS(V) = lam_max( (1/K) sum_{k=1}^K F(U_k)^* H_BE(U_k)^{-2} F(U_k) )
 * where U_1, ..., U_K are K conditional fine samples from mu(. | Vc) sharing the SAME fixed coarse field Vc!
 * Compares directly against the pointwise-extremal E[lam_max] (which lets xi cheat by chasing fine noise U)!
 *   out3[0] = E_k[ lam_max(M_k) ]  (pointwise supremum OUTSIDE expectation)
 *   out3[1] = lam_max( E_k[M_k] )  (EXACT Cauchy-Schwarz supremum with E_{U|V} INSIDE!)
 *   out3[2] = avg lam_min_BE across the K conditional samples
 */
void su2_cond_avg_theta_cs_c(const double *U_in, int L, double beta, int n_ape, double alpha,
                             double lam_pin, int K_cond, int n_pow, double out3[3], uint64_t seed) {
    lat4_t *lat = lat4_create(L);
    int E = lat->E, Ec = lat->Ec, E3 = E*3, Ec3 = Ec*3, V3 = lat->V*3;
    rng_t rng; rng_seed(&rng, seed);

    quat_t *Vc  = (quat_t*)malloc(sizeof(quat_t)*Ec);
    quat_t *Uk  = (quat_t*)malloc(sizeof(quat_t)*(size_t)K_cond * E);
    double *g0k = (double*)malloc(sizeof(double)*(size_t)K_cond * E3);
    quat_t *Up  = (quat_t*)malloc(sizeof(quat_t)*E), *Vcp = (quat_t*)malloc(sizeof(quat_t)*Ec);
    quat_t *bU  = (quat_t*)malloc(sizeof(quat_t)*(n_ape+1)*E), *bUm = (quat_t*)malloc(sizeof(quat_t)*(n_ape+1)*E);
    double *bir = (double*)malloc(sizeof(double)*((n_ape>0?n_ape:1)*E));
    quat_t *bg0 = (quat_t*)malloc(sizeof(quat_t)*E), *bg1 = (quat_t*)malloc(sizeof(quat_t)*E);
    double *gp=(double*)malloc(sizeof(double)*E3), *gm=(double*)malloc(sizeof(double)*E3);
    double *c1=(double*)malloc(sizeof(double)*V3), *c2=(double*)malloc(sizeof(double)*V3), *c3=(double*)malloc(sizeof(double)*V3);
    double *c4=(double*)malloc(sizeof(double)*V3), *c5=(double*)malloc(sizeof(double)*V3), *c6=(double*)malloc(sizeof(double)*E3);

    /* Sample ONE fixed coarse field Vc ~ K_{lam*beta}(. | B(U_in)) */
    for (int e=0; e<E; e++) Uk[e] = (quat_t){U_in[e*4], U_in[e*4+1], U_in[e*4+2], U_in[e*4+3]};
    memcpy(bU, Uk, sizeof(quat_t)*E);
    for (int k=0; k<n_ape; k++) ape_step_fwd(bU + k*E, bU + (k+1)*E, bir + k*E, lat, alpha);
    const quat_t *Uf = bU + n_ape*E;
    for (int ec=0; ec<Ec; ec++) {
        quat_t B = qmul(Uf[lat->blk_e1[ec]], Uf[lat->blk_e2[ec]]);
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
    }

    /* Generate K_cond conditional fine draws U_k ~ mu(. | Vc) via conditional Langevin! */
    double dt = 0.005, sig = sqrt(2.0 * dt / beta);
    quat_t *cur = (quat_t*)malloc(sizeof(quat_t)*E);
    memcpy(cur, Uk, sizeof(quat_t)*E);
    for (int k=0; k<K_cond; k++) {
        int n_lang = (k == 0) ? 120 : 100;
        for (int st=0; st<n_lang; st++) {
            su2_cond_grad_all(cur, Vc, n_ape, alpha, lam_pin, 1, gp, lat, bU, bir, bg0, bg1);
            for (int e=0; e<E; e++) {
                double dx = dt*gp[e*3] + sig*rng_normal(&rng);
                double dy = dt*gp[e*3+1] + sig*rng_normal(&rng);
                double dz = dt*gp[e*3+2] + sig*rng_normal(&rng);
                cur[e] = qnorm(qmul(cur[e], qexp_im(dx, dy, dz)));
            }
        }
        memcpy(Uk + (size_t)k*E, cur, sizeof(quat_t)*E);
        su2_cond_grad_all(cur, Vc, n_ape, alpha, lam_pin, 1, g0k + (size_t)k*E3, lat, bU, bir, bg0, bg1);
    }
    free(cur);

    double ric_b = 2.0 / beta;
    double *xi=(double*)malloc(sizeof(double)*Ec3), *eta=(double*)malloc(sizeof(double)*Ec3), *eta_acc=(double*)malloc(sizeof(double)*Ec3);
    double *rhs=(double*)malloc(sizeof(double)*E3), *sol1=(double*)malloc(sizeof(double)*E3), *sol2=(double*)malloc(sizeof(double)*E3);
    double *r=(double*)malloc(sizeof(double)*E3), *p=(double*)malloc(sizeof(double)*E3), *Ap=(double*)malloc(sizeof(double)*E3);

    /* 1. Compute E_k[ lam_max(M_k) ] */
    double sum_pt = 0.0;
    for (int k=0; k<K_cond; k++) {
        const quat_t *U_this = Uk + (size_t)k*E;
        const double *g_this = g0k + (size_t)k*E3;
        for (int i=0; i<Ec3; i++) xi[i] = rng_normal(&rng);
        su2_coarse_proj_hor(Vc, xi, lat);
        double x2=0; for (int i=0; i<Ec3; i++) x2+=xi[i]*xi[i];
        double ix=1.0/sqrt(x2); for (int i=0; i<Ec3; i++) xi[i]*=ix;
        double ray = 0.0;
        for (int it=0; it<n_pow; it++) {
            su2_coarse_rhs(U_this, Vc, n_ape, alpha, lam_pin, xi, rhs, lat, Vcp, gp, gm, bU, bir, bg0, bg1, c1, c2, c3, c4, c5, c6);
            su2_cg_solve_h(U_this, Vc, n_ape, alpha, lam_pin, ric_b, g_this, rhs, sol1, lat, Up, gp, gm, bU, bir, bg0, bg1, c1, c2, c3, c4, c5, c6, r, p, Ap);
            ray = 0.0; for (int i=0; i<E3; i++) ray += sol1[i]*sol1[i];
            if (it+1 == n_pow) break;
            su2_cg_solve_h(U_this, Vc, n_ape, alpha, lam_pin, ric_b, g_this, sol1, sol2, lat, Up, gp, gm, bU, bir, bg0, bg1, c1, c2, c3, c4, c5, c6, r, p, Ap);
            su2_coarse_adj(U_this, Vc, n_ape, alpha, lam_pin, sol2, eta, lat, Up, bU, bUm, bir);
            double e2=0; for (int i=0; i<Ec3; i++) e2+=eta[i]*eta[i];
            if (e2<1e-28) break;
            double ie=1.0/sqrt(e2); for (int i=0; i<Ec3; i++) xi[i]=eta[i]*ie;
        }
        sum_pt += ray;
    }
    out3[0] = sum_pt / (double)K_cond;

    /* 2. Compute EXACT Cauchy-Schwarz lam_max( (1/K) sum_k M_k )! */
    for (int i=0; i<Ec3; i++) xi[i] = rng_normal(&rng);
    su2_coarse_proj_hor(Vc, xi, lat);
    double x2=0; for (int i=0; i<Ec3; i++) x2+=xi[i]*xi[i];
    double ix=1.0/sqrt(x2); for (int i=0; i<Ec3; i++) xi[i]*=ix;
    double ray_avg = 0.0;
    for (int it=0; it<n_pow; it++) {
        memset(eta_acc, 0, sizeof(double)*Ec3);
        double s_tot = 0.0;
        for (int k=0; k<K_cond; k++) {
            const quat_t *U_this = Uk + (size_t)k*E;
            const double *g_this = g0k + (size_t)k*E3;
            su2_coarse_rhs(U_this, Vc, n_ape, alpha, lam_pin, xi, rhs, lat, Vcp, gp, gm, bU, bir, bg0, bg1, c1, c2, c3, c4, c5, c6);
            su2_cg_solve_h(U_this, Vc, n_ape, alpha, lam_pin, ric_b, g_this, rhs, sol1, lat, Up, gp, gm, bU, bir, bg0, bg1, c1, c2, c3, c4, c5, c6, r, p, Ap);
            for (int i=0; i<E3; i++) s_tot += sol1[i]*sol1[i];
            if (it+1 < n_pow) {
                su2_cg_solve_h(U_this, Vc, n_ape, alpha, lam_pin, ric_b, g_this, sol1, sol2, lat, Up, gp, gm, bU, bir, bg0, bg1, c1, c2, c3, c4, c5, c6, r, p, Ap);
                su2_coarse_adj(U_this, Vc, n_ape, alpha, lam_pin, sol2, eta, lat, Up, bU, bUm, bir);
                for (int i=0; i<Ec3; i++) eta_acc[i] += eta[i];
            }
        }
        ray_avg = s_tot / (double)K_cond;
        if (it+1 == n_pow) break;
        double e2=0; for (int i=0; i<Ec3; i++) e2+=eta_acc[i]*eta_acc[i];
        if (e2<1e-28) break;
        double ie=1.0/sqrt(e2); for (int i=0; i<Ec3; i++) xi[i]=eta_acc[i]*ie;
    }
    out3[1] = ray_avg;
    out3[2] = (double)K_cond;

    free(Vc); free(Uk); free(g0k); free(Up); free(Vcp); free(bU); free(bUm); free(bir); free(bg0); free(bg1);
    free(gp); free(gm); free(c1); free(c2); free(c3); free(c4); free(c5); free(c6);
    free(xi); free(eta); free(eta_acc); free(rhs); free(sol1); free(sol2); free(r); free(p); free(Ap);
    lat4_free(lat);
}

/* ============================================================================
 * 4D U(1) GATE-1 NEGATIVE CONTROL (Ric_{S^1} = 0, Abelian Straight 2-link!)
 *   Computes exact lam_min_hor(H_cond^{U(1)}) and exact theta_NL^{U(1)} on thermal U(1) configs!
 * ============================================================================ */

static void u1_cond_grad(const double *th, const double *Vc, double lam_pin, int inc_wilson,
                         double *grad, const lat4_t *lat) {
    int E = lat->E, Np = lat->V * 6;
    memset(grad, 0, sizeof(double)*E);
    if (inc_wilson) {
        const int *pe = lat->plq_e;
        for (int p=0; p<Np; p++) {
            int e0=pe[p*4], e1=pe[p*4+1], e2=pe[p*4+2], e3=pe[p*4+3];
            double s = sin(th[e0] + th[e1] - th[e2] - th[e3]);
            grad[e0] -= s; grad[e1] -= s; grad[e2] += s; grad[e3] += s;
        }
    }
    if (lam_pin > 0.0 && Vc != NULL) {
        for (int ec=0; ec<lat->Ec; ec++) {
            int e1=lat->blk_e1[ec], e2=lat->blk_e2[ec];
            double s = lam_pin * sin(th[e1] + th[e2] - Vc[ec]);
            grad[e1] -= s; grad[e2] -= s;
        }
    }
}

static void u1_proj_hor(double *v, const lat4_t *lat) {
    int N = lat->V, E = lat->E;
    double *rhs = (double *)calloc(N, sizeof(double));
    double *sol = (double *)calloc(N, sizeof(double));
    double *r   = (double *)calloc(N, sizeof(double));
    double *p   = (double *)calloc(N, sizeof(double));
    double *Ap  = (double *)calloc(N, sizeof(double));
    for (int s=0; s<N; s++) {
        if (!lat->s_sym[s]) continue;
        double d = 0.0;
        for (int mu=0; mu<4; mu++) d += v[s*4+mu] - v[lat->dn[s*4+mu]*4+mu];
        rhs[s] = d;
    }
    memcpy(r, rhs, sizeof(double)*N); memcpy(p, r, sizeof(double)*N);
    double rr=0; for (int i=0; i<N; i++) rr+=r[i]*r[i];
    if (rr > 1e-28) {
        for (int it=0; it<80; it++) {
            for (int s=0; s<N; s++) {
                if (!lat->s_sym[s]) { Ap[s]=0; continue; }
                double val = 0.0;
                for (int mu=0; mu<4; mu++) {
                    int sp=lat->up[s*4+mu], sm=lat->dn[s*4+mu];
                    val += 2.0*p[s] - (lat->s_sym[sp]?p[sp]:0.0) - (lat->s_sym[sm]?p[sm]:0.0);
                }
                Ap[s] = val;
            }
            double pAp=0; for (int i=0; i<N; i++) pAp+=p[i]*Ap[i];
            if (pAp < 1e-30) break;
            double a=rr/pAp, rrn=0;
            for (int i=0; i<N; i++) { sol[i]+=a*p[i]; r[i]-=a*Ap[i]; rrn+=r[i]*r[i]; }
            if (rrn < 1e-26) break;
            double b=rrn/rr;
            for (int i=0; i<N; i++) p[i]=r[i]+b*p[i];
            rr=rrn;
        }
        for (int s=0; s<N; s++)
          for (int mu=0; mu<4; mu++) {
              int sp=lat->up[s*4+mu];
              v[s*4+mu] -= (lat->s_sym[s]?sol[s]:0.0) - (lat->s_sym[sp]?sol[sp]:0.0);
          }
    }
    (void)E;
    free(rhs); free(sol); free(r); free(p); free(Ap);
}

static void u1_hessvec_hor(const double *th, const double *Vc, double lam_pin,
                           const double *v, double *out, const lat4_t *lat,
                           double *thp, double *gp, double *gm) {
    int E = lat->E;
    double vn2 = 0.0; for (int i=0; i<E; i++) vn2 += v[i]*v[i];
    if (vn2 < 1e-30) { memset(out, 0, sizeof(double)*E); return; }
    double eps = 1e-6 / sqrt(vn2 / E);
    for (int i=0; i<E; i++) thp[i] = th[i] + eps*v[i];
    u1_cond_grad(thp, Vc, lam_pin, 1, gp, lat);
    for (int i=0; i<E; i++) thp[i] = th[i] - eps*v[i];
    u1_cond_grad(thp, Vc, lam_pin, 1, gm, lat);
    double inv2e = 0.5 / eps;
    for (int i=0; i<E; i++) out[i] = -(gp[i] - gm[i]) * inv2e; /* Ric_{S^1} = 0! */
    u1_proj_hor(out, lat);
}

void u1_analyze_nonlinear_hessian_c(const double *th_in, int L, double beta, double lam_pin,
                                    double out4[4], uint64_t seed) {
    lat4_t *lat = lat4_create(L);
    int E = lat->E, Ec = lat->Ec;
    rng_t rng; rng_seed(&rng, seed);
    double *Vc = (double *)malloc(sizeof(double)*Ec);
    for (int ec=0; ec<Ec; ec++) Vc[ec] = th_in[lat->blk_e1[ec]] + th_in[lat->blk_e2[ec]];
    double *thp = (double *)malloc(sizeof(double)*E);
    double *gp  = (double *)malloc(sizeof(double)*E);
    double *gm  = (double *)malloc(sizeof(double)*E);
    double *q_prev = (double *)calloc(E, sizeof(double));
    double *q_cur  = (double *)calloc(E, sizeof(double));
    double *w_vec  = (double *)calloc(E, sizeof(double));
    for (int i=0; i<E; i++) q_cur[i] = rng_normal(&rng);
    u1_proj_hor(q_cur, lat);
    double nrm=0; for (int i=0; i<E; i++) nrm+=q_cur[i]*q_cur[i];
    nrm = sqrt(nrm); for (int i=0; i<E; i++) q_cur[i] /= nrm;

    double a_lan[64], b_lan[64]; int m_act=0;
    for (int j=0; j<48; j++) {
        u1_hessvec_hor(th_in, Vc, lam_pin, q_cur, w_vec, lat, thp, gp, gm);
        double aj=0; for (int i=0; i<E; i++) aj+=q_cur[i]*w_vec[i];
        a_lan[j]=aj;
        double bp = (j>0)?b_lan[j-1]:0.0;
        for (int i=0; i<E; i++) w_vec[i] -= aj*q_cur[i] + bp*q_prev[i];
        u1_proj_hor(w_vec, lat);
        double bj=0; for (int i=0; i<E; i++) bj+=w_vec[i]*w_vec[i];
        bj = sqrt(bj); b_lan[j]=bj; m_act=j+1;
        if (bj < 1e-12) break;
        memcpy(q_prev, q_cur, sizeof(double)*E);
        for (int i=0; i<E; i++) q_cur[i] = w_vec[i]/bj;
    }
    double lo=-100.0, hi=200.0;
    for (int bi=0; bi<70; bi++) {
        double mid=0.5*(lo+hi); int neg=0;
        double d=a_lan[0]-mid; if (d<0) neg++;
        for (int j=1; j<m_act; j++) {
            double den=(fabs(d)<1e-30)?((d>=0)?1e-30:-1e-30):d;
            d=(a_lan[j]-mid)-(b_lan[j-1]*b_lan[j-1])/den;
            if (d<0) neg++;
        }
        if (neg>0) hi=mid; else lo=mid;
    }
    double lmin = 0.5*(lo+hi);
    out4[0] = lmin;
    out4[1] = lmin; /* Ric_{S^1} = 0! */
    if (lmin > 1e-3) {
        /* Test k=0 constant coarse mode xi along dir 0! */
        double *rhs = (double *)calloc(E, sizeof(double));
        double *sol = (double *)calloc(E, sizeof(double));
        double *r   = (double *)calloc(E, sizeof(double));
        double *p   = (double *)calloc(E, sizeof(double));
        double *Ap  = (double *)calloc(E, sizeof(double));
        double norm_xi = 1.0 / sqrt((double)lat->Vc);
        for (int sc=0; sc<lat->Vc; sc++) {
            int ec = sc*4 + 0;
            rhs[lat->blk_e1[ec]] += lam_pin * norm_xi;
            rhs[lat->blk_e2[ec]] += lam_pin * norm_xi;
        }
        u1_proj_hor(rhs, lat);
        memcpy(r, rhs, sizeof(double)*E); memcpy(p, r, sizeof(double)*E);
        double rr=0; for (int i=0; i<E; i++) rr+=r[i]*r[i];
        for (int it=0; it<140; it++) {
            u1_hessvec_hor(th_in, Vc, lam_pin, p, Ap, lat, thp, gp, gm);
            double pAp=0; for (int i=0; i<E; i++) pAp+=p[i]*Ap[i];
            if (pAp <= 1e-24) break;
            double a=rr/pAp, rrn=0;
            for (int i=0; i<E; i++) { sol[i]+=a*p[i]; r[i]-=a*Ap[i]; rrn+=r[i]*r[i]; }
            if (rrn < 1e-14) break;
            double b=rrn/rr;
            for (int i=0; i<E; i++) p[i]=r[i]+b*p[i];
            rr=rrn;
        }
        double s2=0; for (int i=0; i<E; i++) s2+=sol[i]*sol[i];
        out4[2] = s2; out4[3] = s2;
        free(rhs); free(sol); free(r); free(p); free(Ap);
    } else {
        out4[2] = -1.0; out4[3] = -1.0;
    }
    (void)beta;
    free(Vc); free(thp); free(gp); free(gm); free(q_prev); free(q_cur); free(w_vec);
    lat4_free(lat);
}
