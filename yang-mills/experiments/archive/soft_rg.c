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

typedef struct {
    int L, V, E;
    int *up, *dn, *even_sites, *odd_sites, *plq_e;
    int Lc, Ec;
    int *blk_e1;
    int *blk_e2;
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
    lat->blk_e1 = (int *)malloc(sizeof(int) * lat->Ec * 8);
    lat->blk_e2 = (int *)malloc(sizeof(int) * lat->Ec * 8);
    for (int x0=0; x0<lat->Lc; x0++)
      for (int x1=0; x1<lat->Lc; x1++)
        for (int x2=0; x2<lat->Lc; x2++)
          for (int x3=0; x3<lat->Lc; x3++) {
              int sc = idx4(x0, x1, x2, x3, lat->Lc);
              int base[4] = {2*x0, 2*x1, 2*x2, 2*x3};
              for (int mu=0; mu<4; mu++) {
                  int ec = sc*4 + mu;
                  int perp[3], pi = 0;
                  for (int d=0; d<4; d++) if (d != mu) perp[pi++] = d;
                  int k = 0;
                  for (int b0=0; b0<2; b0++)
                    for (int b1=0; b1<2; b1++)
                      for (int b2=0; b2<2; b2++) {
                          int c[4] = {base[0], base[1], base[2], base[3]};
                          c[perp[0]] += b0; c[perp[1]] += b1; c[perp[2]] += b2;
                          int sf1 = idx4(c[0], c[1], c[2], c[3], L);
                          int sf2 = lat->up[sf1*4 + mu];
                          lat->blk_e1[ec*8 + k] = sf1*4 + mu;
                          lat->blk_e2[ec*8 + k] = sf2*4 + mu;
                          k++;
                      }
              }
          }
    return lat;
}

static void lat4_free(lat4_t *lat) {
    free(lat->up); free(lat->dn); free(lat->even_sites); free(lat->odd_sites);
    free(lat->plq_e); free(lat->blk_e1); free(lat->blk_e2); free(lat);
}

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

static void su2_hb_sweep(quat_t *U, const lat4_t *lat, double beta, rng_t *r) {
    int half = lat->V / 2;
    for (int mu=0; mu<4; mu++)
      for (int par=0; par<2; par++) {
          const int *sites = (par==0) ? lat->even_sites : lat->odd_sites;
          for (int i=0; i<half; i++) {
              int s = sites[i];
              quat_t st = su2_staple_sum(U, lat, s, mu);
              double kn = sqrt(st.a*st.a+st.b*st.b+st.c*st.c+st.d*st.d), alpha = beta * kn;
              if (alpha < 1e-10) {
                  U[s*4+mu] = qnorm((quat_t){rng_normal(r),rng_normal(r),rng_normal(r),rng_normal(r)});
                  continue;
              }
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
              double invk = 1.0 / kn;
              U[s*4+mu] = qnorm(qmul((quat_t){x0,rad*v1,rad*v2,rad*v3},
                                     (quat_t){st.a*invk,-st.b*invk,-st.c*invk,-st.d*invk}));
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
              double kn = sqrt(st.a*st.a+st.b*st.b+st.c*st.c+st.d*st.d);
              if (kn < 1e-12) continue;
              double invk = 1.0 / kn;
              quat_t Vhc = {st.a*invk, -st.b*invk, -st.c*invk, -st.d*invk};
              U[s*4+mu] = qnorm(qmul(qmul(Vhc, qconj(U[s*4+mu])), Vhc));
          }
      }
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

static void su2_cond_grad_scatter(const quat_t *U, const quat_t *V_coarse, double lam_pin, int n_paths,
                                  double *grad, const lat4_t *lat) {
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

    if (lam_pin > 0.0 && V_coarse != NULL) {
        double w_pin = lam_pin;
        for (int ec = 0; ec < lat->Ec; ec++) {
            quat_t Vc_conj = qconj(V_coarse[ec]);
            for (int k = 0; k < n_paths; k++) {
                int e1 = lat->blk_e1[ec*8 + k];
                int e2 = lat->blk_e2[ec*8 + k];
                quat_t U1 = U[e1], U2 = U[e2];
                quat_t W = qmul(qmul(Vc_conj, U1), U2);
                grad[e2*3+0] -= w_pin * W.b;
                grad[e2*3+1] -= w_pin * W.c;
                grad[e2*3+2] -= w_pin * W.d;
                double gx, gy, gz;
                qad_conj_vec(qconj(U2), W.b, W.c, W.d, &gx, &gy, &gz);
                grad[e1*3+0] -= w_pin * gx;
                grad[e1*3+1] -= w_pin * gy;
                grad[e1*3+2] -= w_pin * gz;
            }
        }
    }
}

static void su2_deturck_cond(const quat_t *U, quat_t *V, quat_t *g,
                             const unsigned char *s_sym, const lat4_t *lat, double alpha) {
    int N = lat->V;
    for (int s = 0; s < N; s++) {
        if (!s_sym[s]) { g[s] = (quat_t){1,0,0,0}; continue; }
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
          if (!s_sym[s] && !s_sym[sp]) continue;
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
                if (!s_sym[s]) continue;
                quat_t M = {0,0,0,0};
                for (int mu=0; mu<4; mu++) {
                    int sp=lat->up[s*4+mu], sm=lat->dn[s*4+mu];
                    quat_t t1 = qmul(qmul(V[s*4+mu], qconj(g[sp])), qconj(U[s*4+mu]));
                    quat_t t2 = qmul(qmul(qconj(V[sm*4+mu]), qconj(g[sm])), U[sm*4+mu]);
                    M.a+=t1.a+t2.a; M.b+=t1.b+t2.b; M.c+=t1.c+t2.c; M.d+=t1.d+t2.d;
                }
                double mn2 = M.a*M.a+M.b*M.b+M.c*M.c+M.d*M.d;
                if (mn2 > 1e-24) {
                    double inv = 1.0/sqrt(mn2);
                    quat_t gopt = {M.a*inv,-M.b*inv,-M.c*inv,-M.d*inv}, gn = gopt;
                    if (omega > 1.0) {
                        double dot = gopt.a*g[s].a+gopt.b*g[s].b+gopt.c*g[s].c+gopt.d*g[s].d;
                        if (dot < 0.0) { gopt.a=-gopt.a; gopt.b=-gopt.b; gopt.c=-gopt.c; gopt.d=-gopt.d; }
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
          if (!s_sym[s] && !s_sym[sp]) continue;
          int e = s*4 + mu;
          V[e] = qnorm(qmul(qmul(g[s], V[e]), qconj(g[sp])));
      }
}

static double su2_plaq_rms_diff(const quat_t *U, const quat_t *V, const lat4_t *lat) {
    int Np = lat->V * 6; const int *pe = lat->plq_e; double sq = 0.0;
    for (int p=0; p<Np; p++) {
        int e0=pe[p*4], e1=pe[p*4+1], e2=pe[p*4+2], e3=pe[p*4+3];
        double d = qmul(qmul(U[e0],U[e1]), qmul(qconj(U[e2]),qconj(U[e3]))).a
                 - qmul(qmul(V[e0],V[e1]), qmul(qconj(V[e2]),qconj(V[e3]))).a;
        sq += d*d;
    }
    return sqrt(sq / Np);
}

typedef struct {
    int L, n_paths, n_pairs, n_steps, n_check;
    double beta, lam_pin, dt;
    const int *check_steps;
    uint64_t seed_base;
    int tid, n_threads;
    double *out_all;
} soft_cond_job_t;

static void *su2_soft_cond_worker(void *arg) {
    soft_cond_job_t *job = (soft_cond_job_t *)arg;
    int L = job->L, n_paths = job->n_paths, n_steps = job->n_steps, n_check = job->n_check;
    double beta = job->beta, lam_pin = job->lam_pin, dt = job->dt;
    lat4_t *lat = lat4_create(L);
    int N = lat->V, E = lat->E, Ec = lat->Ec;

    unsigned char *s_sym = (unsigned char *)calloc(N, 1);
    if (n_paths == 1) {
        for (int x0=0; x0<L; x0++)
          for (int x1=0; x1<L; x1++)
            for (int x2=0; x2<L; x2++)
              for (int x3=0; x3<L; x3++) {
                  if (!((x0%2==0) && (x1%2==0) && (x2%2==0) && (x3%2==0))) {
                      s_sym[idx4(x0,x1,x2,x3,L)] = 1;
                  }
              }
    }

    quat_t *U0=(quat_t*)malloc(sizeof(quat_t)*E);
    quat_t *Vc=(quat_t*)malloc(sizeof(quat_t)*Ec);
    quat_t *U=(quat_t*)malloc(sizeof(quat_t)*E),  *V=(quat_t*)malloc(sizeof(quat_t)*E);
    quat_t *Ut=(quat_t*)malloc(sizeof(quat_t)*E), *Vt=(quat_t*)malloc(sizeof(quat_t)*E);
    quat_t *Uf=(quat_t*)malloc(sizeof(quat_t)*E), *Vf=(quat_t*)malloc(sizeof(quat_t)*E);
    quat_t *gbuf=(quat_t*)malloc(sizeof(quat_t)*N);
    double *g1U=(double*)malloc(sizeof(double)*E*3), *g2U=(double*)malloc(sizeof(double)*E*3);
    double *g1V=(double*)malloc(sizeof(double)*E*3), *g2V=(double*)malloc(sizeof(double)*E*3);
    double *xiU=(double*)malloc(sizeof(double)*E*3), *xiV=(double*)malloc(sizeof(double)*E*3);

    rng_t r; rng_seed(&r, job->seed_base + (uint64_t)job->tid * 1000003ULL);
    for (int e=0; e<E; e++) U0[e] = qnorm((quat_t){rng_normal(&r),rng_normal(&r),rng_normal(&r),rng_normal(&r)});
    for (int k=0; k<90; k++) {
        su2_hb_sweep(U0, lat, beta, &r);
        for (int j=0; j<3; j++) su2_or_sweep(U0, lat);
    }
    double sig = sqrt(2.0 * dt / beta);

    for (int p = job->tid; p < job->n_pairs; p += job->n_threads) {
        for (int k=0; k<6; k++) {
            su2_hb_sweep(U0, lat, beta, &r);
            for (int j=0; j<3; j++) su2_or_sweep(U0, lat);
        }
        for (int ec = 0; ec < Ec; ec++) {
            quat_t acc = {0, 0, 0, 0};
            for (int k = 0; k < n_paths; k++) {
                quat_t prod = qmul(U0[lat->blk_e1[ec*8 + k]], U0[lat->blk_e2[ec*8 + k]]);
                acc.a += prod.a; acc.b += prod.b; acc.c += prod.c; acc.d += prod.d;
            }
            double an = sqrt(acc.a*acc.a + acc.b*acc.b + acc.c*acc.c + acc.d*acc.d);
            quat_t ctr = (an > 1e-12) ? (quat_t){acc.a/an, acc.b/an, acc.c/an, acc.d/an} : (quat_t){1,0,0,0};
            Vc[ec] = su2_kp_sample_vMF(ctr, beta * lam_pin * an, &r);
        }

        memcpy(U, U0, sizeof(quat_t)*E);
        for (int e=0; e<E; e++) V[e] = qnorm((quat_t){rng_normal(&r),rng_normal(&r),rng_normal(&r),rng_normal(&r)});
        for (int w = 0; w < 300; w++) {
            for (int k=0; k<E*3; k++) xiV[k] = sig * rng_normal(&r);
            su2_cond_grad_scatter(V, Vc, lam_pin, n_paths, g1V, lat);
            for (int e=0; e<E; e++) Vt[e] = qnorm(qmul(V[e], qexp_im(dt*g1V[e*3]+xiV[e*3], dt*g1V[e*3+1]+xiV[e*3+1], dt*g1V[e*3+2]+xiV[e*3+2])));
            su2_cond_grad_scatter(Vt, Vc, lam_pin, n_paths, g2V, lat);
            for (int e=0; e<E; e++) V[e] = qnorm(qmul(V[e], qexp_im(0.5*dt*(g1V[e*3]+g2V[e*3])+xiV[e*3], 0.5*dt*(g1V[e*3+1]+g2V[e*3+1])+xiV[e*3+1], 0.5*dt*(g1V[e*3+2]+g2V[e*3+2])+xiV[e*3+2])));
        }
        if (n_paths == 1) su2_align_landau_masked(U, V, gbuf, s_sym, lat, 30);

        double *out = job->out_all + (size_t)p * n_check * 2;
        int chk = 0;
        for (int step = 0; step <= n_steps; step++) {
            if (chk < n_check && step == job->check_steps[chk]) {
                memcpy(Uf, U, sizeof(quat_t)*E); memcpy(Vf, V, sizeof(quat_t)*E);
                if (n_paths == 1) su2_align_landau_masked(Uf, Vf, gbuf, s_sym, lat, 25);
                double s2 = 0.0;
                for (int e=0; e<E; e++) {
                    quat_t rel = qmul(qconj(Uf[e]), Vf[e]);
                    double d = atan2(sqrt(rel.b*rel.b+rel.c*rel.c+rel.d*rel.d), rel.a);
                    s2 += d*d;
                }
                out[chk*2 + 0] = sqrt(s2 / E);
                out[chk*2 + 1] = su2_plaq_rms_diff(U, V, lat);
                chk++;
            }
            if (step == n_steps) break;

            if (n_paths == 1) {
                su2_deturck_cond(U, V, gbuf, s_sym, lat, 0.11);
                su2_deturck_cond(U, V, gbuf, s_sym, lat, 0.11);
                su2_deturck_cond(U, V, gbuf, s_sym, lat, 0.11);
            }
            for (int e=0; e<E; e++) {
                double ux=sig*rng_normal(&r), uy=sig*rng_normal(&r), uz=sig*rng_normal(&r);
                xiU[e*3]=ux; xiU[e*3+1]=uy; xiU[e*3+2]=uz;
                quat_t rel = qmul(qconj(U[e]), V[e]);
                lc_pt_zero_trig(rel, ux, uy, uz, &xiV[e*3], &xiV[e*3+1], &xiV[e*3+2]);
            }
            su2_cond_grad_scatter(U, Vc, lam_pin, n_paths, g1U, lat);
            su2_cond_grad_scatter(V, Vc, lam_pin, n_paths, g1V, lat);
            for (int e=0; e<E; e++) {
                Ut[e] = qnorm(qmul(U[e], qexp_im(dt*g1U[e*3]+xiU[e*3], dt*g1U[e*3+1]+xiU[e*3+1], dt*g1U[e*3+2]+xiU[e*3+2])));
                Vt[e] = qnorm(qmul(V[e], qexp_im(dt*g1V[e*3]+xiV[e*3], dt*g1V[e*3+1]+xiV[e*3+1], dt*g1V[e*3+2]+xiV[e*3+2])));
            }
            su2_cond_grad_scatter(Ut, Vc, lam_pin, n_paths, g2U, lat);
            su2_cond_grad_scatter(Vt, Vc, lam_pin, n_paths, g2V, lat);
            double hdt = 0.5*dt;
            for (int e=0; e<E; e++) {
                U[e] = qnorm(qmul(U[e], qexp_im(hdt*(g1U[e*3]+g2U[e*3])+xiU[e*3], hdt*(g1U[e*3+1]+g2U[e*3+1])+xiU[e*3+1], hdt*(g1U[e*3+2]+g2U[e*3+2])+xiU[e*3+2])));
                V[e] = qnorm(qmul(V[e], qexp_im(hdt*(g1V[e*3]+g2V[e*3])+xiV[e*3], hdt*(g1V[e*3+1]+g2V[e*3+1])+xiV[e*3+1], hdt*(g1V[e*3+2]+g2V[e*3+2])+xiV[e*3+2])));
            }
        }
    }

    free(s_sym); free(U0); free(Vc); free(U); free(V); free(Ut); free(Vt); free(Uf); free(Vf); free(gbuf);
    free(g1U); free(g2U); free(g1V); free(g2V); free(xiU); free(xiV);
    lat4_free(lat);
    return NULL;
}

void su2_soft_cond_deturck_batch_c(int L, double beta, double lam_pin, int n_paths,
                                   double dt, int n_steps, int n_pairs,
                                   const int *check_steps, int n_check,
                                   double *out_all, uint64_t seed_base, int n_threads) {
    if (n_threads < 1) n_threads = 1;
    if (n_threads > n_pairs) n_threads = n_pairs;
    pthread_t *th = (pthread_t *)malloc(sizeof(pthread_t)*n_threads);
    soft_cond_job_t *jobs = (soft_cond_job_t *)malloc(sizeof(soft_cond_job_t)*n_threads);
    for (int t=0; t<n_threads; t++) {
        jobs[t] = (soft_cond_job_t){L, n_paths, n_pairs, n_steps, n_check, beta, lam_pin, dt, check_steps, seed_base, t, n_threads, out_all};
        pthread_create(&th[t], NULL, su2_soft_cond_worker, &jobs[t]);
    }
    for (int t=0; t<n_threads; t++) pthread_join(th[t], NULL);
    free(th); free(jobs);
}


void su2_large_field_census_c(int L, double beta, int n_cfg, double *out_5, uint64_t seed) {
    lat4_t *lat = lat4_create(L);
    int E = lat->E, Np = lat->V * 6;
    quat_t *U = (quat_t *)malloc(sizeof(quat_t)*E);
    rng_t r; rng_seed(&r, seed);
    for (int e=0; e<E; e++) U[e] = qnorm((quat_t){rng_normal(&r),rng_normal(&r),rng_normal(&r),rng_normal(&r)});
    for (int k=0; k<100; k++) { su2_hb_sweep(U, lat, beta, &r); for (int j=0; j<3; j++) su2_or_sweep(U, lat); }

    double sum_p = 0.0, cnt_neg = 0.0, cnt_05 = 0.0, cnt_075 = 0.0, min_p = 1.0;
    long long tot = 0;
    for (int c = 0; c < n_cfg; c++) {
        for (int k=0; k<6; k++) { su2_hb_sweep(U, lat, beta, &r); for (int j=0; j<3; j++) su2_or_sweep(U, lat); }
        for (int p = 0; p < Np; p++) {
            int e0=lat->plq_e[p*4], e1=lat->plq_e[p*4+1], e2=lat->plq_e[p*4+2], e3=lat->plq_e[p*4+3];
            double w = qmul(qmul(U[e0],U[e1]), qmul(qconj(U[e2]),qconj(U[e3]))).a;
            sum_p += w;
            if (w < 0.0) cnt_neg += 1.0;
            if (w < 0.5) cnt_05  += 1.0;
            if (w < 0.75) cnt_075 += 1.0;
            if (w < min_p) min_p = w;
            tot++;
        }
    }
    out_5[0] = sum_p / tot;
    out_5[1] = cnt_neg / tot;
    out_5[2] = cnt_05  / tot;
    out_5[3] = cnt_075 / tot;
    out_5[4] = min_p;
    free(U); lat4_free(lat);
}
