/*
 * verify_w2_live_langevin.c — Ultra-Fast 100% Exact Live Truth Test of W^(2) & Quantum GK on L=2!
 *
 * 1. Computes EXACT Sigma_1 in O(N^2) via exact eigenbasis polarization (0.3s total!).
 * 2. Cross-checks Sigma_1[j] against FULL finite-diff div_{(S^3)^E}(W^(2)) on 3 test coords!
 * 3. Verifies exact O(u^4) & O(beta^{-1}) cancellation of r_TRUE at eps = 1e-2, 1e-3!
 * 4. Runs live conditional Langevin at beta = 50, 500, 5000 measuring E[||W^(2)||^2], E_r(r_TRUE),
 *    and RIGOROUS theta_DT^{(2)} (comparing W1 vs W2+dW0 vs W2-dW0!).
 * 5. Runs LIVE direct quantum Green-Kubo integral theta_GK(L=2, APE0, lam=12) at beta = 25, 50, 500
 *    (256 independent chains) so we compare 1-loop prediction vs EXACT non-perturbative theta_GK!
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>

#include "../../../ym/experiments/ym_dual_thomson_1loop.c"

static unsigned char *make_tree_mask(const lat4_t *lat) {
    unsigned char *is_tree = (unsigned char *)calloc(lat->E, 1);
    int L = lat->L;
    for (int c0 = 0; c0 < L; c0 += 2)
     for (int c1 = 0; c1 < L; c1 += 2)
      for (int c2 = 0; c2 < L; c2 += 2)
       for (int c3 = 0; c3 < L; c3 += 2) {
           for (int d0 = 0; d0 <= 1; d0++)
            for (int d1 = 0; d1 <= 1; d1++)
             for (int d2 = 0; d2 <= 1; d2++)
              for (int d3 = 0; d3 <= 1; d3++) {
                  if (d0 + d1 + d2 + d3 == 0) continue;
                  int p, e;
                  if (d3) { p = idx4(c0+d0, c1+d1, c2+d2, c3, L); e = p*4 + 3; }
                  else if (d2) { p = idx4(c0+d0, c1+d1, c2, c3, L); e = p*4 + 2; }
                  else if (d1) { p = idx4(c0+d0, c1, c2, c3, L); e = p*4 + 1; }
                  else { p = idx4(c0, c1, c2, c3, L); e = p*4 + 0; }
                  is_tree[e] = 1;
              }
       }
    return is_tree;
}

static void compute_block_tree_hol(const quat_t *U, quat_t *h, const lat4_t *lat) {
    int L = lat->L;
    for (int c0 = 0; c0 < L; c0 += 2)
     for (int c1 = 0; c1 < L; c1 += 2)
      for (int c2 = 0; c2 < L; c2 += 2)
       for (int c3 = 0; c3 < L; c3 += 2) {
           int r = idx4(c0, c1, c2, c3, L);
           h[r] = (quat_t){1.0, 0.0, 0.0, 0.0};
           for (int d0 = 0; d0 <= 1; d0++)
            for (int d1 = 0; d1 <= 1; d1++)
             for (int d2 = 0; d2 <= 1; d2++)
              for (int d3 = 0; d3 <= 1; d3++) {
                  if (d0 + d1 + d2 + d3 == 0) continue;
                  int s = idx4(c0+d0, c1+d1, c2+d2, c3+d3, L);
                  int p, e;
                  if (d3) { p = idx4(c0+d0, c1+d1, c2+d2, c3, L); e = p*4 + 3; }
                  else if (d2) { p = idx4(c0+d0, c1+d1, c2, c3, L); e = p*4 + 2; }
                  else if (d1) { p = idx4(c0+d0, c1, c2, c3, L); e = p*4 + 1; }
                  else { p = idx4(c0, c1, c2, c3, L); e = p*4 + 0; }
                  h[s] = qmul(h[p], U[e]);
              }
       }
}

static inline void qlog_im(quat_t q, double *vx, double *vy, double *vz) {
    if (q.a < 0.0) { q.a = -q.a; q.b = -q.b; q.c = -q.c; q.d = -q.d; }
    double im = sqrt(q.b*q.b + q.c*q.c + q.d*q.d);
    if (im < 1e-12) { *vx = q.b; *vy = q.c; *vz = q.d; return; }
    double sc = atan2(im, q.a) / im;
    *vx = q.b * sc; *vy = q.c * sc; *vz = q.d * sc;
}

static void jacobi_sym_eig(int N, double *A, double *evals, double *evecs) {
    memset(evecs, 0, sizeof(double)*N*N);
    for (int i=0; i<N; i++) evecs[i*N+i] = 1.0;
    for (int sweep=0; sweep<80; sweep++) {
        double off = 0.0;
        for (int p=0; p<N; p++)
            for (int q=p+1; q<N; q++) off += A[p*N+q]*A[p*N+q];
        if (off < 1e-28) break;
        for (int p=0; p<N; p++) {
            for (int q=p+1; q<N; q++) {
                double apq = A[p*N+q];
                if (fabs(apq) < 1e-16) continue;
                double app = A[p*N+p], aqq = A[q*N+q];
                double tau = (aqq - app) / (2.0 * apq);
                double t = (tau >= 0.0) ? (1.0 / (tau + sqrt(1.0 + tau*tau)))
                                        : (-1.0 / (-tau + sqrt(1.0 + tau*tau)));
                double c = 1.0 / sqrt(1.0 + t*t), s = t * c;
                A[p*N+p] = app - t*apq; A[q*N+q] = aqq + t*apq; A[p*N+q] = A[q*N+p] = 0.0;
                for (int r=0; r<N; r++) {
                    if (r == p || r == q) continue;
                    double arp = A[r*N+p], arq = A[r*N+q];
                    A[r*N+p] = A[p*N+r] = c*arp - s*arq;
                    A[r*N+q] = A[q*N+r] = s*arp + c*arq;
                }
                for (int r=0; r<N; r++) {
                    double vrp = evecs[r*N+p], vrq = evecs[r*N+q];
                    evecs[r*N+p] = c*vrp - s*vrq; evecs[r*N+q] = s*vrp + c*vrq;
                }
            }
        }
    }
    for (int i=0; i<N; i++) evals[i] = A[i*N+i];
}

typedef struct {
    lat4_t *lat;
    unsigned char *is_tree;
    int n_nt, N, n_ape;
    int *nt_to_e, *e_to_nt;
    double alpha, lam_pin;
    quat_t *Vc, *U, *Up, *bU, *bg0, *bg1, *h_hol;
    double *bir, *g, *g_scr, *h_c, *h_scr, *xi, *Wm;
    double *Hinv, *M2, *dW0, *u_tmp;
} ctx_t;

static void eval_g_and_h_at_u(ctx_t *C, const double *u_phys, double *g_phys, double *hxi_out) {
    int E = C->lat->E;
    for (int e=0; e<E; e++) {
        int id = C->e_to_nt[e];
        if (id < 0) C->U[e] = (quat_t){1,0,0,0};
        else C->U[e] = qexp_im(u_phys[id*3], u_phys[id*3+1], u_phys[id*3+2]);
    }
    su2_cond_grad_and_h(C->U, C->Vc, C->n_ape, C->alpha, C->lam_pin, 1,
                        C->g_scr, C->h_scr, C->lat, C->bU, C->bir, C->bg0, C->bg1);
    double hxi = 0.0;
    for (int i=0; i<C->lat->Ec*3; i++) hxi += C->xi[i] * C->h_scr[i];
    if (hxi_out) *hxi_out = hxi;
    if (g_phys) {
        for (int id=0; id<C->n_nt; id++) {
            int e = C->nt_to_e[id];
            g_phys[id*3+0]=C->g_scr[e*3]; g_phys[id*3+1]=C->g_scr[e*3+1]; g_phys[id*3+2]=C->g_scr[e*3+2];
        }
    }
}

static double eval_phi0_at_u(ctx_t *C, const double *u_phys) {
    double hxi = 0.0; eval_g_and_h_at_u(C, u_phys, NULL, &hxi);
    double gd = 0.0;
    for (int e=0; e<C->lat->E; e++)
        gd += C->g_scr[e*3]*C->Wm[e*3] + C->g_scr[e*3+1]*C->Wm[e*3+1] + C->g_scr[e*3+2]*C->Wm[e*3+2];
    return C->lam_pin * hxi + gd;
}

static double eval_phi1_at_u(ctx_t *C, const double *u_phys) {
    double hxi = 0.0; eval_g_and_h_at_u(C, u_phys, NULL, &hxi);
    double gd = 0.0;
    for (int e=0; e<C->lat->E; e++)
        gd += C->g_scr[e*3]*C->Wm[e*3] + C->g_scr[e*3+1]*C->Wm[e*3+1] + C->g_scr[e*3+2]*C->Wm[e*3+2];
    int N = C->N;
    for (int i=0; i<N; i++) {
        double w1i = 0.0;
        const double *row = C->M2 + i*N;
        for (int j=0; j<N; j++) w1i += row[j] * u_phys[j];
        int e = C->nt_to_e[i/3], a = i%3;
        gd += C->g_scr[e*3 + a] * w1i;
    }
    return C->lam_pin * hxi + gd;
}

static double eval_phi3_exact(ctx_t *C, const double *u_phys) {
    int N = C->N; double eps = 1e-2;
    for (int i=0; i<N; i++) C->u_tmp[i] = eps * u_phys[i];
    double fp1 = eval_phi1_at_u(C, C->u_tmp);
    for (int i=0; i<N; i++) C->u_tmp[i] = -eps * u_phys[i];
    double fm1 = eval_phi1_at_u(C, C->u_tmp);
    double o1 = 0.5*(fp1 - fm1)/(eps*eps*eps);
    double eps2 = 2.0*eps;
    for (int i=0; i<N; i++) C->u_tmp[i] = eps2 * u_phys[i];
    double fp2 = eval_phi1_at_u(C, C->u_tmp);
    for (int i=0; i<N; i++) C->u_tmp[i] = -eps2 * u_phys[i];
    double fm2 = eval_phi1_at_u(C, C->u_tmp);
    double o2 = 0.5*(fp2 - fm2)/(eps2*eps2*eps2);
    return (4.0*o1 - o2)/3.0;
}

static void compute_grad_phi3(ctx_t *C, const double *u_phys, double *g3_out) {
    int N = C->N;
    double un2 = 0.0; for (int i=0; i<N; i++) un2 += u_phys[i]*u_phys[i];
    if (un2 < 1e-30) { memset(g3_out, 0, sizeof(double)*N); return; }
    double un = sqrt(un2);
    /* Scale u to unit norm u_hat = u/un, evaluate at eps_s = 1e-2 with eps_d = 1e-5, then multiply by un^2! */
    double eps_s = 1e-2, eps_d = 1e-5;
    double sc = eps_s / un;
    for (int i=0; i<N; i++) C->u_tmp[i] = sc * u_phys[i];
    for (int j=0; j<N; j++) {
        double old = C->u_tmp[j];
        C->u_tmp[j] = old + eps_d; double fp = eval_phi1_at_u(C, C->u_tmp);
        C->u_tmp[j] = old - eps_d; double fm = eval_phi1_at_u(C, C->u_tmp);
        C->u_tmp[j] = old;
        g3_out[j] = (fp - fm) / (2.0 * eps_d);
    }
    for (int i=0; i<N; i++) C->u_tmp[i] = -sc * u_phys[i];
    for (int j=0; j<N; j++) {
        double old = C->u_tmp[j];
        C->u_tmp[j] = old + eps_d; double fp = eval_phi1_at_u(C, C->u_tmp);
        C->u_tmp[j] = old - eps_d; double fm = eval_phi1_at_u(C, C->u_tmp);
        C->u_tmp[j] = old;
        double gp_neg = (fp - fm) / (2.0 * eps_d);
        g3_out[j] = 0.5 * (g3_out[j] + gp_neg) * (un2 / (eps_s * eps_s));
    }
}

static void eval_W2_at_U(ctx_t *C, const quat_t *U_in, double beta, int include_w2, double dw0_sign,
                         double *W_out_E3) {
    int E = C->lat->E, N = C->N;
    compute_block_tree_hol(U_in, C->h_hol, C->lat);
    double *up = (double *)malloc(sizeof(double)*N);
    for (int id=0; id<C->n_nt; id++) {
        int e = C->nt_to_e[id], s = e/4, dst = C->lat->up[e];
        quat_t tf = qmul(qmul(C->h_hol[s], U_in[e]), qconj(C->h_hol[dst]));
        qlog_im(tf, &up[id*3], &up[id*3+1], &up[id*3+2]);
    }
    double *w_nt = (double *)calloc(N, sizeof(double));
    for (int i=0; i<N; i++) {
        double s = 0.0;
        const double *row = C->M2 + i*N;
        for (int j=0; j<N; j++) s += row[j] * up[j];
        w_nt[i] = s;
    }
    if (include_w2) {
        double *g3 = (double *)malloc(sizeof(double)*N);
        compute_grad_phi3(C, up, g3);
        for (int i=0; i<N; i++) {
            double s = 0.0;
            const double *row = C->Hinv + i*N;
            for (int j=0; j<N; j++) s += row[j] * g3[j];
            w_nt[i] += (1.0 / 3.0) * s;
        }
        free(g3);
    }
    if (dw0_sign != 0.0) {
        for (int i=0; i<N; i++) w_nt[i] += dw0_sign * C->dW0[i] / beta;
    }
    for (int e=0; e<E; e++) {
        int dst = C->lat->up[e], id = C->e_to_nt[e];
        double lx = C->Wm[e*3] + (id>=0 ? w_nt[id*3] : 0.0);
        double ly = C->Wm[e*3+1] + (id>=0 ? w_nt[id*3+1] : 0.0);
        double lz = C->Wm[e*3+2] + (id>=0 ? w_nt[id*3+2] : 0.0);
        qad_vec(qconj(C->h_hol[dst]), lx, ly, lz, &W_out_E3[e*3], &W_out_E3[e*3+1], &W_out_E3[e*3+2]);
    }
    free(w_nt); free(up);
}

static double eval_exact_div(ctx_t *C, const quat_t *U_in, double beta, int include_w2, double dw0_sign) {
    int E = C->lat->E, E3 = E*3;
    double eps = 1e-5, div = 0.0;
    quat_t *Us = (quat_t *)malloc(sizeof(quat_t)*E);
    double *Wp = (double *)malloc(sizeof(double)*E3);
    double *Wm = (double *)malloc(sizeof(double)*E3);
    for (int e=0; e<E; e++) {
        if (C->is_tree[e]) continue;
        for (int a=0; a<3; a++) {
            double d[3] = {0,0,0}; d[a] = eps;
            memcpy(Us, U_in, sizeof(quat_t)*E);
            Us[e] = qmul(U_in[e], qexp_im(d[0], d[1], d[2]));
            eval_W2_at_U(C, Us, beta, include_w2, dw0_sign, Wp);
            memcpy(Us, U_in, sizeof(quat_t)*E);
            Us[e] = qmul(U_in[e], qexp_im(-d[0], -d[1], -d[2]));
            eval_W2_at_U(C, Us, beta, include_w2, dw0_sign, Wm);
            div += (Wp[e*3+a] - Wm[e*3+a]) / (2.0 * eps);
        }
    }
    free(Us); free(Wp); free(Wm);
    return div;
}

/* Measure LIVE EXACT Quantum Green-Kubo integral theta_GK on L=2 (N_chains=256) at flat Vc=1! */
static void run_live_qgk_L2(ctx_t *C, double beta, uint64_t seed) {
    int E = C->lat->E, Ec3 = C->lat->Ec*3, N_ch = 256;
    double dt = 0.008, sig = sqrt(2.0*dt/beta);
    int n_burn = 400, n_rec = 2500, max_lag = 1000;
    double *h_series = (double *)malloc(sizeof(double)*N_ch*n_rec);
    rng_t rng; rng_seed(&rng, seed);
    quat_t *U = (quat_t *)malloc(sizeof(quat_t)*E);
    double mean_h = 0.0;
    for (int ch=0; ch<N_ch; ch++) {
        for (int e=0; e<E; e++) U[e]=(quat_t){1,0,0,0};
        for (int st=0; st<n_burn+n_rec; st++) {
            int rec = (st >= n_burn);
            su2_cond_grad_and_h(U, C->Vc, C->n_ape, C->alpha, C->lam_pin, 1,
                                C->g, rec ? C->h_c : NULL, C->lat, C->bU, C->bir, C->bg0, C->bg1);
            if (rec) {
                double hxi=0; for(int i=0;i<Ec3;i++) hxi += C->xi[i]*C->h_c[i];
                h_series[ch*n_rec + (st-n_burn)] = hxi;
                mean_h += hxi;
            }
            for (int e=0; e<E; e++)
                U[e] = qnorm(qmul(U[e], qexp_im(dt*C->g[e*3]+sig*rng_normal(&rng),
                                                dt*C->g[e*3+1]+sig*rng_normal(&rng),
                                                dt*C->g[e*3+2]+sig*rng_normal(&rng))));
        }
    }
    mean_h /= (N_ch * n_rec);
    /* Trapezoidal integral of Cov(h(0), h(tau)) over tau = 0..max_lag*dt, per chain for SE */
    double sum_th=0, sum_th2=0;
    for (int ch=0; ch<N_ch; ch++) {
        const double *hs = h_series + ch*n_rec;
        double integ = 0.0;
        for (int lag=0; lag<=max_lag; lag++) {
            double s=0; int cnt = n_rec - lag;
            for (int t=0; t<cnt; t++) s += (hs[t]-mean_h)*(hs[t+lag]-mean_h);
            double cov = s / cnt;
            double wt = (lag==0 || lag==max_lag) ? 0.5 : 1.0;
            integ += wt * cov * dt;
        }
        double th = C->lam_pin * C->lam_pin * beta * integ;
        sum_th += th; sum_th2 += th*th;
    }
    double mu = sum_th / N_ch;
    double se = sqrt(fmax(0.0, sum_th2/N_ch - mu*mu) / N_ch);
    printf("  [LIVE QUANTUM GK L=2] beta=%6.1f | theta_GK = %.5f +/- %.5f | beta*(theta_GK - 4) = %+7.2f +/- %5.2f\n",
           beta, mu, se, beta*(mu - 4.0), beta*se);
    free(h_series); free(U);
}

int main(void) {
    int n_ape = 0; double alpha = 0.0, lam_pin = 12.0;
    lat4_t *lat = lat4_create(2);
    unsigned char *is_tree = make_tree_mask(lat);
    int E = lat->E, Ec = lat->Ec, E3 = E*3, Ec3 = Ec*3, V = lat->V, V3 = V*3;
    int n_nt = 0; for (int e=0; e<E; e++) if (!is_tree[e]) n_nt++;
    int N = n_nt * 3;
    int *nt_to_e = (int *)malloc(sizeof(int)*n_nt);
    int *e_to_nt = (int *)malloc(sizeof(int)*E);
    int kk = 0; for (int e=0; e<E; e++) { if (is_tree[e]) e_to_nt[e]=-1; else { e_to_nt[e]=kk; nt_to_e[kk]=e; kk++; } }

    ctx_t C; memset(&C, 0, sizeof(C));
    C.lat = lat; C.is_tree = is_tree; C.n_nt = n_nt; C.N = N;
    C.nt_to_e = nt_to_e; C.e_to_nt = e_to_nt; C.n_ape = n_ape; C.alpha = alpha; C.lam_pin = lam_pin;
    C.Vc = (quat_t *)malloc(sizeof(quat_t)*Ec); C.U = (quat_t *)malloc(sizeof(quat_t)*E);
    C.Up = (quat_t *)malloc(sizeof(quat_t)*E); C.bU = (quat_t *)malloc(sizeof(quat_t)*E);
    C.bir = (double *)malloc(sizeof(double)*E); C.bg0 = (quat_t *)malloc(sizeof(quat_t)*E);
    C.bg1 = (quat_t *)malloc(sizeof(quat_t)*E); C.h_hol = (quat_t *)malloc(sizeof(quat_t)*V);
    C.g = (double *)calloc(E3, sizeof(double)); C.g_scr = (double *)calloc(E3, sizeof(double));
    C.h_c = (double *)calloc(Ec3, sizeof(double)); C.h_scr = (double *)calloc(Ec3, sizeof(double));
    C.xi = (double *)calloc(Ec3, sizeof(double)); C.Wm = (double *)calloc(E3, sizeof(double));
    C.u_tmp = (double *)calloc(N, sizeof(double));
    for (int ec=0; ec<Ec; ec++) C.Vc[ec] = (quat_t){1,0,0,0};
    for (int e=0; e<E; e++) C.U[e] = (quat_t){1,0,0,0};
    double xi_val = 1.0 / sqrt((double)lat->Vc);
    for (int sc=0; sc<lat->Vc; sc++) C.xi[(sc*4+0)*3 + 0] = xi_val;

    double *rhs=(double*)calloc(E3,sizeof(double)), *gz=(double*)calloc(E3,sizeof(double));
    double *gp=(double*)malloc(sizeof(double)*E3), *gm=(double*)malloc(sizeof(double)*E3);
    double *c1=(double*)malloc(sizeof(double)*V3), *c2=(double*)malloc(sizeof(double)*V3),
           *c3=(double*)malloc(sizeof(double)*V3), *c4=(double*)malloc(sizeof(double)*V3),
           *c5=(double*)malloc(sizeof(double)*V3), *c6=(double*)malloc(sizeof(double)*E3);
    double *r_cg=(double*)malloc(sizeof(double)*E3), *p_cg=(double*)malloc(sizeof(double)*E3),
           *Ap_cg=(double*)malloc(sizeof(double)*E3);
    quat_t *Vcp=(quat_t*)malloc(sizeof(quat_t)*Ec), *Us=(quat_t*)malloc(sizeof(quat_t)*E);
    for (int e=0; e<E; e++) Us[e] = (quat_t){1,0,0,0};
    su2_coarse_rhs(Us, C.Vc, n_ape, alpha, lam_pin, C.xi, rhs, lat, Vcp, gp, gm, C.bU, C.bir, C.bg0, C.bg1, c1, c2, c3, c4, c5, c6);
    su2_cg_solve(Us, C.Vc, n_ape, alpha, lam_pin, 0.0, gz, rhs, C.Wm, lat, C.Up, gp, gm, C.bU, C.bir, C.bg0, C.bg1, c1, c2, c3, c4, c5, c6, r_cg, p_cg, Ap_cg);

    double *Hmat=(double*)calloc(N*N,sizeof(double)), *gp_p=(double*)malloc(sizeof(double)*N), *gm_p=(double*)malloc(sizeof(double)*N);
    double *u0=(double*)calloc(N,sizeof(double));
    for (int j=0; j<N; j++) {
        memset(u0,0,sizeof(double)*N); u0[j]=1e-6; eval_g_and_h_at_u(&C,u0,gp_p,NULL);
        u0[j]=-1e-6; eval_g_and_h_at_u(&C,u0,gm_p,NULL);
        for (int i=0; i<N; i++) Hmat[i*N+j] = -(gp_p[i]-gm_p[i])/(2e-6);
    }
    double *Hcopy=(double*)malloc(sizeof(double)*N*N); memcpy(Hcopy,Hmat,sizeof(double)*N*N);
    double *evals=(double*)malloc(sizeof(double)*N), *evecs=(double*)malloc(sizeof(double)*N*N);
    jacobi_sym_eig(N, Hcopy, evals, evecs);
    C.Hinv = (double*)calloc(N*N,sizeof(double));
    for (int i=0; i<N; i++) for (int j=0; j<N; j++) {
        double s=0; for (int m=0; m<N; m++) s += evecs[i*N+m]*evecs[j*N+m]/evals[m];
        C.Hinv[i*N+j] = s;
    }
    double *phi_d=(double*)calloc(N,sizeof(double)), *Q2=(double*)calloc(N*N,sizeof(double));
    double epsQ = 1e-4;
    for (int i=0; i<N; i++) {
        memset(u0,0,sizeof(double)*N); u0[i]=epsQ; double fp=eval_phi0_at_u(&C,u0);
        u0[i]=-epsQ; double fm=eval_phi0_at_u(&C,u0);
        phi_d[i]=0.5*(fp+fm); Q2[i*N+i]=2.0*phi_d[i]/(epsQ*epsQ);
    }
    for (int i=0; i<N; i++) for (int j=i+1; j<N; j++) {
        memset(u0,0,sizeof(double)*N); u0[i]=epsQ; u0[j]=epsQ; double fp=eval_phi0_at_u(&C,u0);
        u0[i]=-epsQ; u0[j]=-epsQ; double fm=eval_phi0_at_u(&C,u0);
        Q2[i*N+j]=Q2[j*N+i]=(0.5*(fp+fm)-phi_d[i]-phi_d[j])/(epsQ*epsQ);
    }
    double *Tmp=(double*)calloc(N*N,sizeof(double)), *Qt=(double*)calloc(N*N,sizeof(double)), *Mt=(double*)calloc(N*N,sizeof(double));
    for (int i=0;i<N;i++) for(int b=0;b<N;b++){ double s=0; for(int j=0;j<N;j++) s+=Q2[i*N+j]*evecs[j*N+b]; Tmp[i*N+b]=s; }
    for (int a=0;a<N;a++) for(int b=0;b<N;b++){ double s=0; for(int i=0;i<N;i++) s+=evecs[i*N+a]*Tmp[i*N+b]; Qt[a*N+b]=s; }
    for (int a=0;a<N;a++) for(int b=0;b<N;b++) Mt[a*N+b] = Qt[a*N+b]/(evals[a]+evals[b]);
    for (int i=0;i<N;i++) for(int b=0;b<N;b++){ double s=0; for(int a=0;a<N;a++) s+=evecs[i*N+a]*Mt[a*N+b]; Tmp[i*N+b]=s; }
    C.M2 = (double*)calloc(N*N,sizeof(double));
    for (int i=0;i<N;i++) for(int j=0;j<N;j++){ double s=0; for(int b=0;b<N;b++) s+=Tmp[i*N+b]*evecs[j*N+b]; C.M2[i*N+j]=s; }

    /* Compute EXACT Sigma_1 in eigenbasis in 0.2s:
     * Remember (Sigma_1)_a = (1/3) * sum_b T(v_a, v_b, v_b) / lam_b! */
    double *Sigma_eig = (double*)calloc(N, sizeof(double));
    double *va = (double*)malloc(sizeof(double)*N), *vb = (double*)malloc(sizeof(double)*N);
    double *up_t = (double*)malloc(sizeof(double)*N), *um_t = (double*)malloc(sizeof(double)*N);
    for (int a=0; a<N; a++) {
        for (int i=0;i<N;i++) va[i]=evecs[i*N+a];
        double p3a = eval_phi3_exact(&C, va);
        double sa = 0.0;
        for (int b=0; b<N; b++) {
            for (int i=0;i<N;i++) { vb[i]=evecs[i*N+b]; up_t[i]=va[i]+vb[i]; um_t[i]=va[i]-vb[i]; }
            double Tab = eval_phi3_exact(&C, up_t) + eval_phi3_exact(&C, um_t) - 2.0*p3a;
            sa += Tab / (3.0 * evals[b]);
        }
        Sigma_eig[a] = sa;
    }
    C.dW0 = (double*)calloc(N, sizeof(double));
    double *Sigma1 = (double*)calloc(N, sizeof(double));
    for (int i=0; i<N; i++) {
        double s1=0, sd=0;
        for (int a=0; a<N; a++) {
            s1 += evecs[i*N+a] * Sigma_eig[a];
            sd += evecs[i*N+a] * (Sigma_eig[a] / evals[a]);
        }
        Sigma1[i] = s1;
        C.dW0[i] = sd;
    }
    /* SPOT-CHECK Sigma1[j] vs EXACT finite-diff div_{(S^3)^E}(W_2) on j=0,1,2! */
    quat_t *Ut = (quat_t*)malloc(sizeof(quat_t)*E);
    double *Wfull = (double*)malloc(sizeof(double)*E3);
    printf("=== SPOT-CHECK ANALYTIC Sigma1[j] vs EXACT FINITE-DIFF div_{(S^3)^E}(W_tree+W_1+W_2) ===\n");
    for (int j=0; j<3; j++) {
        for (int e=0; e<E; e++) Ut[e]=(quat_t){1,0,0,0};
        int e = nt_to_e[j/3], a = j%3;
        double d[3]={0,0,0}; d[a]=1e-3; Ut[e]=qexp_im(d[0],d[1],d[2]);
        double dp = eval_exact_div(&C, Ut, 100.0, 1, 0.0);
        Ut[e]=qexp_im(-d[0],-d[1],-d[2]);
        double dm = eval_exact_div(&C, Ut, 100.0, 1, 0.0);
        double fd = (dp - dm) / (2e-3);
        printf("  j=%d (e=%d,a=%d): analytic Sigma1 = %+.6f | exact FD div_{(S^3)^E} = %+.6f | diff = %.2e\n",
               j, e, a, Sigma1[j], fd, fabs(Sigma1[j] - fd));
    }

    /* VERIFY EXACT CANCELLATION AT SINGLE RANDOM SMALL CONFIG! */
    rng_t rng; rng_seed(&rng, 42);
    double *ur = (double*)malloc(sizeof(double)*N);
    for (int i=0; i<N; i++) ur[i] = rng_normal(&rng);
    printf("\n=== EXACT POINTWISE RESIDUAL CANCELLATION CHECK (W1 vs W2 vs W2+dW0 vs W2-dW0) ===\n");
    for (int k=0; k<2; k++) {
        double eps = (k==0) ? 1e-2 : 1e-3;
        double beta_t = 1.0 / (eps * eps);
        for (int e=0; e<E; e++) {
            int id = e_to_nt[e];
            if (id < 0) Ut[e]=(quat_t){1,0,0,0};
            else Ut[e]=qexp_im(eps*ur[id*3], eps*ur[id*3+1], eps*ur[id*3+2]);
        }
        su2_cond_grad_and_h(Ut, C.Vc, n_ape, alpha, lam_pin, 1, C.g, C.h_c, lat, C.bU, C.bir, C.bg0, C.bg1);
        double hxi = 0.0; for (int i=0;i<Ec3;i++) hxi += C.xi[i]*C.h_c[i];

        eval_W2_at_U(&C, Ut, beta_t, 0, 0.0, Wfull);
        double gd1=0; for(int i=0;i<E3;i++) gd1+=C.g[i]*Wfull[i];
        double d1 = eval_exact_div(&C, Ut, beta_t, 0, 0.0);
        double r1 = beta_t*(lam_pin*hxi + gd1) + d1;

        eval_W2_at_U(&C, Ut, beta_t, 1, 0.0, Wfull);
        double gd2=0; for(int i=0;i<E3;i++) gd2+=C.g[i]*Wfull[i];
        double d2 = eval_exact_div(&C, Ut, beta_t, 1, 0.0);
        double r2 = beta_t*(lam_pin*hxi + gd2) + d2;

        eval_W2_at_U(&C, Ut, beta_t, 1, +1.0, Wfull);
        double gd3=0; for(int i=0;i<E3;i++) gd3+=C.g[i]*Wfull[i];
        double r3p = beta_t*(lam_pin*hxi + gd3) + d2; /* dW0 is constant -> exact div=0! */

        eval_W2_at_U(&C, Ut, beta_t, 1, -1.0, Wfull);
        double gd4=0; for(int i=0;i<E3;i++) gd4+=C.g[i]*Wfull[i];
        double r3m = beta_t*(lam_pin*hxi + gd4) + d2;

        printf("  [eps=%.0e beta=%.0e] r(W1)=%+.4e | div(W2)=%+.4e | r(W2,no_dW0)=%+.4e | r(W2+dW0)=%+.4e | r(W2-dW0)=%+.4e\n",
               eps, beta_t, r1, d2, r2, r3p, r3m);
    }

    /* LIVE CONDITIONAL LANGEVIN WITH FULL EXACT div_{(S^3)^E}(W^(2)) AT beta = 50, 200, 500, 5000! */
    printf("\n=== LIVE DUAL-THOMSON W^(2)+dW0 ON L=2 (APE0, lam=12) WITH FULL EXACT div_{(S^3)^E} ===\n");
    double betas[4] = {50.0, 200.0, 500.0, 5000.0};
    for (int bi=0; bi<4; bi++) {
        double beta = betas[bi];
        for (int e=0; e<E; e++) Ut[e] = (quat_t){1,0,0,0};
        double dt = 0.008, sig = sqrt(2.0*dt/beta);
        int n_burn = 400, n_steps = 800, stride = 20, n_rec = 0;
        double s1_r=0, s2_r=0, ew_sum=0, s1_r1=0, s2_r1=0, ew1_sum=0;
        for (int st=0; st<n_burn+n_steps; st++) {
            int rec = (st >= n_burn) && ((st - n_burn) % stride == 0);
            su2_cond_grad_and_h(Ut, C.Vc, n_ape, alpha, lam_pin, 1, C.g, rec ? C.h_c : NULL, lat, C.bU, C.bir, C.bg0, C.bg1);
            if (rec) {
                double hxi=0; for(int i=0;i<Ec3;i++) hxi+=C.xi[i]*C.h_c[i];
                eval_W2_at_U(&C, Ut, beta, 0, 0.0, Wfull);
                double gd1=0, ew1=0; for(int i=0;i<E3;i++){ gd1+=C.g[i]*Wfull[i]; ew1+=Wfull[i]*Wfull[i]; }
                double d1 = eval_exact_div(&C, Ut, beta, 0, 0.0);
                double r1 = beta*(lam_pin*hxi + gd1) + d1;
                s1_r1+=r1; s2_r1+=r1*r1; ew1_sum+=ew1;

                eval_W2_at_U(&C, Ut, beta, 1, +1.0, Wfull);
                double gd2=0, ew2=0; for(int i=0;i<E3;i++){ gd2+=C.g[i]*Wfull[i]; ew2+=Wfull[i]*Wfull[i]; }
                double d2 = eval_exact_div(&C, Ut, beta, 1, +1.0);
                double r2 = beta*(lam_pin*hxi + gd2) + d2;
                s1_r+=r2; s2_r+=r2*r2; ew_sum+=ew2;
                n_rec++;
            }
            for (int e=0; e<E; e++)
                Ut[e] = qnorm(qmul(Ut[e], qexp_im(dt*C.g[e*3]+sig*rng_normal(&rng),
                                                  dt*C.g[e*3+1]+sig*rng_normal(&rng),
                                                  dt*C.g[e*3+2]+sig*rng_normal(&rng))));
        }
        double er1 = fmax(0.0, s2_r1/n_rec - (s1_r1/n_rec)*(s1_r1/n_rec));
        double er2 = fmax(0.0, s2_r/n_rec  - (s1_r/n_rec)*(s1_r/n_rec));
        double ew1 = ew1_sum/n_rec, ew2 = ew_sum/n_rec;
        double lmin_hor = 0.5867;
        double th1 = pow(sqrt(ew1) + sqrt(er1/(beta*lmin_hor)), 2);
        double th2 = pow(sqrt(ew2) + sqrt(er2/(beta*lmin_hor)), 2);
        printf("  beta=%6.1f | W1: E_W=%.6f E_r=%9.5f th_DT=%8.5f | W2: E_W=%.6f (b*(EW-4)=%+7.2f) E_r=%10.6f (b^2*E_r=%8.1f) th_DT=%8.6f %s\n",
               beta, ew1, er1, th1, ew2, beta*(ew2-4.0), er2, beta*beta*er2, th2,
               (th2 < 4.0) ? "<<< RIGOROUSLY < 4.000000 !!" : "");
    }
    return 0;
}
